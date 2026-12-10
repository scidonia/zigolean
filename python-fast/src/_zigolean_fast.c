/*
 * _zigolean_fast -- separate CPython backend modeled on orjson's deserializer.
 *
 * yyjson parses into a typed DOM; this builder consumes the DOM directly and
 * constructs Python objects with direct list-slot writes. It does not use the
 * Zigolean token tape and is not part of the Lean proof surface.
 */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <stdint.h>
#include <string.h>
#include <yyjson.h>


static int utf8_next(const unsigned char *s, size_t len, size_t *i, Py_UCS4 *out)
{
    size_t j = *i;
    if (j >= len) return 0;
    unsigned c = s[j];
    if (c < 0x80) { *out = c; *i = j + 1; return 1; }
    if (c >= 0xC2 && c <= 0xDF) {
        if (j + 1 >= len || (s[j+1] & 0xC0) != 0x80) return -1;
        *out = ((Py_UCS4)(c & 0x1F) << 6) | (s[j+1] & 0x3F);
        *i = j + 2; return 1;
    }
    if (c >= 0xE0 && c <= 0xEF) {
        if (j + 2 >= len || (s[j+1] & 0xC0) != 0x80 || (s[j+2] & 0xC0) != 0x80) return -1;
        Py_UCS4 cp = ((Py_UCS4)(c & 0x0F) << 12) |
                     ((Py_UCS4)(s[j+1] & 0x3F) << 6) | (s[j+2] & 0x3F);
        if (cp < 0x800 || (cp >= 0xD800 && cp <= 0xDFFF)) return -1;
        *out = cp; *i = j + 3; return 1;
    }
    if (c >= 0xF0 && c <= 0xF4) {
        if (j + 3 >= len || (s[j+1] & 0xC0) != 0x80 ||
            (s[j+2] & 0xC0) != 0x80 || (s[j+3] & 0xC0) != 0x80) return -1;
        Py_UCS4 cp = ((Py_UCS4)(c & 0x07) << 18) |
                     ((Py_UCS4)(s[j+1] & 0x3F) << 12) |
                     ((Py_UCS4)(s[j+2] & 0x3F) << 6) | (s[j+3] & 0x3F);
        if (cp < 0x10000 || cp > 0x10FFFF) return -1;
        *out = cp; *i = j + 4; return 1;
    }
    return -1;
}

static int
all_ascii(const unsigned char *s, size_t len)
{
    size_t i = 0;
    while (i + 8 <= len) {
        uint64_t w;
        memcpy(&w, s + i, 8);
        if (w & UINT64_C(0x8080808080808080)) return 0;
        i += 8;
    }
    while (i < len) {
        if (s[i++] & 0x80) return 0;
    }
    return 1;
}

static PyObject *
unicode_from_utf8(const char *buf, size_t len)
{
    const unsigned char *s = (const unsigned char *)buf;
    if (all_ascii(s, len)) {
        PyObject *u = PyUnicode_New((Py_ssize_t)len, 0x7F);
        if (u == NULL) return NULL;
        if (len != 0) memcpy(PyUnicode_DATA(u), s, len);
        return u;
    }
    size_t i = 0, n = 0;
    Py_UCS4 max = 0;
    while (i < len) {
        Py_UCS4 cp;
        int r = utf8_next(s, len, &i, &cp);
        if (r <= 0) {
            PyErr_SetString(PyExc_ValueError, "invalid UTF-8");
            return NULL;
        }
        if (cp > max) max = cp;
        n++;
    }
    if (max <= 0x7F) {
        PyObject *u = PyUnicode_New((Py_ssize_t)n, 0x7F);
        if (u == NULL) return NULL;
        if (n != 0) memcpy(PyUnicode_DATA(u), s, n);
        return u;
    }
    PyObject *u = PyUnicode_New((Py_ssize_t)n, max);
    if (u == NULL) return NULL;
    int kind = PyUnicode_KIND(u);
    void *data = PyUnicode_DATA(u);
    i = 0;
    Py_ssize_t k = 0;
    while (i < len) {
        Py_UCS4 cp;
        if (utf8_next(s, len, &i, &cp) <= 0) {
            Py_DECREF(u);
            PyErr_SetString(PyExc_ValueError, "invalid UTF-8");
            return NULL;
        }
        PyUnicode_WRITE(kind, data, k++, cp);
    }
    return u;
}

static PyObject *
build_value(yyjson_val *val);
static PyObject *
build_array(yyjson_val *val);

#define KEY_CACHE_CAP 2048
#define KEY_CACHE_MASK (KEY_CACHE_CAP - 1)

typedef struct {
    PyObject *key;
    Py_hash_t pyhash;
    uint64_t rawhash;
} KeyCacheEntry;

static KeyCacheEntry key_cache[KEY_CACHE_CAP];
static int key_cache_count = 0;

static uint64_t
raw_hash(const char *s, size_t len)
{
    uint64_t h = 1469598103934665603ULL;
    for (size_t i = 0; i < len; i++) {
        h ^= (unsigned char)s[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static PyObject *
key_from_json(const char *s, size_t len, Py_hash_t *hash_out)
{
    uint64_t rh = raw_hash(s, len);
    size_t slot = (size_t)(rh ^ (rh >> 32)) & KEY_CACHE_MASK;
    if (len <= 64 && key_cache_count < KEY_CACHE_CAP) {
        for (size_t probe = 0; probe < KEY_CACHE_CAP; probe++) {
            size_t i = (slot + probe) & KEY_CACHE_MASK;
            KeyCacheEntry *e = &key_cache[i];
            if (e->key == NULL) break;
            if (e->rawhash != rh) continue;
            Py_ssize_t got = 0;
            const char *u = PyUnicode_AsUTF8AndSize(e->key, &got);
            if (u != NULL && (size_t)got == len && memcmp(u, s, len) == 0) {
                Py_INCREF(e->key);
                *hash_out = e->pyhash;
                return e->key;
            }
            if (u == NULL) PyErr_Clear();
        }
    }
    PyObject *key = unicode_from_utf8(s, len);
    if (key == NULL) return NULL;
    Py_hash_t ph = PyObject_Hash(key);
    if (ph == -1) {
        Py_DECREF(key);
        return NULL;
    }
    *hash_out = ph;
    if (len <= 64 && key_cache_count < KEY_CACHE_CAP) {
        for (size_t probe = 0; probe < KEY_CACHE_CAP; probe++) {
            size_t i = (slot + probe) & KEY_CACHE_MASK;
            if (key_cache[i].key == NULL) {
                Py_INCREF(key);
                key_cache[i].key = key;
                key_cache[i].rawhash = rh;
                key_cache[i].pyhash = ph;
                key_cache_count++;
                break;
            }
        }
    }
    return key;
}

static PyObject *
build_object(yyjson_val *val);

static PyObject *
build_array(yyjson_val *val)
{
    size_t n = yyjson_arr_size(val);
    if (n > (size_t)PY_SSIZE_T_MAX) {
        PyErr_SetString(PyExc_OverflowError, "JSON array too large");
        return NULL;
    }
    PyObject *list = PyList_New((Py_ssize_t)n);
    if (list == NULL) {
        return NULL;
    }
    if (n == 0) {
        return list;
    }

    yyjson_arr_iter iter = yyjson_arr_iter_with(val);
    yyjson_val *child;
    Py_ssize_t i = 0;
    while ((child = yyjson_arr_iter_next(&iter)) != NULL) {
        PyObject *item;
        switch (yyjson_get_type(child)) {
        case YYJSON_TYPE_NULL:
            item = Py_NewRef(Py_None);
            break;
        case YYJSON_TYPE_BOOL:
            item = Py_NewRef(yyjson_get_bool(child) ? Py_True : Py_False);
            break;
        case YYJSON_TYPE_STR:
            item = unicode_from_utf8(yyjson_get_str(child), yyjson_get_len(child));
            break;
        case YYJSON_TYPE_ARR: {
            size_t n = yyjson_arr_size(child);
            item = n == 0 ? PyList_New(0) : build_array(child);
            break;
        }
        case YYJSON_TYPE_OBJ: {
            size_t n = yyjson_obj_size(child);
            item = n == 0 ? PyDict_New() : build_object(child);
            break;
        }
        case YYJSON_TYPE_RAW:
            item = PyLong_FromString(yyjson_get_raw(child), NULL, 10);
            break;
        case YYJSON_TYPE_NUM:
            if (yyjson_is_uint(child)) {
                item = PyLong_FromUnsignedLongLong(yyjson_get_uint(child));
            } else if (yyjson_is_sint(child)) {
                item = PyLong_FromLongLong(yyjson_get_sint(child));
            } else if (yyjson_is_real(child)) {
                item = PyFloat_FromDouble(yyjson_get_real(child));
            } else {
                item = NULL;
            }
            break;
        default:
            item = NULL;
            break;
        }
        if (item == NULL) {
            Py_DECREF(list);
            return NULL;
        }
        PyList_SET_ITEM(list, i, item);   /* steals item */
        i++;
    }
    return list;
}


static PyObject *
build_object(yyjson_val *val)
{
    const size_t n = yyjson_obj_size(val);
    PyObject *dict = n == 0 ? PyDict_New() : _PyDict_NewPresized((Py_ssize_t)n);
    if (dict == NULL) {
        return NULL;
    }
    if (n == 0) {
        return dict;
    }

    yyjson_obj_iter iter = yyjson_obj_iter_with(val);
    yyjson_val *key;
    while ((key = yyjson_obj_iter_next(&iter)) != NULL) {
        yyjson_val *child = yyjson_obj_iter_get_val(key);
        Py_hash_t key_hash;
        PyObject *pk = key_from_json(yyjson_get_str(key),
                                     yyjson_get_len(key), &key_hash);
        if (pk == NULL) {
            Py_DECREF(dict);
            return NULL;
        }
        PyObject *pv;
        switch (yyjson_get_type(child)) {
        case YYJSON_TYPE_NULL:
            pv = Py_NewRef(Py_None);
            break;
        case YYJSON_TYPE_BOOL:
            pv = Py_NewRef(yyjson_get_bool(child) ? Py_True : Py_False);
            break;
        case YYJSON_TYPE_STR:
            pv = unicode_from_utf8(yyjson_get_str(child), yyjson_get_len(child));
            break;
        case YYJSON_TYPE_ARR: {
            size_t n = yyjson_arr_size(child);
            pv = n == 0 ? PyList_New(0) : build_array(child);
            break;
        }
        case YYJSON_TYPE_OBJ: {
            size_t n = yyjson_obj_size(child);
            pv = n == 0 ? PyDict_New() : build_object(child);
            break;
        }
        case YYJSON_TYPE_RAW:
            pv = PyLong_FromString(yyjson_get_raw(child), NULL, 10);
            break;
        case YYJSON_TYPE_NUM:
            if (yyjson_is_uint(child)) {
                pv = PyLong_FromUnsignedLongLong(yyjson_get_uint(child));
            } else if (yyjson_is_sint(child)) {
                pv = PyLong_FromLongLong(yyjson_get_sint(child));
            } else if (yyjson_is_real(child)) {
                pv = PyFloat_FromDouble(yyjson_get_real(child));
            } else {
                pv = NULL;
            }
            break;
        default:
            pv = NULL;
            break;
        }
        if (pv == NULL) {
            Py_DECREF(pk);
            Py_DECREF(dict);
            return NULL;
        }
        int rc = _PyDict_SetItem_KnownHash(dict, pk, pv, key_hash);
        Py_DECREF(pk);
        Py_DECREF(pv);
        if (rc != 0) {
            Py_DECREF(dict);
            return NULL;
        }
    }
    return dict;
}


static PyObject *
build_value(yyjson_val *val)
{
    if (yyjson_is_null(val)) {
        Py_RETURN_NONE;
    }
    if (yyjson_is_bool(val)) {
        return Py_NewRef(yyjson_get_bool(val) ? Py_True : Py_False);
    }
    if (yyjson_is_uint(val)) {
        return PyLong_FromUnsignedLongLong(yyjson_get_uint(val));
    }
    if (yyjson_is_sint(val)) {
        return PyLong_FromLongLong(yyjson_get_sint(val));
    }
    if (yyjson_is_real(val)) {
        return PyFloat_FromDouble(yyjson_get_real(val));
    }
    if (yyjson_is_raw(val)) {
        return PyLong_FromString(yyjson_get_raw(val), NULL, 10);
    }
    if (yyjson_is_str(val)) {
        return unicode_from_utf8(yyjson_get_str(val), yyjson_get_len(val));
    }
    if (yyjson_is_arr(val)) {
        return build_array(val);
    }
    if (yyjson_is_obj(val)) {
        return build_object(val);
    }
    PyErr_SetString(PyExc_ValueError, "unsupported JSON value");
    return NULL;
}

static size_t
pool_capacity(size_t len)
{
    /* orjson's yyjson pool bound. */
    const size_t minimum = 4096;
    if (len > (SIZE_MAX - 256 - (minimum - 1)) / 12) {
        return 0;
    }
    return (((len / 2) * 24) + 256 + (minimum - 1)) & ~(minimum - 1);
}

static PyObject *
fast_loads(PyObject *self, PyObject *arg)
{
    Py_buffer view;
    int have_view = 0;
    const char *data;
    Py_ssize_t data_len;
    if (PyBytes_Check(arg)) {
        data = PyBytes_AS_STRING(arg);
        data_len = PyBytes_GET_SIZE(arg);
    } else if (PyObject_GetBuffer(arg, &view, PyBUF_SIMPLE) == 0) {
        data = (const char *)view.buf;
        data_len = view.len;
        have_view = 1;
    } else {
        return NULL;
    }

    if (data_len == 2) {
        if (data[0] == '[' && data[1] == ']') {
            if (have_view) PyBuffer_Release(&view);
            return PyList_New(0);
        }
        if (data[0] == '{' && data[1] == '}') {
            if (have_view) PyBuffer_Release(&view);
            return PyDict_New();
        }
        if (data[0] == '"' && data[1] == '"') {
            if (have_view) PyBuffer_Release(&view);
            return PyUnicode_FromStringAndSize("", 0);
        }
    }

    const size_t cap = pool_capacity((size_t)data_len);
    if (cap == 0) {
        if (have_view) PyBuffer_Release(&view);
        PyErr_NoMemory();
        return NULL;
    }
    void *pool = PyMem_Malloc(cap);
    if (pool == NULL) {
        if (have_view) PyBuffer_Release(&view);
        PyErr_NoMemory();
        return NULL;
    }
    yyjson_alc alc;
    yyjson_alc_pool_init(&alc, pool, cap);

    yyjson_read_err err;
    yyjson_doc *doc = yyjson_read_opts((char *)data, (size_t)data_len,
                                       YYJSON_READ_BIGNUM_AS_RAW, &alc, &err);
    if (have_view) PyBuffer_Release(&view);
    if (doc == NULL) {
        const char *msg = err.msg != NULL ? err.msg : "invalid JSON";
        PyMem_Free(pool);
        PyErr_Format(PyExc_ValueError, "%s at byte %zu", msg, (size_t)err.pos);
        return NULL;
    }

    PyObject *out = build_value(yyjson_doc_get_root(doc));
    PyMem_Free(pool);
    return out;
}

static PyMethodDef fast_methods[] = {
    {"loads", fast_loads, METH_O,
     "Deserialize one complete JSON document into ordinary Python values."},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef fast_module = {
    PyModuleDef_HEAD_INIT,
    "_zigolean_fast",
    "yyjson-backed CPython deserializer (separate from the Zigolean tape path).",
    -1,
    fast_methods,
    NULL, NULL, NULL, NULL
};

PyMODINIT_FUNC
PyInit__zigolean_fast(void)
{
    return PyModule_Create(&fast_module);
}
