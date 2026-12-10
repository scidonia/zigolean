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
#include <yyjson.h>

static PyObject *
build_value(yyjson_val *val);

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

    yyjson_arr_iter iter = yyjson_arr_iter_with(val);
    yyjson_val *child;
    Py_ssize_t i = 0;
    while ((child = yyjson_arr_iter_next(&iter)) != NULL) {
        PyObject *item = build_value(child);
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
    size_t n = yyjson_obj_size(val);
    PyObject *dict = PyDict_New();
    if (dict == NULL) {
        return NULL;
    }
    /* Kept at PyDict_New for this first prototype; the next slice uses a
     * presized/known-hash builder. */
    if (n > 0 && !PyDict_Check(dict)) {
        Py_DECREF(dict);
        PyErr_SetString(PyExc_SystemError, "dict construction failed");
        return NULL;
    }

    yyjson_obj_iter iter = yyjson_obj_iter_with(val);
    yyjson_val *key;
    while ((key = yyjson_obj_iter_next(&iter)) != NULL) {
        yyjson_val *child = yyjson_obj_iter_get_val(key);
        PyObject *pk = PyUnicode_FromStringAndSize(yyjson_get_str(key),
                                                   (Py_ssize_t)yyjson_get_len(key));
        if (pk == NULL) {
            Py_DECREF(dict);
            return NULL;
        }
        PyObject *pv = build_value(child);
        if (pv == NULL) {
            Py_DECREF(pk);
            Py_DECREF(dict);
            return NULL;
        }
        int rc = PyDict_SetItem(dict, pk, pv);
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
        return PyBool_FromLong(yyjson_get_bool(val));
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
        return PyUnicode_FromStringAndSize(yyjson_get_str(val),
                                           (Py_ssize_t)yyjson_get_len(val));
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

static PyObject *
fast_loads(PyObject *self, PyObject *arg)
{
    Py_buffer view;
    if (PyObject_GetBuffer(arg, &view, PyBUF_SIMPLE) != 0) {
        return NULL;
    }

    yyjson_read_err err;
    yyjson_doc *doc = yyjson_read_opts((char *)view.buf, (size_t)view.len, YYJSON_READ_BIGNUM_AS_RAW,
                                       NULL, &err);
    PyBuffer_Release(&view);
    if (doc == NULL) {
        const char *msg = err.msg != NULL ? err.msg : "invalid JSON";
        PyErr_Format(PyExc_ValueError, "%s at byte %zu", msg, (size_t)err.pos);
        return NULL;
    }

    PyObject *out = build_value(yyjson_doc_get_root(doc));
    yyjson_doc_free(doc);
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
