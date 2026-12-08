/* native-memory-harness.c -- caller-side driver for the whole-document JSON
 * entry `leanllvm_json_tape_flat`.
 *
 * The entry is driven through its public C boundary.  The caller owns the
 * tape: `cap` words of `n` (at least one) with an eight-word canary tail.  On
 * acceptance the harness checks that the canary survived, that every word at
 * or past `count` is still the fill pattern, and that every record span is
 * non-empty, inside the document, and never overlaps its predecessor.
 *
 * Modes:
 *   --cases  TABLE ROOT            one observation line per corpus row
 *   --mutate TABLE ROOT COUNT SEED deterministic mutation of the corpus
 *
 * Observation line, one per corpus row:
 *   case<TAB>name<TAB>class=C<TAB>status=S<TAB>count=N<TAB>words=W
 * W is empty unless the status is ok, otherwise comma-separated 16-digit
 * lowercase hex words in document order.
 *
 * Exit: 0 observed; 1 canary, span or status violation; 2 setup fault.
 */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tape_flat.h"

#define CANARY_WORDS 8
#define CANARY UINT64_C(0xDEADBEEFDEADBEEF)
#define PATTERN UINT64_C(0xA5A5A5A5A5A5A5A5)
#define MAX_CASES 256
#define NAME_CAP 128
#define PATH_CAP 1024
#define CLASS_CAP 16

typedef struct {
    char name[NAME_CAP];
    char path[PATH_CAP];
    char cls[CLASS_CAP];
    uint64_t depth;
    uint64_t bytes;
} Case;

typedef struct {
    uint64_t status;
    uint64_t count;
    uint64_t *rec;
    uint64_t cap;
} Call;

static Case cases[MAX_CASES];
static size_t ncases;

static void die(const char *what) {
    fprintf(stderr, "harness: %s\n", what);
    exit(2);
}

static void die_path(const char *what, const char *path) {
    fprintf(stderr, "harness: %s: %s\n", what, path);
    exit(2);
}

static void copy_field(char *dst, size_t cap, const char *src, const char *what) {
    size_t len = strlen(src);
    if (len >= cap) die(what);
    memcpy(dst, src, len + 1);
}

static void join_path(char *dst, size_t cap, const char *root, const char *rel) {
    size_t rl = strlen(root);
    size_t ll = strlen(rel);
    if (rl + 1 + ll + 1 > cap) die("corpus path too long");
    memcpy(dst, root, rl);
    dst[rl] = '/';
    memcpy(dst + rl + 1, rel, ll + 1);
}

static uint64_t parse_u64(const char *s, const char *what) {
    char *end = NULL;
    unsigned long long v;
    if (*s == '\0') die(what);
    v = strtoull(s, &end, 10);
    if (end == s || *end != '\0') die(what);
    return (uint64_t)v;
}

static uint8_t *read_file(const char *path, uint64_t *n) {
    FILE *f = fopen(path, "rb");
    long sz;
    uint8_t *buf;
    if (!f) die_path("cannot open document", path);
    if (fseek(f, 0, SEEK_END) != 0) die_path("cannot seek document", path);
    sz = ftell(f);
    if (sz < 0) die_path("cannot size document", path);
    rewind(f);
    buf = (uint8_t *)malloc((size_t)sz + 1);
    if (!buf) die("malloc document");
    if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz)
        die_path("cannot read document", path);
    fclose(f);
    *n = (uint64_t)sz;
    return buf;
}

/* Split a table line into exactly six tab-separated fields. */
static int split6(char *line, char *fields[6]) {
    size_t nf = 0;
    char *p = line;
    for (;;) {
        char *t;
        if (nf == 6) return 0;
        fields[nf++] = p;
        t = strchr(p, '\t');
        if (!t) break;
        *t = '\0';
        p = t + 1;
    }
    return nf == 6;
}

static void load_table(const char *table, const char *root) {
    FILE *f = fopen(table, "r");
    char line[4096];
    if (!f) die_path("cannot open table", table);
    while (fgets(line, sizeof line, f)) {
        char *fields[6];
        char *nl;
        Case *c;
        if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') continue;
        if (!strchr(line, '\n') && !feof(f)) die("table line too long");
        nl = strchr(line, '\n');
        if (nl) *nl = '\0';
        nl = strchr(line, '\r');
        if (nl) *nl = '\0';
        if (!split6(line, fields)) die("malformed table row");
        if (strcmp(fields[0], "name") == 0) continue;
        if (ncases >= MAX_CASES) die("too many corpus rows");
        c = &cases[ncases++];
        copy_field(c->name, sizeof c->name, fields[0], "table name field too long");
        join_path(c->path, sizeof c->path, root, fields[1]);
        copy_field(c->cls, sizeof c->cls, fields[2], "table class field too long");
        c->depth = parse_u64(fields[3], "malformed table depth");
        c->bytes = parse_u64(fields[4], "malformed table byte length");
    }
    fclose(f);
    if (ncases == 0) die("empty corpus table");
}

static void fill_tape(uint64_t *rec, uint64_t cap) {
    uint64_t i;
    for (i = 0; i < cap + CANARY_WORDS; i++) rec[i] = PATTERN;
    for (i = cap; i < cap + CANARY_WORDS; i++) rec[i] = CANARY;
}

static int canary_ok(const uint64_t *rec, uint64_t cap) {
    uint64_t i;
    for (i = cap; i < cap + CANARY_WORDS; i++)
        if (rec[i] != CANARY) return 0;
    return 1;
}

static int tail_untouched(const uint64_t *rec, uint64_t count, uint64_t cap) {
    uint64_t i;
    for (i = count; i < cap; i++)
        if (rec[i] != PATTERN) return 0;
    return 1;
}

/* A record is kind | start << 4 | stop << 34 (tape_native.h). */
static int spans_ok(const uint64_t *rec, uint64_t count, uint64_t n) {
    uint64_t prev_stop = 0;
    uint64_t i;
    for (i = 0; i < count; i++) {
        uint64_t start = (rec[i] >> 4) & UINT64_C(0x3FFFFFFF);
        uint64_t stop = (rec[i] >> 34) & UINT64_C(0x3FFFFFFF);
        if (start >= stop || stop > n) return 0;
        if (i > 0 && start < prev_stop) return 0;
        prev_stop = stop;
    }
    return 1;
}

static int status_known(uint64_t s) {
    switch (s) {
        case TAPE_STATUS_OK:
        case TAPE_STATUS_INVALID:
        case TAPE_STATUS_INPUT_TOO_LONG:
        case TAPE_STATUS_DEPTH_EXCEEDED:
        case TAPE_STATUS_OUT_OF_CAPACITY:
        case TAPE_STATUS_NO_MEMORY:
            return 1;
        default:
            return 0;
    }
}

static const char *status_name(uint64_t s) {
    switch (s) {
        case TAPE_STATUS_OK: return "ok";
        case TAPE_STATUS_INVALID: return "invalid";
        case TAPE_STATUS_INPUT_TOO_LONG: return "inputTooLong";
        case TAPE_STATUS_DEPTH_EXCEEDED: return "depthExceeded";
        case TAPE_STATUS_OUT_OF_CAPACITY: return "outOfCapacity";
        case TAPE_STATUS_NO_MEMORY: return "noMemory";
        default: return "unknown";
    }
}

static Call call_entry(const uint8_t *doc, uint64_t n, uint64_t depth,
                       const char *label) {
    uint64_t cap = n > 0 ? n : 1;
    uint64_t *rec = (uint64_t *)malloc((size_t)(cap + CANARY_WORDS) * sizeof *rec);
    tape_outcome out;
    Call r;

    if (!rec) die("malloc tape");
    fill_tape(rec, cap);
    memset(&out, 0, sizeof out);
    (void)leanllvm_json_tape_flat(doc, n, n, depth, cap, rec, cap, &out);

    if (!canary_ok(rec, cap)) {
        fprintf(stderr, "harness: canary violated case=%s n=%" PRIu64 "\n",
                label, n);
        exit(1);
    }
    if (!status_known(out.status)) {
        fprintf(stderr, "harness: unknown status %" PRIu64 " case=%s n=%" PRIu64
                "\n", out.status, label, n);
        exit(1);
    }
    if (out.status == TAPE_STATUS_OK) {
        if (out.count > cap) {
            fprintf(stderr,
                    "harness: record count %" PRIu64 " exceeds capacity %" PRIu64
                    " case=%s\n", out.count, cap, label);
            exit(1);
        }
        if (!tail_untouched(rec, out.count, cap)) {
            fprintf(stderr, "harness: canary violated tail case=%s count=%" PRIu64
                    "\n", label, out.count);
            exit(1);
        }
        if (!spans_ok(rec, out.count, n)) {
            fprintf(stderr, "harness: span invariant violated case=%s n=%" PRIu64
                    " count=%" PRIu64 "\n", label, n, out.count);
            exit(1);
        }
    }
    r.status = out.status;
    r.count = out.count;
    r.rec = rec;
    r.cap = cap;
    return r;
}

static int run_cases(const char *table, const char *root) {
    size_t i;
    load_table(table, root);
    for (i = 0; i < ncases; i++) {
        uint64_t n = 0;
        uint64_t w;
        uint8_t *doc = read_file(cases[i].path, &n);
        Call r;
        if (n != cases[i].bytes)
            die_path("corpus document length mismatch", cases[i].path);
        r = call_entry(doc, n, cases[i].depth, cases[i].name);
        printf("case\t%s\tclass=%s\tstatus=%s\tcount=%" PRIu64 "\twords=",
               cases[i].name, cases[i].cls, status_name(r.status), r.count);
        if (r.status == TAPE_STATUS_OK) {
            for (w = 0; w < r.count; w++) {
                if (w) putchar(',');
                printf("%016" PRIx64, r.rec[w]);
            }
        }
        putchar('\n');
        free(r.rec);
        free(doc);
    }
    return 0;
}

static uint64_t xs(uint64_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s;
}

static int run_mutate(const char *table, const char *root, uint64_t count,
                      uint64_t seed) {
    uint8_t *docs[MAX_CASES];
    uint64_t lens[MAX_CASES];
    uint64_t state;
    uint64_t ok = 0;
    uint64_t refused = 0;
    uint64_t it;
    size_t i;

    load_table(table, root);
    for (i = 0; i < ncases; i++) {
        docs[i] = read_file(cases[i].path, &lens[i]);
        if (lens[i] != cases[i].bytes)
            die_path("corpus document length mismatch", cases[i].path);
    }

    state = seed ? seed : UINT64_C(0x9E3779B97F4A7C15);
    for (it = 0; it < count; it++) {
        size_t ci = (size_t)(xs(&state) % ncases);
        uint64_t n = lens[ci];
        uint64_t edits = 1 + (xs(&state) % 4);
        uint64_t e;
        uint8_t *doc = (uint8_t *)malloc((size_t)n + 1);
        Call r;
        if (!doc) die("malloc mutation document");
        if (n > 0) memcpy(doc, docs[ci], (size_t)n);
        for (e = 0; e < edits && n > 0; e++) {
            uint64_t pos = xs(&state) % n;
            uint8_t val = (uint8_t)(xs(&state) & UINT64_C(0xFF));
            doc[pos] = val;
        }
        r = call_entry(doc, n, cases[ci].depth, cases[ci].name);
        if (r.status == TAPE_STATUS_OK) ok++;
        else refused++;
        free(r.rec);
        free(doc);
    }

    printf("mutations=%" PRIu64 " accepted=%" PRIu64 " refused=%" PRIu64
           " canary=ok spans=ok\n", count, ok, refused);
    for (i = 0; i < ncases; i++) free(docs[i]);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 4 && strcmp(argv[1], "--cases") == 0)
        return run_cases(argv[2], argv[3]);
    if (argc == 6 && strcmp(argv[1], "--mutate") == 0) {
        uint64_t count = parse_u64(argv[4], "malformed mutation count");
        uint64_t seed = parse_u64(argv[5], "malformed mutation seed");
        return run_mutate(argv[2], argv[3], count, seed);
    }
    fprintf(stderr,
            "usage: harness --cases TABLE ROOT | --mutate TABLE ROOT COUNT SEED\n");
    return 2;
}
