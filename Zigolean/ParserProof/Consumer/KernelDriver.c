/* KernelDriver.c -- the pinned kernel consumer path, driven over the corpus.
 *
 * The producer is `kernel/json/tape_flat.c`'s `leanllvm_json_tape_flat`: the
 * shipped stage-1 block loop, entry/escape/UTF-8 units and stage-2 walk,
 * compiled from the pinned source. Each document is staged with
 * `max_input = n`, `max_tokens = n` and `cap = n` (the producer's fast path),
 * and `max_depth = 128`, so the call is the whole-document path and never the
 * committed fallback.
 *
 * One observation line per case, tab separated, matching ModelRunner.lean:
 *
 *   case<TAB>name<TAB>status=<status><TAB>reason=<reason><TAB>offset=<n><TAB>count=<n><TAB>words=<w1,w2,...>
 *
 * Exit: 0 every case produced a line; 2 a setup fault (table, document, or
 * allocation). A command-line argument names a table other than the default.
 */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>

#include "tape_flat.h"
#include "tape_native.h"

#define MAX_DEPTH 128u

static const char *reason_name(uint64_t r) {
    switch (r) {
    case TAPE_REJECT_NONE: return "none";
    case TAPE_REJECT_UNEXPECTED_END: return "unexpectedEnd";
    case TAPE_REJECT_UNEXPECTED_BYTE: return "unexpectedByte";
    case TAPE_REJECT_BAD_LITERAL: return "badLiteral";
    case TAPE_REJECT_BAD_NUMBER: return "badNumber";
    case TAPE_REJECT_UNTERMINATED_STRING: return "unterminatedString";
    case TAPE_REJECT_BAD_ESCAPE: return "badEscape";
    case TAPE_REJECT_BAD_UTF8: return "badUtf8";
    case TAPE_REJECT_UNPAIRED_SURROGATE: return "unpairedSurrogate";
    case TAPE_REJECT_NONCHARACTER: return "noncharacter";
    case TAPE_REJECT_CONTROL_CHARACTER: return "controlCharacter";
    case TAPE_REJECT_EXPECTED_COLON: return "expectedColon";
    case TAPE_REJECT_EXPECTED_COMMA: return "expectedComma";
    case TAPE_REJECT_EXPECTED_CLOSE_BRACKET: return "expectedCloseBracket";
    case TAPE_REJECT_EXPECTED_CLOSE_BRACE: return "expectedCloseBrace";
    case TAPE_REJECT_TRAILING_DATA: return "trailingData";
    default: return "unknown";
    }
}

static void die(const char *what) {
    fprintf(stderr, "kernel-driver: %s\n", what);
    exit(2);
}

static uint8_t *read_file(const char *path, uint64_t *n) {
    FILE *f = fopen(path, "rb");
    if (!f) die(path);
    if (fseek(f, 0, SEEK_END) != 0) die(path);
    long size = ftell(f);
    if (size < 0) die(path);
    if (fseek(f, 0, SEEK_SET) != 0) die(path);
    uint8_t *buf = malloc((size_t)(size ? size : 1));
    if (!buf) die("out of memory");
    if (size > 0 && fread(buf, 1, (size_t)size, f) != (size_t)size) die(path);
    fclose(f);
    *n = (uint64_t)size;
    return buf;
}

static void run_case(const char *name, const char *path) {
    uint64_t n = 0;
    uint8_t *doc = read_file(path, &n);
    uint64_t cap = n ? n : 1;
    uint64_t *rec = malloc((size_t)cap * sizeof *rec);
    if (!rec) die("out of memory");
    tape_outcome out;
    memset(&out, 0, sizeof out);
    uint64_t status = leanllvm_json_tape_flat(doc, n, n, MAX_DEPTH, n,
                                              rec, cap, &out);
    const char *sname;
    switch (status) {
    case TAPE_STATUS_OK: sname = "ok"; break;
    case TAPE_STATUS_INVALID: sname = "invalid"; break;
    case TAPE_STATUS_INPUT_TOO_LONG: sname = "inputTooLong"; break;
    case TAPE_STATUS_DEPTH_EXCEEDED: sname = "limit"; break;
    case TAPE_STATUS_OUT_OF_CAPACITY: sname = "outOfCapacity"; break;
    case TAPE_STATUS_NO_MEMORY: sname = "noMemory"; break;
    default: sname = "unknown"; break;
    }
    uint64_t count = status == TAPE_STATUS_OK ? out.count : 0;
    printf("case\t%s\tstatus=%s\treason=%s\toffset=%llu\tcount=%llu\twords=",
           name, sname, status == TAPE_STATUS_INVALID ? reason_name(out.reason) : "none",
           (unsigned long long)out.offset, (unsigned long long)count);
    for (uint64_t i = 0; i < count; i++) {
        printf("%s%016llx", i == 0 ? "" : ",", (unsigned long long)rec[i]);
    }
    printf("\n");
    free(rec);
    free(doc);
}

int main(int argc, char **argv) {
    const char *table = argc > 1 ? argv[1]
                                 : "Zigolean/ParserProof/Consumer/cases.tsv";
    FILE *f = fopen(table, "r");
    if (!f) die(table);
    char *line = NULL;
    size_t len = 0;
    ssize_t got;
    while ((got = getline(&line, &len, f)) >= 0) {
        while (got > 0 && (line[got - 1] == '\n' || line[got - 1] == '\r'))
            line[--got] = '\0';
        if (got == 0 || line[0] == '#') continue;
        char *t1 = strchr(line, '\t');
        char *t2 = t1 ? strchr(t1 + 1, '\t') : NULL;
        if (!t1 || !t2 || strchr(t2 + 1, '\t') || !line[0] || !t1[1] || !t2[1])
            die("malformed case table row");
        *t1 = '\0';
        *t2 = '\0';
        if (strcmp(line, "name") == 0) continue;
        run_case(line, t1 + 1);
    }
    free(line);
    fclose(f);
    return 0;
}
