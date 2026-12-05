/* Driver.c -- the native side of the ReleaseFast semantic-fidelity differential.
 *
 * One document per case is staged by the pinned `kernel/json/tape_flat.c`
 * (compiled with the scored staging defines and `FLAT_DUMP_IR`), then walked by
 * the stock Zig object built from the pinned `kernel/json/zig/walk_matched.zig`.
 *
 * The driver observes three layers:
 *
 *   1. Staging capture.  `leanllvm_json_tape_flat_dump_ir` copies the real
 *      entry prefix plus the eight sentinels, the escape list and `any_hi`
 *      before the staged allocation is freed.  It writes one dump line per
 *      staged document, after the public call, so the line carries the arm the
 *      dispatch actually exercised.
 *   2. Public outcome.  `leanllvm_json_tape_flat` is called with
 *      `max_input = n`, `max_tokens = max(n, 1)` and `cap = max(n, 1)`, the
 *      shipped fast path.  The caller's tape is followed by a canary region.
 *   3. Direct walk outcome.  The recorded arm's stock-Zig export is called
 *      with the captured staged input, its own padded window, scratch and
 *      tape; this exposes the walk result, the walk error, the count and the
 *      abort refusal pair that the public outcome folds away.  The pinned fold
 *      is recomputed and required to equal the public outcome field for field.
 *
 * Observation line (one per case, tab separated):
 *
 *   case<TAB>name<TAB>class=..<TAB>arm=..<TAB>status=..<TAB>reason=..
 *   <TAB>offset=..<TAB>count=..<TAB>words=<w1,...><TAB>found=..<TAB>lit=..
 *   <TAB>wresult=..<TAB>wreason=..<TAB>woffset=..<TAB>wcount=..<TAB>wrefuse=..
 *   <TAB>wcanary=..<TAB>wscratch=..<TAB>writehigh=..<TAB>pfold=..<TAB>stage=..
 *
 * Exit: 0 every case observed; 1 a canary, scratch or fold check failed; 2 a
 * setup fault (table, corpus identity, allocation, dump file).
 */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tape_flat.h"
#include "tape_sink.h"

/* The stock Zig object's exports (kernel/json/zig/walk_matched.zig). */
extern loads_result leanllvm_json_zig_walk_val_nopol(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err);
extern loads_result leanllvm_json_zig_walk_val_pol(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err);
extern loads_result leanllvm_json_zig_walk_empty(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err);

/* The dispatch wrappers `tape_flat.c` calls, selected with
 * -DFLAT_WALK_NOPOL=record_walk_nopol etc.  Each records the exercised arm and
 * then calls the corresponding stock-Zig export. */
loads_result record_walk_nopol(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err);
loads_result record_walk_pol(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err);
loads_result record_walk_empty(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err);

#define MAX_CASES 256
#define TAPE_CANARY_WORDS 8
#define R6_SENTINELS 8
#define PATTERN 0xA5A5A5A5A5A5A5A5ULL
#define CANARY 0xDEADBEEFDEADBEEFULL
#define SCRATCH_PATTERN 0xCC

typedef struct {
    char name[128];
    char path[1024];
    char cls[16];
    uint64_t depth;
    uint64_t bytes;
    char sha[65];
} Case;

/* Staging capture, written by the FLAT_DUMP_IR hook. */
static int g_dumped;
static uint64_t g_cap_n;
static uint64_t g_nep;
static uint64_t g_nxp;
static int g_any_hi;
static int g_has_xp;
static uint32_t *g_ep;
static uint32_t *g_xp;

/* The arm the dispatch exercised. */
static const char *g_arm;
static int g_policy;
static const char *g_export;

static const char *g_control_canary;

static void die_setup(const char *what) {
    fprintf(stderr, "r6-driver: %s\n", what);
    exit(2);
}

static void die_case(const char *what, const char *name) {
    fprintf(stderr, "r6-driver: %s case=%s\n", what, name);
    exit(1);
}

/* ------------------------------------------------------------------ SHA-256 */

static const uint32_t K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu,
    0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u, 0xd807aa98u, 0x12835b01u,
    0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u,
    0xc19bf174u, 0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau, 0x983e5152u,
    0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u,
    0x06ca6351u, 0x14292967u, 0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu,
    0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u,
    0xd6990624u, 0xf40e3585u, 0x106aa070u, 0x19a4c116u, 0x1e376c08u,
    0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu,
    0x682e6ff3u, 0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u};

static uint32_t ror32(uint32_t x, unsigned r) {
    return (x >> r) | (x << (32 - r));
}

static void sha256_block(uint32_t h[8], const uint8_t p[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)p[4 * i] << 24) | ((uint32_t)p[4 * i + 1] << 16) |
               ((uint32_t)p[4 * i + 2] << 8) | (uint32_t)p[4 * i + 3];
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = ror32(w[i - 15], 7) ^ ror32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = ror32(w[i - 2], 17) ^ ror32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
    uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = ror32(e, 6) ^ ror32(e, 11) ^ ror32(e, 25);
        uint32_t ch = (e & f) ^ (~e & g);
        uint32_t t1 = hh + S1 + ch + K[i] + w[i];
        uint32_t S0 = ror32(a, 2) ^ ror32(a, 13) ^ ror32(a, 22);
        uint32_t mj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + mj;
        hh = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d;
    h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

static void sha256_hex(const uint8_t *data, uint64_t n, char out[65]) {
    uint32_t h[8] = {0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
                     0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u};
    uint64_t full = n / 64;
    for (uint64_t i = 0; i < full; i++) sha256_block(h, data + 64 * i);
    uint8_t tail[128];
    uint64_t rem = n - 64 * full;
    memset(tail, 0, sizeof tail);
    memcpy(tail, data + 64 * full, (size_t)rem);
    tail[rem] = 0x80;
    uint64_t bits = n * 8;
    size_t tlen = rem + 1 + 8 <= 64 ? 64 : 128;
    for (int i = 0; i < 8; i++)
        tail[tlen - 1 - (size_t)i] = (uint8_t)(bits >> (8 * i));
    sha256_block(h, tail);
    if (tlen == 128) sha256_block(h, tail + 64);
    static const char *hex = "0123456789abcdef";
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 4; j++) {
            uint8_t b = (uint8_t)(h[i] >> (24 - 8 * j));
            out[8 * i + 2 * j] = hex[b >> 4];
            out[8 * i + 2 * j + 1] = hex[b & 15];
        }
    out[64] = '\0';
}

/* ------------------------------------------------------------ name lookups */

static const char *public_status_name(uint64_t s) {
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

static const char *public_reason_name(uint64_t r) {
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
    case TAPE_REJECT_BYTE_ORDER_MARK: return "byteOrderMark";
    default: return "unknown";
    }
}

static const char *walk_reason_name(int r) {
    switch ((loads_reason)r) {
    case LOADS_REASON_NONE: return "none";
    case LOADS_REASON_UNEXPECTED_END: return "unexpectedEnd";
    case LOADS_REASON_UNEXPECTED_BYTE: return "unexpectedByte";
    case LOADS_REASON_BAD_LITERAL: return "badLiteral";
    case LOADS_REASON_BAD_NUMBER: return "badNumber";
    case LOADS_REASON_UNTERMINATED_STRING: return "unterminatedString";
    case LOADS_REASON_BAD_ESCAPE: return "badEscape";
    case LOADS_REASON_BAD_UTF8: return "badUtf8";
    case LOADS_REASON_UNPAIRED_SURROGATE: return "unpairedSurrogate";
    case LOADS_REASON_CONTROL_CHARACTER: return "controlCharacter";
    case LOADS_REASON_EXPECTED_COLON: return "expectedColon";
    case LOADS_REASON_EXPECTED_COMMA: return "expectedComma";
    case LOADS_REASON_EXPECTED_CLOSE_BRACKET: return "expectedCloseBracket";
    case LOADS_REASON_EXPECTED_CLOSE_BRACE: return "expectedCloseBrace";
    case LOADS_REASON_TRAILING_DATA: return "trailingData";
    case LOADS_REASON_BYTE_ORDER_MARK: return "byteOrderMark";
    case LOADS_REASON_NONCHARACTER: return "noncharacter";
    case LOADS_REASON_INPUT_TOO_LONG: return "inputTooLong";
    case LOADS_REASON_DEPTH_EXCEEDED: return "depthExceeded";
    case LOADS_REASON_TOKEN_LIMIT: return "tokenLimit";
    case LOADS_REASON_SINK_ABORT: return "sinkAbort";
    case LOADS_REASON_NO_MEMORY: return "noMemory";
    default: return "unknown";
    }
}

static const char *walk_result_name(loads_result r) {
    switch (r) {
    case LOADS_OK: return "ok";
    case LOADS_INVALID: return "invalid";
    case LOADS_LIMIT: return "limit";
    case LOADS_ABORTED: return "aborted";
    case LOADS_NO_MEMORY: return "noMemory";
    default: return "unknown";
    }
}

/* `tape_flat.c:197`'s reason fold, restated for the fold check. */
static uint64_t tape_reject_of(loads_reason r) {
    switch (r) {
    case LOADS_REASON_UNEXPECTED_END: return TAPE_REJECT_UNEXPECTED_END;
    case LOADS_REASON_UNEXPECTED_BYTE: return TAPE_REJECT_UNEXPECTED_BYTE;
    case LOADS_REASON_BAD_LITERAL: return TAPE_REJECT_BAD_LITERAL;
    case LOADS_REASON_BAD_NUMBER: return TAPE_REJECT_BAD_NUMBER;
    case LOADS_REASON_UNTERMINATED_STRING: return TAPE_REJECT_UNTERMINATED_STRING;
    case LOADS_REASON_BAD_ESCAPE: return TAPE_REJECT_BAD_ESCAPE;
    case LOADS_REASON_BAD_UTF8: return TAPE_REJECT_BAD_UTF8;
    case LOADS_REASON_UNPAIRED_SURROGATE: return TAPE_REJECT_UNPAIRED_SURROGATE;
    case LOADS_REASON_CONTROL_CHARACTER: return TAPE_REJECT_CONTROL_CHARACTER;
    case LOADS_REASON_EXPECTED_COLON: return TAPE_REJECT_EXPECTED_COLON;
    case LOADS_REASON_EXPECTED_COMMA: return TAPE_REJECT_EXPECTED_COMMA;
    case LOADS_REASON_EXPECTED_CLOSE_BRACKET: return TAPE_REJECT_EXPECTED_CLOSE_BRACKET;
    case LOADS_REASON_EXPECTED_CLOSE_BRACE: return TAPE_REJECT_EXPECTED_CLOSE_BRACE;
    case LOADS_REASON_TRAILING_DATA: return TAPE_REJECT_TRAILING_DATA;
    case LOADS_REASON_BYTE_ORDER_MARK: return TAPE_REJECT_BYTE_ORDER_MARK;
    case LOADS_REASON_NONCHARACTER: return TAPE_REJECT_NONCHARACTER;
    default: return TAPE_REJECT_NONE;
    }
}

/* ------------------------------------------------------------ staging hook */

void leanllvm_json_tape_flat_dump_ir(const uint8_t *doc, uint64_t n,
                                     const uint32_t *ep, uint64_t nep,
                                     const uint32_t *xp, uint64_t nxp,
                                     int any_hi, int has_xp) {
    (void)doc;
    free(g_ep);
    free(g_xp);
    g_ep = NULL;
    g_xp = NULL;
    g_dumped = 1;
    g_cap_n = n;
    g_nep = nep;
    g_nxp = nxp;
    g_any_hi = any_hi;
    g_has_xp = has_xp;
    g_ep = malloc((size_t)(nep + R6_SENTINELS) * sizeof *g_ep);
    if (!g_ep) die_setup("out of memory copying the staged entry stream");
    memcpy(g_ep, ep, (size_t)(nep + R6_SENTINELS) * sizeof *g_ep);
    g_xp = malloc((size_t)(nxp ? nxp : 1) * sizeof *g_xp);
    if (!g_xp) die_setup("out of memory copying the escape list");
    if (nxp) memcpy(g_xp, xp, (size_t)nxp * sizeof *g_xp);
}

/* --------------------------------------------------------- dispatch wrappers */

loads_result record_walk_nopol(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err) {
    g_arm = "nopol";
    g_policy = 0;
    g_export = "leanllvm_json_zig_walk_val_nopol";
    return leanllvm_json_zig_walk_val_nopol(doc, win, n, ep, xp, nxp, any_hi,
                                            scratch, lim, rec, count,
                                            refuse_reason, refuse_offset, err);
}

loads_result record_walk_pol(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err) {
    g_arm = "pol";
    g_policy = 1;
    g_export = "leanllvm_json_zig_walk_val_pol";
    return leanllvm_json_zig_walk_val_pol(doc, win, n, ep, xp, nxp, any_hi,
                                          scratch, lim, rec, count,
                                          refuse_reason, refuse_offset, err);
}

loads_result record_walk_empty(
    const uint8_t *doc, const uint8_t *win, uint64_t n, const uint32_t *ep,
    const uint32_t *xp, uint64_t nxp, int any_hi, uint8_t *scratch,
    const loads_limits *lim, uint64_t *rec, uint64_t *count,
    uint64_t *refuse_reason, uint64_t *refuse_offset, loads_error *err) {
    g_arm = "empty";
    g_policy = 0;
    g_export = "leanllvm_json_zig_walk_empty";
    return leanllvm_json_zig_walk_empty(doc, win, n, ep, xp, nxp, any_hi,
                                        scratch, lim, rec, count,
                                        refuse_reason, refuse_offset, err);
}

/* -------------------------------------------------------------- utilities */

static uint8_t *read_file(const char *path, uint64_t *n) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "r6-driver: cannot read %s\n", path);
        exit(2);
    }
    if (fseek(f, 0, SEEK_END) != 0) die_setup("seek failed");
    long size = ftell(f);
    if (size < 0) die_setup("tell failed");
    rewind(f);
    uint8_t *buf = malloc((size_t)(size ? size : 1));
    if (!buf) die_setup("out of memory reading a document");
    if (size > 0 && fread(buf, 1, (size_t)size, f) != (size_t)size)
        die_setup("short read");
    fclose(f);
    *n = (uint64_t)size;
    return buf;
}

static unsigned parse_u64(const char *s, uint64_t *out) {
    if (*s == '\0') return 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (!end || *end != '\0') return 0;
    *out = (uint64_t)v;
    return 1;
}

static unsigned copy_field(char *dst, size_t cap, const char *src) {
    size_t len = strlen(src);
    if (len + 1 > cap) return 0;
    memcpy(dst, src, len + 1);
    return 1;
}

static int load_cases(const char *path, Case *cases, int max) {
    FILE *f = fopen(path, "r");
    if (!f) die_setup("cannot open the case table");
    char line[4096];
    int count = 0;
    while (fgets(line, sizeof line, f)) {
        size_t len = strlen(line);
        if (len && line[len - 1] == '\n') line[--len] = '\0';
        if (len && line[len - 1] == '\r') line[--len] = '\0';
        if (len == 0 || line[0] == '#') continue;
        char *f1 = line;
        char *t1 = strchr(f1, '\t');
        if (!t1) die_setup("malformed case table row");
        *t1 = '\0';
        if (strcmp(f1, "name") == 0) continue;
        char *f2 = t1 + 1;
        char *t2 = strchr(f2, '\t');
        if (!t2) die_setup("malformed case table row");
        *t2 = '\0';
        char *f3 = t2 + 1;
        char *t3 = strchr(f3, '\t');
        if (!t3) die_setup("malformed case table row");
        *t3 = '\0';
        char *f4 = t3 + 1;
        char *t4 = strchr(f4, '\t');
        if (!t4) die_setup("malformed case table row");
        *t4 = '\0';
        char *f5 = t4 + 1;
        char *t5 = strchr(f5, '\t');
        if (!t5) die_setup("malformed case table row");
        *t5 = '\0';
        char *f6 = t5 + 1;
        if (strchr(f6, '\t')) die_setup("malformed case table row");
        if (count >= max) die_setup("too many cases in the table");
        Case *c = &cases[count];
        if (!copy_field(c->name, sizeof c->name, f1) ||
            !copy_field(c->path, sizeof c->path, f2) ||
            !copy_field(c->cls, sizeof c->cls, f3) ||
            !parse_u64(f4, &c->depth) || !parse_u64(f5, &c->bytes) ||
            !copy_field(c->sha, sizeof c->sha, f6))
            die_setup("malformed case table row");
        if (strlen(c->sha) != 64) die_setup("malformed sha256 in the case table");
        count++;
    }
    fclose(f);
    if (count == 0) die_setup("empty case table");
    return count;
}

static void verify_corpus(const Case *cases, int count) {
    for (int i = 0; i < count; i++) {
        uint64_t n = 0;
        uint8_t *doc = read_file(cases[i].path, &n);
        char hex[65];
        sha256_hex(doc, n, hex);
        if (n != cases[i].bytes || strcmp(hex, cases[i].sha) != 0) {
            fprintf(stderr,
                    "r6-driver: corpus mismatch case=%s bytes=%" PRIu64
                    " sha256=%s\n",
                    cases[i].name, n, hex);
            free(doc);
            exit(2);
        }
        free(doc);
    }
}

/* The canary region starts at `cap`; the caller's tape before it is filled
 * with PATTERN so an untouched slot can be recognized. */
static void fill_tape(uint64_t *rec, uint64_t cap) {
    for (uint64_t i = 0; i < cap; i++) rec[i] = PATTERN;
    for (uint64_t i = 0; i < TAPE_CANARY_WORDS; i++) rec[cap + i] = CANARY;
}

static int canary_ok(const uint64_t *rec, uint64_t cap) {
    for (uint64_t i = 0; i < TAPE_CANARY_WORDS; i++)
        if (rec[cap + i] != CANARY) return 0;
    return 1;
}

static int tail_untouched(const uint64_t *rec, uint64_t from, uint64_t cap) {
    for (uint64_t i = from; i < cap; i++)
        if (rec[i] != PATTERN) return 0;
    return 1;
}

static uint64_t write_high(const uint64_t *rec, uint64_t cap) {
    uint64_t high = 0;
    for (uint64_t i = 0; i < cap; i++)
        if (rec[i] != PATTERN) high = i + 1;
    return high;
}

static void print_words(const uint64_t *rec, uint64_t count) {
    for (uint64_t i = 0; i < count; i++) {
        if (i) putchar(',');
        printf("%016" PRIx64, rec[i]);
    }
}

/* `tape_flat.c:221`'s keyword derivation for a `badLiteral` refusal: scan
   back over the keyword's letters, then read the first byte — `n` null, `t`
   true, `f` false, anything else null. */
static uint64_t literal_of(const uint8_t *b, uint64_t n, uint64_t off) {
    uint64_t i = off;
    if (n == 0) return 0;
    if (i >= n) i = n - 1;
    while (i > 0) {
        uint8_t c = b[i - 1];
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) i--;
        else break;
    }
    if (b[i] == 'n') return 0;
    if (b[i] == 't') return 1;
    if (b[i] == 'f') return 2;
    return 0;
}

/* The pinned public fold (`tape_flat.c:557-586`), restated for the check. */
static void fold_walk(loads_result r, const loads_error *err, uint64_t count,
                      uint64_t refuse_reason, uint64_t refuse_offset,
                      const uint8_t *data, uint64_t n, tape_outcome *f) {
    memset(f, 0, sizeof *f);
    if (r == LOADS_OK) {
        f->status = TAPE_STATUS_OK;
        f->count = count;
    } else if (r == LOADS_INVALID) {
        f->status = TAPE_STATUS_INVALID;
        f->reason = tape_reject_of((loads_reason)err->reason);
        f->offset = err->offset;
        if (f->reason == TAPE_REJECT_UNEXPECTED_BYTE)
            f->found = err->offset < n ? data[err->offset] : 0;
        else if (f->reason == TAPE_REJECT_BAD_LITERAL)
            f->lit = literal_of(data, n, err->offset);
    } else if (r == LOADS_LIMIT) {
        if ((loads_reason)err->reason == LOADS_REASON_DEPTH_EXCEEDED) {
            f->status = TAPE_STATUS_DEPTH_EXCEEDED;
            f->offset = err->offset;
        } else {
            f->status = TAPE_STATUS_OUT_OF_CAPACITY;
            f->offset = err->offset;
        }
    } else if (r == LOADS_ABORTED) {
        if (refuse_reason != 0) {
            f->status = TAPE_STATUS_INVALID;
            f->reason = refuse_reason;
            f->offset = refuse_offset;
        } else {
            f->status = TAPE_STATUS_OUT_OF_CAPACITY;
            f->offset = err->offset;
        }
    } else {
        f->status = TAPE_STATUS_NO_MEMORY;
    }
}

/* The `badLiteral` fold branch on keywords the corpus never reaches: a partial
   keyword must still name its keyword by the first keyword byte, so a
   whole-keyword comparison (which reports 0 for both probes) fails here. */
static int literal_control(void) {
    static const struct {
        const char *name;
        uint8_t doc[8];
        uint64_t n;
        uint64_t offset;
        uint64_t lit;
    } probes[] = {
        {"tru", {'[', 't', 'r', 'u', ']'}, 5, 4, 1},
        {"fals", {'[', 'f', 'a', 'l', 's', ']'}, 6, 5, 2},
    };
    for (size_t i = 0; i < sizeof probes / sizeof probes[0]; i++) {
        uint64_t n = probes[i].n;
        uint64_t cap = n;
        uint64_t *rec =
            malloc((size_t)(cap + TAPE_CANARY_WORDS) * sizeof *rec);
        if (!rec) {
            fprintf(stderr, "literal-control: out of memory for case %s\n",
                    probes[i].name);
            free(g_ep);
            free(g_xp);
            g_ep = NULL;
            g_xp = NULL;
            return 1;
        }
        fill_tape(rec, cap);
        tape_outcome out;
        memset(&out, 0, sizeof out);
        leanllvm_json_tape_flat(probes[i].doc, n, n, 128, n, rec, cap, &out);

        const char *fault = NULL;
        if (!canary_ok(rec, cap)) {
            fault = "canary violated";
        } else if (out.status != TAPE_STATUS_INVALID) {
            fault = "public status is not invalid";
        } else if (out.reason != TAPE_REJECT_BAD_LITERAL) {
            fault = "public reason is not badLiteral";
        } else if (out.offset != probes[i].offset) {
            fault = "public offset is not the probe offset";
        } else if (out.lit != probes[i].lit) {
            fault = "public lit is not the probe keyword";
        } else {
            loads_error err;
            memset(&err, 0, sizeof err);
            err.result = LOADS_INVALID;
            err.reason = LOADS_REASON_BAD_LITERAL;
            err.offset = out.offset;
            tape_outcome folded;
            fold_walk(LOADS_INVALID, &err, 0, 0, 0, probes[i].doc, n, &folded);
            if (folded.status != out.status || folded.reason != out.reason ||
                folded.offset != out.offset || folded.lit != out.lit)
                fault = "restated fold disagrees with the public outcome";
        }
        if (fault) {
            fprintf(stderr,
                    "literal-control: case %s failed: %s (status=%" PRIu64
                    " reason=%" PRIu64 " offset=%" PRIu64 " lit=%" PRIu64
                    ")\n",
                    probes[i].name, fault, out.status, out.reason, out.offset,
                    out.lit);
            free(rec);
            free(g_ep);
            free(g_xp);
            g_ep = NULL;
            g_xp = NULL;
            return 1;
        }
        printf("literal-control: ok case=%s lit=%" PRIu64 " offset=%" PRIu64
               "\n",
               probes[i].name, out.lit, out.offset);
        free(rec);
    }
    free(g_ep);
    free(g_xp);
    g_ep = NULL;
    g_xp = NULL;
    return 0;
}

static const char *pfold(const tape_outcome *pub, const tape_outcome *f,
                         const uint64_t *pubrec, const uint64_t *wrec) {
    if (pub->status != f->status || pub->reason != f->reason ||
        pub->offset != f->offset || pub->count != f->count ||
        pub->found != f->found || pub->lit != f->lit)
        return "diverge";
    if (pub->status == TAPE_STATUS_OK) {
        if (pub->count != f->count) return "diverge";
        for (uint64_t i = 0; i < pub->count; i++)
            if (pubrec[i] != wrec[i]) return "diverge";
    }
    return "agree";
}

/* --------------------------------------------------------------- one case */

static void run_case(const Case *c, FILE *dump) {
    uint64_t n = 0;
    uint8_t *doc = read_file(c->path, &n);
    if (n != c->bytes) die_case("document length changed", c->name);

    g_dumped = 0;
    g_arm = "none";
    g_policy = -1;
    g_export = "none";
    free(g_ep);
    free(g_xp);
    g_ep = NULL;
    g_xp = NULL;

    uint64_t cap = n > 0 ? n : 1;
    uint64_t *pubrec = malloc((size_t)(cap + TAPE_CANARY_WORDS) * sizeof *pubrec);
    if (!pubrec) die_setup("out of memory allocating the public tape");
    fill_tape(pubrec, cap);
    tape_outcome out;
    memset(&out, 0, sizeof out);

    uint64_t max_tokens = n > 0 ? n : 1;
    uint64_t status = leanllvm_json_tape_flat(doc, n, n, c->depth, max_tokens,
                                              pubrec, cap, &out);
    (void)status;
    if (!canary_ok(pubrec, cap)) {
        printf("canary violated case=%s\n", c->name);
        exit(1);
    }
    if (out.status == TAPE_STATUS_OK && !tail_untouched(pubrec, out.count, cap)) {
        printf("canary violated case=%s\n", c->name);
        exit(1);
    }

    /* Direct observation. */
    loads_result wr = LOADS_NO_MEMORY;
    const char *wresult_text = "none";
    loads_error werr;
    memset(&werr, 0, sizeof werr);
    uint64_t wcount = 0;
    uint64_t wrefuse_reason = 0;
    uint64_t wrefuse_offset = 0;
    const char *wcanary = "n/a";
    const char *wscratch = "n/a";
    uint64_t writehigh = 0;
    const char *fold = "n/a";
    uint64_t *wrec = NULL;
    int direct = g_dumped && g_ep != NULL;

    if (direct) {
        /* The walk reads through its own padded window. */
        uint64_t wlen = 3 + n + 128;
        uint8_t *win = calloc((size_t)wlen, 1);
        if (!win) die_setup("out of memory allocating the walk window");
        memcpy(win + 3, doc, (size_t)n);

        uint64_t scratch_len = n + 64;
        uint8_t *scratch = malloc((size_t)(scratch_len ? scratch_len : 1));
        if (!scratch) die_setup("out of memory allocating scratch");
        memset(scratch, SCRATCH_PATTERN, (size_t)scratch_len);

        wrec = malloc((size_t)(cap + TAPE_CANARY_WORDS) * sizeof *wrec);
        if (!wrec) die_setup("out of memory allocating the walk tape");
        fill_tape(wrec, cap);

        loads_limits lim;
        lim.max_input_bytes = n;
        lim.max_depth = c->depth;
        lim.max_tokens = max_tokens;

        const uint8_t *winp = win + 3;
        if (strcmp(g_arm, "nopol") == 0)
            wr = leanllvm_json_zig_walk_val_nopol(doc, winp, n, g_ep, g_xp,
                                                  g_nxp, g_any_hi, scratch,
                                                  &lim, wrec, &wcount,
                                                  &wrefuse_reason,
                                                  &wrefuse_offset, &werr);
        else if (strcmp(g_arm, "pol") == 0)
            wr = leanllvm_json_zig_walk_val_pol(doc, winp, n, g_ep, g_xp,
                                                g_nxp, g_any_hi, scratch,
                                                &lim, wrec, &wcount,
                                                &wrefuse_reason,
                                                &wrefuse_offset, &werr);
        else if (strcmp(g_arm, "empty") == 0)
            wr = leanllvm_json_zig_walk_empty(doc, winp, n, g_ep, g_xp,
                                              g_nxp, g_any_hi, scratch, &lim,
                                              wrec, &wcount, &wrefuse_reason,
                                              &wrefuse_offset, &werr);
        else
            die_setup("the dispatch hook recorded no arm");

        int scratch_ok = 1;
        for (uint64_t i = 0; i < scratch_len; i++)
            if (scratch[i] != SCRATCH_PATTERN) {
                scratch_ok = 0;
                break;
            }
        writehigh = write_high(wrec, cap);

        if (g_control_canary && strcmp(g_control_canary, c->name) == 0)
            wrec[cap] ^= 0x5A5A5A5A5A5A5A5AULL;

        int cok = canary_ok(wrec, cap);
        if (cok && wr == LOADS_OK) cok = tail_untouched(wrec, wcount, cap);
        wcanary = cok ? "ok" : "violated";
        wscratch = scratch_ok ? "ok" : "violated";

        if (!cok) {
            printf("canary violated case=%s\n", c->name);
            exit(1);
        }
        if (!scratch_ok) {
            printf("scratch violated case=%s\n", c->name);
            exit(1);
        }

        wresult_text = walk_result_name(wr);
        tape_outcome folded;
        fold_walk(wr, &werr, wcount, wrefuse_reason, wrefuse_offset, doc, n,
                  &folded);
        fold = pfold(&out, &folded, pubrec, wrec);
        if (strcmp(fold, "agree") != 0) {
            fprintf(stderr,
                    "r6-driver: fold mismatch case=%s public=%" PRIu64 "/%" PRIu64
                    "/%" PRIu64 " walk=%" PRIu64 "/%" PRIu64 "/%" PRIu64 "\n",
                    c->name, out.status, out.reason, out.offset, folded.status,
                    folded.reason, folded.offset);
            exit(1);
        }

        free(win);
        free(scratch);
    }

    /* Observation line. */
    printf("case\t%s\tclass=%s\tarm=%s\tstatus=%s\treason=%s\toffset=%" PRIu64
           "\tcount=%" PRIu64 "\twords=",
           c->name, c->cls, g_arm, public_status_name(out.status),
           public_reason_name(out.reason), out.offset, out.count);
    if (out.status == TAPE_STATUS_OK) print_words(pubrec, out.count);
    printf("\tfound=%" PRIu64 "\tlit=%" PRIu64 "\twresult=%s\twreason=%s"
           "\twoffset=%" PRIu64 "\twcount=%" PRIu64 "\twrefuse=",
           out.found, out.lit, wresult_text, walk_reason_name(werr.reason),
           werr.offset, wcount);
    if (wrefuse_reason != 0)
        printf("%s,%" PRIu64, public_reason_name(wrefuse_reason), wrefuse_offset);
    else
        printf("none,0");
    printf("\twcanary=%s\twscratch=%s\twritehigh=%" PRIu64 "\tpfold=%s"
           "\tstage=%s\n",
           wcanary, wscratch, writehigh, fold, g_dumped ? "dumped" : "refused");

    /* Dump line, after the public call so the arm is the observed one. */
    if (dump && g_dumped) {
        fprintf(dump, "case\t%s\tn=%" PRIu64 "\tnep=%" PRIu64
                      "\tanyhi=%d\thasxp=%d\tnxp=%" PRIu64 "\tarm=%s\tvpolicy=%d"
                      "\texport=%s\tep=",
                c->name, g_cap_n, g_nep, g_any_hi, g_has_xp, g_nxp, g_arm,
                g_policy, g_export);
        for (uint64_t i = 0; i < g_nep + R6_SENTINELS; i++) {
            if (i) fputc(',', dump);
            fprintf(dump, "%08" PRIx32, g_ep[i]);
        }
        fprintf(dump, "\txp=");
        for (uint64_t i = 0; i < g_nxp; i++) {
            if (i) fputc(',', dump);
            fprintf(dump, "%08" PRIx32, g_xp[i]);
        }
        fputc('\n', dump);
    }

    free(pubrec);
    free(wrec);
    free(doc);
}

int main(int argc, char **argv) {
    const char *table = NULL;
    const char *dump_path = NULL;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--cases") == 0 && i + 1 < argc) {
            table = argv[++i];
        } else if (strcmp(argv[i], "--dump") == 0 && i + 1 < argc) {
            dump_path = argv[++i];
        } else if (strcmp(argv[i], "--control-canary") == 0 && i + 1 < argc) {
            g_control_canary = argv[++i];
        } else if (strcmp(argv[i], "--control-literal") == 0) {
            return literal_control();
        } else {
            fprintf(stderr, "r6-driver: unknown argument %s\n", argv[i]);
            return 2;
        }
    }
    if (!table) {
        fprintf(stderr, "r6-driver: --cases is required\n");
        return 2;
    }
    if (!dump_path) {
        fprintf(stderr, "r6-driver: --dump is required\n");
        return 2;
    }

    static Case cases[MAX_CASES];
    int count = load_cases(table, cases, MAX_CASES);
    verify_corpus(cases, count);

    FILE *dump = fopen(dump_path, "w");
    if (!dump) die_setup("cannot open the stage dump for writing");

    int controlled = 0;
    for (int i = 0; i < count; i++) {
        if (g_control_canary && strcmp(g_control_canary, cases[i].name) == 0)
            controlled = 1;
        run_case(&cases[i], dump);
    }
    if (g_control_canary && !controlled) {
        fprintf(stderr, "r6-driver: control-canary case %s is not in the table\n",
                g_control_canary);
        return 2;
    }
    fclose(dump);
    free(g_ep);
    free(g_xp);
    return 0;
}
