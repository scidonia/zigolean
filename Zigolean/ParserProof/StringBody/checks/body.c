/* body.c -- native differential check for the string-body validator.
 *
 * Reads the row table printed by `checks/Emit.lean` (twenty fields: name, doc
 * bytes, quote, close, escape table, the pinned validator's expected
 * ret/reason/off/xj, and the Lean model's ret/reason/off), drives the pinned
 * `llzig_validate_body` on each row, and compares the observation with both
 * the expected column and the model column. A disagreement prints
 *
 *   MISMATCH <name> <field> expected <x> got <y>
 *
 * and the run exits nonzero. A green run prints `checked <n> rows` and exits
 * zero. An absent `reason`/`off` in the table is `-`: acceptance must leave
 * the cell at its sentinel, and a refusal must write it.
 *
 * The harness never copies the pinned sources into the repository: `body.sh`
 * compiles it against `c_helpers.c` in place.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern int llzig_validate_body(const uint8_t *win, uint32_t quote,
                               uint32_t close, const uint32_t *xp,
                               uint64_t *xj, uint64_t nxp, int *reason,
                               uint64_t *off);

#define BUF 256
#define REASON_SENTINEL 0x5A5A5A5Au
#define OFF_SENTINEL 0xDEADBEEFCAFEBABEull

static int failures;

static void mismatch(const char *name, const char *field, uint64_t want,
                     uint64_t got) {
    printf("MISMATCH %s %s expected %" PRIu64 " got %" PRIu64 "\n", name,
           field, want, got);
    failures++;
}

static void expect_eq(const char *name, const char *field, uint64_t want,
                      uint64_t got) {
    if (want != got) mismatch(name, field, want, got);
}

/* Parse a comma-separated decimal list into `out`; return its length. */
static size_t parse_bytes(const char *s, uint8_t *out) {
    size_t n = 0;
    while (*s != '\0' && n < BUF) {
        char *end = NULL;
        out[n++] = (uint8_t)strtoul(s, &end, 10);
        s = end;
        if (*s == ',') s++;
    }
    return n;
}

static size_t parse_words(const char *s, uint32_t *out, size_t cap) {
    size_t n = 0;
    while (*s != '\0' && n < cap) {
        char *end = NULL;
        out[n++] = (uint32_t)strtoul(s, &end, 10);
        s = end;
        if (*s == ',') s++;
    }
    return n;
}

/* -1 for an absent answer, otherwise the decimal value. */
static long parse_opt(const char *s) {
    if (s[0] == '-' && s[1] == '\0') return -1;
    return (long)strtoul(s, NULL, 10);
}

/* Compare an expected/absent cell: `absent` selects the sentinel. */
static void expect_cell(const char *name, const char *field, long want,
                        uint64_t got, uint64_t sentinel) {
    uint64_t want_value = want < 0 ? sentinel : (uint64_t)want;
    expect_eq(name, field, want_value, got);
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s <model.tsv>\n", argv[0]);
        return 2;
    }
    FILE *f = fopen(argv[1], "r");
    if (f == NULL) {
        perror(argv[1]);
        return 2;
    }

    char line[4096];
    int rows = 0;
    while (fgets(line, sizeof line, f) != NULL) {
        line[strcspn(line, "\n")] = '\0';
        if (line[0] == '\0') continue;

        char *fields[12];
        int nf = 0;
        char *p = line;
        while (nf < 12) {
            fields[nf++] = p;
            char *tab = strchr(p, '\t');
            if (tab == NULL) break;
            *tab = '\0';
            p = tab + 1;
        }
        if (nf != 12) {
            fprintf(stderr, "body: malformed row: %s\n", line);
            fclose(f);
            return 2;
        }

        const char *name = fields[0];
        uint8_t win[BUF];
        memset(win, 0, sizeof win);
        parse_bytes(fields[1], win);
        uint32_t quote = (uint32_t)strtoul(fields[2], NULL, 10);
        uint32_t close = (uint32_t)strtoul(fields[3], NULL, 10);
        uint32_t xp[16];
        memset(xp, 0, sizeof xp);
        size_t nxp = parse_words(fields[4], xp, 16);
        long exp_ret = parse_opt(fields[5]);
        long exp_reason = parse_opt(fields[6]);
        long exp_off = parse_opt(fields[7]);
        long exp_xj = parse_opt(fields[8]);
        long m_ret = parse_opt(fields[9]);
        long m_reason = parse_opt(fields[10]);
        long m_off = parse_opt(fields[11]);

        uint64_t xj = 0;
        int reason = (int)REASON_SENTINEL;
        uint64_t off = OFF_SENTINEL;
        int rc = llzig_validate_body(win, quote, close, xp, &xj, nxp, &reason,
                                     &off);

        /* The pinned validator against the expected column. */
        expect_eq(name, "ret", (uint64_t)exp_ret, (uint64_t)(unsigned)rc);
        expect_cell(name, "reason", exp_reason, (uint64_t)(uint32_t)reason,
                    (uint64_t)REASON_SENTINEL);
        expect_cell(name, "off", exp_off, off, OFF_SENTINEL);
        expect_eq(name, "xj", (uint64_t)exp_xj, xj);

        /* The Lean model against the pinned validator. */
        expect_eq(name, "model-ret", (uint64_t)m_ret, (uint64_t)(unsigned)rc);
        expect_cell(name, "model-reason", m_reason, (uint64_t)(uint32_t)reason,
                    (uint64_t)REASON_SENTINEL);
        expect_cell(name, "model-off", m_off, off, OFF_SENTINEL);

        rows++;
    }
    fclose(f);

    if (failures) {
        printf("%d mismatched assertion(s) over %d rows\n", failures, rows);
        return 1;
    }
    printf("checked %d rows\n", rows);
    return 0;
}
