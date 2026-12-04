/* harness.c -- native check for the five linked C helpers.
 *
 * The declarations below mirror walk.zig:110-143: the same five symbols, the
 * same scalar and scalar-pointer parameters, and no struct crosses the
 * boundary.  Each case drives one helper through that C ABI on a defined input
 * and asserts the exact observation the extern contract states -- the
 * form/result, every output cell, the decoded prefix, the escape cursor and
 * the error offset -- plus the frame: the input buffers are byte-identical
 * after the call and the guard bytes after the writable extents still hold
 * their fill.
 *
 * `--control` changes one expected observation (the escaped string_body form,
 * 2 -> 1).  The suite must then print `MISMATCH string_body/escaped` and exit
 * nonzero; a harness that accepts the wrong expectation is vacuous.
 *
 * The buffers are sized by the contracts: `dst` is `len + US_SLACK` writable
 * with US_SLACK = 64 (escape.h asks for the whole extent the pinned expander
 * can write), and `base + n + 31` is readable for the payload of string_body.
 */
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int llzig_string_body(const uint8_t *base, uint64_t n, const uint8_t *p,
                             uint64_t len, uint8_t *dst, uint64_t *outn,
                             const uint32_t *xp, uint64_t *xj, uint64_t nxp,
                             uint64_t *err_off);
extern void llzig_gap_recover(const uint8_t *b, uint64_t n, const uint32_t *ix,
                              uint64_t nix, uint64_t k, uint64_t pos,
                              int *has_err, uint64_t *err_off);
extern unsigned llzig_body_scan(const uint8_t *p, uint64_t n, uint64_t *nc,
                                uint64_t *sur);
extern uint64_t llzig_source_offset(const uint8_t *b, uint64_t quote,
                                    uint64_t close, uint64_t d);
extern int llzig_validate_body(const uint8_t *win, uint32_t quote,
                               uint32_t close, const uint32_t *xp,
                               uint64_t *xj, uint64_t nxp, int *reason,
                               uint64_t *off);

#define GUARD 0xA5u
#define US_SLACK 64u
#define BUF 512u

/* Sentinels for cells the contract says are written in every form. */
#define OUTN_SENTINEL 0xDEADBEEFCAFEBABEull
#define OFF_SENTINEL 0xDEADBEEFCAFEBABEull
/* Sentinels for cells the contract says may stay untouched. */
#define REASON_SENTINEL 0x5A5A5A5A
#define UNTOUCHED_SENTINEL 0x5A5A5A5A5A5A5A5Aull

static int failures;
static int control_mode;

static void mismatch_u64(const char *name, const char *field, uint64_t want,
                         uint64_t got) {
    printf("MISMATCH %s %s expected %" PRIu64 " got %" PRIu64 "\n", name, field,
           want, got);
    failures++;
}

static void expect_u64(const char *name, const char *field, uint64_t want,
                       uint64_t got) {
    if (want != got) mismatch_u64(name, field, want, got);
}

static void expect_same(const char *name, const char *field,
                        const uint8_t *want, const uint8_t *got, size_t n) {
    for (size_t i = 0; i < n; i++) {
        if (want[i] != got[i]) {
            printf("MISMATCH %s %s byte %zu expected %02x got %02x\n", name,
                   field, i, want[i], got[i]);
            failures++;
            return;
        }
    }
}

static void expect_guard(const char *name, const char *field, const uint8_t *p,
                         size_t n) {
    for (size_t i = 0; i < n; i++) {
        if (p[i] != GUARD) {
            printf("MISMATCH %s %s byte %zu expected %02x got %02x\n", name,
                   field, i, GUARD, p[i]);
            failures++;
            return;
        }
    }
}

static void expect_bytes(const char *name, const char *field,
                         const uint8_t *want, const uint8_t *got, size_t n) {
    expect_same(name, field, want, got, n);
}

static void print_dst(const uint8_t *dst, int len) {
    printf(" dst=");
    for (int i = 0; i < len; i++)
        printf(i ? " %02x" : "%02x", (unsigned)dst[i]);
}

/* string_body: base is the whole document, p = base + quote + 1 and
 * len = close - quote - 1.  dst carries len + US_SLACK writable bytes. */
static void case_string_body(const char *name, const uint8_t *src, size_t n,
                             uint32_t quote, uint32_t close,
                             const uint32_t *xpv, uint64_t nxp, uint64_t xj0,
                             int want_form, uint64_t want_outn,
                             uint64_t want_xj, uint64_t want_err,
                             const uint8_t *want_dst, int want_dst_len,
                             int want_dst_untouched) {
    uint8_t doc[BUF], doc_snap[BUF], dst[BUF];
    uint32_t xp[8], xp_snap[8];
    uint64_t len = (uint64_t)close - (uint64_t)quote - 1;
    size_t dst_end = (size_t)len + US_SLACK;
    uint64_t outn = OUTN_SENTINEL, xj = xj0, err_off = OFF_SENTINEL;

    memset(doc, GUARD, sizeof doc);
    memcpy(doc, src, n);
    memcpy(doc_snap, doc, sizeof doc);
    memset(dst, GUARD, sizeof dst);
    memset(xp, GUARD, sizeof xp);
    for (uint64_t i = 0; i < nxp; i++) xp[i] = xpv[i];
    memcpy(xp_snap, xp, sizeof xp);

    int form = llzig_string_body(doc, n, doc + quote + 1, len, dst, &outn, xp,
                                 &xj, nxp, &err_off);

    printf("%s form=%d outn=%" PRIu64 " xj=%" PRIu64 " err_off=%" PRIu64, name,
           form, outn, xj, err_off);
    if (want_dst_untouched)
        printf(" dst=untouched");
    else if (want_dst_len > 0)
        print_dst(dst, want_dst_len);
    printf("\n");

    expect_u64(name, "form", (uint64_t)want_form, (uint64_t)form);
    expect_u64(name, "outn", want_outn, outn);
    expect_u64(name, "xj", want_xj, xj);
    expect_u64(name, "err_off", want_err, err_off);
    expect_same(name, "base frame", doc_snap, doc, sizeof doc);
    expect_same(name, "escape list frame", (const uint8_t *)xp_snap,
                (const uint8_t *)xp, sizeof xp);
    if (want_dst_untouched) {
        expect_guard(name, "dst untouched", dst, sizeof dst);
    } else {
        if (want_dst_len > 0)
            expect_bytes(name, "dst prefix", want_dst, dst,
                         (size_t)want_dst_len);
        expect_guard(name, "dst slack frame", dst + dst_end,
                     sizeof dst - dst_end);
    }
}

static void case_gap_recover(const char *name, const uint8_t *bv, size_t n,
                             uint32_t ix0, uint64_t pos, int want_has,
                             uint64_t want_off) {
    uint8_t b[BUF], b_snap[BUF];
    uint32_t ix[4], ix_snap[4];
    int has_err = -12345;
    uint64_t err_off = OFF_SENTINEL;

    memset(b, GUARD, sizeof b);
    memcpy(b, bv, n);
    memcpy(b_snap, b, sizeof b);
    memset(ix, GUARD, sizeof ix);
    ix[0] = ix0;
    memcpy(ix_snap, ix, sizeof ix);

    llzig_gap_recover(b, n, ix, UINT64_MAX, 0, pos, &has_err, &err_off);

    printf("%s has_err=%d err_off=%" PRIu64 "\n", name, has_err, err_off);

    expect_u64(name, "has_err", (uint64_t)want_has, (uint64_t)has_err);
    expect_u64(name, "err_off", want_off, err_off);
    expect_same(name, "input frame", b_snap, b, sizeof b);
    expect_same(name, "index frame", (const uint8_t *)ix_snap,
                (const uint8_t *)ix, sizeof ix);
}

static void case_body_scan(const char *name, const uint8_t *pv, size_t n,
                           unsigned want_flags, uint64_t want_nc,
                           uint64_t want_sur) {
    uint8_t p[BUF], p_snap[BUF];
    uint64_t nc = OUTN_SENTINEL, sur = OUTN_SENTINEL;

    memset(p, GUARD, sizeof p);
    memcpy(p, pv, n);
    memcpy(p_snap, p, sizeof p);

    unsigned flags = llzig_body_scan(p, n, &nc, &sur);

    printf("%s flags=%u nc=%" PRIu64, name, flags, nc);
    if (sur == UINT64_MAX)
        printf(" sur=UINT64_MAX");
    else
        printf(" sur=%" PRIu64, sur);
    printf("\n");

    expect_u64(name, "flags", (uint64_t)want_flags, (uint64_t)flags);
    expect_u64(name, "nc", want_nc, nc);
    expect_u64(name, "sur", want_sur, sur);
    expect_same(name, "input frame", p_snap, p, sizeof p);
}

static void case_source_offset(const char *name, const uint8_t *bv, size_t n,
                               uint64_t quote, uint64_t close, uint64_t d,
                               uint64_t want) {
    uint8_t b[BUF], b_snap[BUF];
    memset(b, GUARD, sizeof b);
    memcpy(b, bv, n);
    memcpy(b_snap, b, sizeof b);

    uint64_t got = llzig_source_offset(b, quote, close, d);

    printf("%s result=%" PRIu64 "\n", name, got);

    expect_u64(name, "result", want, got);
    expect_same(name, "input frame", b_snap, b, sizeof b);
}

static void case_validate_body(const char *name, const uint8_t *wv, size_t n,
                               uint32_t quote, uint32_t close,
                               const uint32_t *xpv, uint64_t nxp,
                               uint64_t xj0, int want_rc, int want_reason,
                               uint64_t want_off, uint64_t want_xj,
                               int want_cells_untouched) {
    uint8_t win[BUF], win_snap[BUF];
    uint32_t xp[8], xp_snap[8];
    uint64_t xj = xj0;
    int reason = REASON_SENTINEL;
    uint64_t off = UNTOUCHED_SENTINEL;

    memset(win, GUARD, sizeof win);
    memcpy(win, wv, n);
    memcpy(win_snap, win, sizeof win);
    memset(xp, GUARD, sizeof xp);
    for (uint64_t i = 0; i < nxp; i++) xp[i] = xpv[i];
    memcpy(xp_snap, xp, sizeof xp);

    int rc = llzig_validate_body(win, quote, close, xp, &xj, nxp, &reason,
                                 &off);

    printf("%s rc=%d xj=%" PRIu64, name, rc, xj);
    if ((uint32_t)reason == (uint32_t)REASON_SENTINEL)
        printf(" reason=unchanged");
    else
        printf(" reason=%d", reason);
    if (off == UNTOUCHED_SENTINEL)
        printf(" off=unchanged");
    else
        printf(" off=%" PRIu64, off);
    printf("\n");

    expect_u64(name, "rc", (uint64_t)want_rc, (uint64_t)(unsigned)rc);
    expect_u64(name, "xj", want_xj, xj);
    if (want_cells_untouched) {
        expect_u64(name, "reason", (uint64_t)REASON_SENTINEL,
                   (uint64_t)(uint32_t)reason);
        expect_u64(name, "off", UNTOUCHED_SENTINEL, off);
    } else {
        expect_u64(name, "reason", (uint64_t)want_reason,
                   (uint64_t)(uint32_t)reason);
        expect_u64(name, "off", want_off, off);
    }
    expect_same(name, "input frame", win_snap, win, sizeof win);
    expect_same(name, "escape list frame", (const uint8_t *)xp_snap,
                (const uint8_t *)xp, sizeof xp);
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--control") == 0) {
        control_mode = 1;
    } else if (argc != 1) {
        fprintf(stderr, "usage: %s [--control]\n", argv[0]);
        return 2;
    }

    /* string_body inputs. */
    static const uint8_t s_plain[] = {'"', 'a', 'b', 'c', '"'};
    static const uint8_t s_escaped[] = {'"', 'a', '\\', 'n', 'b', '"'};
    static const uint8_t s_bad[] = {'"', 'a', '\\', 'q', '"'};
    static const uint32_t xp_2[] = {2};
    static const uint8_t dst_a_n_b[] = {0x61, 0x0A, 0x62};

    case_string_body("string_body/plain", s_plain, sizeof s_plain, 0, 4, NULL,
                     0, 0, 1, 3, 0, 0, NULL, 0, 1);
    case_string_body("string_body/escaped", s_escaped, sizeof s_escaped, 0, 5,
                     xp_2, 1, 0, control_mode ? 1 : 2, 3, 1, 0, dst_a_n_b, 3,
                     0);
    case_string_body("string_body/bad_escape", s_bad, sizeof s_bad, 0, 4, xp_2,
                     1, 0, 0, 0, 1, 2, NULL, 0, 0);

    /* gap_recover inputs. */
    static const uint8_t g_clean[] = {'1', '2'};
    static const uint8_t g_extra[] = {'1', ' ', '2'};
    static const uint8_t g_bad[] = {'x', ' ', '2'};

    case_gap_recover("gap_recover/clean", g_clean, sizeof g_clean, 2, 0, 0, 0);
    case_gap_recover("gap_recover/extra_token", g_extra, sizeof g_extra, 3, 0,
                     1, 2);
    case_gap_recover("gap_recover/bad_scalar", g_bad, sizeof g_bad, 3, 0, 1, 0);

    /* body_scan inputs. */
    static const uint8_t bs_nonchar[] = {0xEF, 0xBF, 0xBE};
    static const uint8_t bs_surrogate[] = {0xED, 0xA0, 0x80};
    static const uint8_t bs_clean[] = {'a', 'b', 'c'};
    static const uint8_t bs_both[] = {0xEF, 0xBF, 0xBE, 0xED, 0xA0, 0x80};

    case_body_scan("body_scan/noncharacter", bs_nonchar, sizeof bs_nonchar, 1,
                   0, UINT64_MAX);
    case_body_scan("body_scan/surrogate", bs_surrogate, sizeof bs_surrogate, 2,
                   0, 0);
    case_body_scan("body_scan/clean", bs_clean, sizeof bs_clean, 0, 0,
                   UINT64_MAX);
    case_body_scan("body_scan/both", bs_both, sizeof bs_both, 3, 0, 3);

    /* source_offset inputs. */
    static const uint8_t so_escape[] = {'"', '\\', 'u', '0', '0', '4', '1', '"'};
    static const uint8_t so_after[] = {'"', '\\', 'u', '0', '0', '4', '1', 'B',
                                       '"'};

    case_source_offset("source_offset/escape", so_escape, sizeof so_escape, 0, 7,
                       0, 1);
    case_source_offset("source_offset/after_escape", so_after, sizeof so_after,
                       0, 8, 1, 7);
    case_source_offset("source_offset/past_decoded", so_escape,
                       sizeof so_escape, 0, 7, 1, 1);

    /* validate_body inputs. */
    static const uint8_t v_valid[] = {'"', 'a', '\\', 'n', 'b', '"'};
    static const uint8_t v_bad[] = {'"', '\\', 'q', '"'};
    static const uint8_t v_unpaired[] = {'"', '\\', 'u', 'D', '8', '0', '0',
                                         '"'};
    static const uint8_t v_control[] = {'"', 0x01, '"'};
    static const uint8_t v_nonchar[] = {'"', '\\', 'u', 'F', 'F', 'F', 'E', '"'};
    static const uint8_t v_paired[] = {'"', '\\', 'u', 'D', '8', '3', 'D',
                                       '\\', 'u', 'D', 'E', '0', '0', '"'};
    static const uint32_t xp_1[] = {1};
    static const uint32_t xp_1_7[] = {1, 7};

    case_validate_body("validate_body/valid", v_valid, sizeof v_valid, 0, 5,
                       xp_2, 1, 0, 1, 0, 0, 1, 1);
    case_validate_body("validate_body/bad_escape", v_bad, sizeof v_bad, 0, 3,
                       xp_1, 1, 0, 0, 6, 1, 1, 0);
    case_validate_body("validate_body/unpaired", v_unpaired, sizeof v_unpaired,
                       0, 7, xp_1, 1, 0, 0, 8, 1, 1, 0);
    case_validate_body("validate_body/control", v_control, sizeof v_control, 0,
                       2, xp_1, 1, 0, 0, 9, 1, 1, 0);
    case_validate_body("validate_body/noncharacter", v_nonchar,
                       sizeof v_nonchar, 0, 7, xp_1, 1, 0, 0, 16, 1, 1, 0);
    case_validate_body("validate_body/paired", v_paired, sizeof v_paired, 0, 13,
                       xp_1_7, 2, 0, 1, 0, 0, 2, 1);

    if (failures) {
        printf("%d mismatched assertion(s)\n", failures);
        return 1;
    }
    return 0;
}
