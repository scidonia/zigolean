/* The C side of the argument-value differential: evaluate the pinned parameter
   expressions of the nine recorded calls against the same golden state as
   `Witness.lean`, and print the same `site.field value` rows as
   `args_golden.tsv`.  This is a sample differential, not a proof. */
#include <stdint.h>
#include <stdio.h>

static const uint64_t win = 100, xp_addr = 400, scratch = 500, ep_addr = 700,
                      doc_addr = 900;
static const uint64_t xj_cell = 200, reason_cell = 208, off_cell = 216,
                      at319 = 224, sur319 = 232, outn_cell = 240,
                      err_off_cell = 248, nc366 = 256, sur366 = 264,
                      at391 = 272, sur391 = 280, has_err707 = 288,
                      gap_off707 = 296, has_err735 = 304, gap_off735 = 312,
                      has_err744 = 320, gap_off744 = 328;
static const uint64_t b_var = 900, n = 6, nxp = 2, k = 0, quote = 0,
                      close = 4, ix_len = 14, outn = 2, nonchar_at = 1,
                      form = 2, p = 0, xj = 0;

static void row(const char *site, const char *field, uint64_t v) {
    printf("%s.%s %llu\n", site, field, (unsigned long long)v);
}

static uint64_t source_of(uint64_t i) { return i == 1 ? 2 : 1; }

int main(void) {
    const uint64_t bodyp = win + quote + 1;
    const uint64_t len = close - quote - 1;
    const uint64_t nix = ~(uint64_t)0;
    const uint64_t pu = p;

    /* 308 llzig_validate_body */
    row("308", "win", win);
    row("308", "quote", quote);
    row("308", "close", close);
    row("308", "xp", xp_addr);
    row("308", "xj", xj_cell);
    row("308", "nxp", nxp);
    row("308", "reason", reason_cell);
    row("308", "off", off_cell);

    /* 319 llzig_body_scan(bodyp, len, &at, &sur) */
    row("319", "p", bodyp);
    row("319", "n", len);
    row("319", "nc", at319);
    row("319", "sur", sur319);

    /* 347 llzig_string_body */
    row("347", "base", win);
    row("347", "n", n);
    row("347", "p", bodyp);
    row("347", "len", len);
    row("347", "dst", scratch);
    row("347", "outn", outn_cell);
    row("347", "xp", xp_addr);
    row("347", "xj", xj_cell);
    row("347", "nxp", nxp);
    row("347", "errOff", err_off_cell);

    /* 366 llzig_body_scan(c.scratch, outn, &nc, &sur) */
    row("366", "p", scratch);
    row("366", "n", outn);
    row("366", "nc", nc366);
    row("366", "sur", sur366);

    /* 373 llzig_source_offset(c.win, quote, close, nonchar_at) plus the
       SourceOffsetArgs caller facts */
    row("373", "b", win);
    row("373", "quote", quote);
    row("373", "close", close);
    row("373", "d", nonchar_at);
    row("373", "n", n);
    row("373", "decodedLen", outn);
    row("373", "sourceOf0", source_of(0));
    row("373", "sourceOf1", source_of(1));

    /* 391 llzig_body_scan, form == 1 branch */
    row("391form1", "p", bodyp);
    row("391form1", "n", len);
    row("391form1", "nc", at391);
    row("391form1", "sur", sur391);

    /* 391 llzig_body_scan, else branch */
    row("391form2", "p", scratch);
    row("391form2", "n", outn);
    row("391form2", "nc", at391);
    row("391form2", "sur", sur391);

    /* 707 llzig_gap_recover(b, n, ep, ~0, k, pu, &has_err, &gap_off) */
    row("707", "b", b_var);
    row("707", "n", n);
    row("707", "ix", ep_addr);
    row("707", "nix", nix);
    row("707", "k", k);
    row("707", "pos", pu);
    row("707", "hasErr", has_err707);
    row("707", "errOff", gap_off707);
    row("707", "ixLen", ix_len);

    /* 735, same expression, distinct output cells */
    row("735", "b", b_var);
    row("735", "n", n);
    row("735", "ix", ep_addr);
    row("735", "nix", nix);
    row("735", "k", k);
    row("735", "pos", pu);
    row("735", "hasErr", has_err735);
    row("735", "errOff", gap_off735);
    row("735", "ixLen", ix_len);

    /* 744, same expression, distinct output cells */
    row("744", "b", b_var);
    row("744", "n", n);
    row("744", "ix", ep_addr);
    row("744", "nix", nix);
    row("744", "k", k);
    row("744", "pos", pu);
    row("744", "hasErr", has_err744);
    row("744", "errOff", gap_off744);
    row("744", "ixLen", ix_len);

    return 0;
}
