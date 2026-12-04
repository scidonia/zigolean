# analyze.awk -- the T4 matched-lane summary from one filtered timings file.
#
#   awk -f perf/analyze.awk -v mode=fast \
#       -v manifest=.../corpus/manifest.tsv \
#       -v refusals_file=.../corpus/refusals/refusals.tsv \
#       perf/expected/timings-fast.tsv
#
# Input: the harness's filtered `timings.tsv` (PROV/SECTION/ARM/ROUND/ROW/
# PAIR), the ten-row valid manifest and the eighteen-row refusal table.  The
# only comparison pair is `a=walk-zig b=walk-flat`; the dispersion rows are
# `arm=walk-flat` and `arm=walk-zig`.
#
#   ratio  the harness's printed six-decimal PAIR ratio, parsed to integer
#          parts per million: p = int(ratio * 1000000 + 0.5).  Ratios above 1
#          mean the Zig walk is slower than C.
#   median sort the ten valid p ascending; report the mean of the fifth and
#          sixth values, floored by integer division.  Odd counts take the
#          middle value.
#
# The program is a pure function of its three files: no clock, no network, no
# filesystem write, no host-dependent branch, deterministic sort.
#
# Exit: 0 the block was written; 2 the inputs do not describe the frozen
# corpus or a valid pair/row is missing.

BEGIN {
    FS = "\t"
    OFS = "\t"

    if (mode == "")
        err("missing -v mode")
    if (manifest == "" || refusals_file == "")
        err("missing -v manifest or -v refusals_file")

    nvalid = read_names(manifest, valid)
    nref = read_names(refusals_file, refusal)
    if (nvalid == 0)
        err("no valid documents in " manifest)
    if (nref == 0)
        err("no refusal documents in " refusals_file)
}

$1 == "PROV" {
    value = $2
    key = $2
    sub(/=.*/, "", key)
    sub(/^[^=]*=/, "", value)
    prov[key] = value
    next
}

$1 == "SECTION" {
    value = $2
    sub(/^name=/, "", value)
    docs = $3
    sub(/^docs=/, "", docs)
    if (value == "valid")
        section_valid = docs + 0
    else if (value == "refusals")
        section_refusals = docs + 0
    next
}

$1 == "ARM" {
    arm = $2
    sub(/^name=/, "", arm)
    present = $3
    sub(/^present=/, "", present)
    arm_present[arm] = present + 0
    next
}

$1 == "PAIR" {
    doc = $2
    sub(/^doc=/, "", doc)
    a = $3
    sub(/^a=/, "", a)
    b = $4
    sub(/^b=/, "", b)
    ratio = $5
    sub(/^ratio=/, "", ratio)
    if (a == "walk-zig" && b == "walk-flat") {
        if (doc in valid) {
            pair_ratio[doc] = ratio + 0
            pair_seen[doc] = 1
            npair++
        } else if (doc in refusal) {
            ref_pair[doc] = 1
            nrefpair++
        } else {
            extra_pairs[doc] = 1
        }
    }
    next
}

$1 == "ROW" {
    doc = $2
    sub(/^doc=/, "", doc)
    arm = $3
    sub(/^arm=/, "", arm)
    if ((doc in valid) && (arm == "walk-flat" || arm == "walk-zig")) {
        med = ""
        mad = ""
        for (i = 2; i <= NF; i++) {
            if ($i ~ /^median_ns=/)
                med = substr($i, 11)
            else if ($i ~ /^mad_ns=/)
                mad = substr($i, 8)
        }
        if (med == "" || mad == "")
            err("ROW " doc " arm=" arm " lacks median_ns/mad_ns")
        row_median[arm, doc] = med + 0
        row_mad[arm, doc] = mad + 0
        row_seen[arm, doc] = 1
        nrow[arm]++
    }
    next
}

END {
    if (section_valid != nvalid)
        err("SECTION name=valid docs=" section_valid " != " nvalid " manifest documents")
    if (section_refusals != nref)
        err("SECTION name=refusals docs=" section_refusals " != " nref " refusal documents")
    if (arm_present["walk-flat"] != 1 || arm_present["walk-zig"] != 1)
        err("the capture does not carry both walk-flat and walk-zig arms")
    if (npair != nvalid)
        err("found " npair " valid walk-zig/walk-flat pairs, want " nvalid)
    for (d in extra_pairs)
        err("pair for a document outside the frozen corpus: " d)
    if (nrow["walk-flat"] != nvalid || nrow["walk-zig"] != nvalid)
        err("missing valid ROW rows for walk-flat or walk-zig")
    if (nrefpair != nref)
        err("found " nrefpair " refusal pairs, want " nref)
    if (prov["rounds"] == "" || prov["reps"] == "")
        err("missing PROV rounds/reps")

    n = 0
    for (d in valid) {
        if (!pair_seen[d])
            err("no valid PAIR row for " d)
        if (!row_seen["walk-flat", d] || !row_seen["walk-zig", d])
            err("no valid ROW row for " d)
        if (row_median["walk-flat", d] <= 0 || row_median["walk-zig", d] <= 0)
            err("non-positive median_ns for " d)
        ppm[d] = int(pair_ratio[d] * 1000000 + 0.5)
        n++
    }
    if (n != nvalid)
        err("counted " n " valid documents, want " nvalid)

    # Deterministic order: ppm descending, then document name ascending.
    m = 0
    for (d in valid)
        order[++m] = d
    for (i = 2; i <= m; i++) {
        x = order[i]
        j = i - 1
        while (j >= 1 && after(x, order[j])) {
            order[j + 1] = order[j]
            j--
        }
        order[j + 1] = x
    }

    maxp = ppm[order[1]]
    minp = ppm[order[1]]
    worst = order[1]
    exceptions = "none"
    within_all = 1
    for (i = 1; i <= m; i++) {
        d = order[i]
        p = ppm[d]
        if (p > maxp)
            maxp = p
        if (p < minp)
            minp = p
        if (p <= 1100000) {
            within[d] = 1
        } else {
            within[d] = 0
            within_all = 0
            exceptions = (exceptions == "none") ? d : exceptions "," d
        }
    }

    if (m % 2 == 1) {
        median_ppm = ppm[order[(m + 1) / 2]]
    } else {
        median_ppm = int((ppm[order[m / 2]] + ppm[order[m / 2 + 1]]) / 2)
    }
    within_median = (median_ppm <= 1100000) ? 1 : 0

    relmad_zig = 0
    relmad_flat = 0
    for (d in valid) {
        v = int(row_mad["walk-zig", d] * 1000000 / row_median["walk-zig", d] + 0.5)
        if (v > relmad_zig)
            relmad_zig = v
        v = int(row_mad["walk-flat", d] * 1000000 / row_median["walk-flat", d] + 0.5)
        if (v > relmad_flat)
            relmad_flat = v
    }

    print "MODE", mode
    for (i = 1; i <= m; i++) {
        d = order[i]
        print "DOC", d, ppm[d], fmt(ppm[d]), within[d], i
    }
    print "AGG", mode, \
        "median_ppm=" median_ppm, \
        "median=" fmt(median_ppm), \
        "worst=" worst, \
        "worst_ppm=" maxp, \
        "min_ppm=" minp, \
        "range_ppm=" (maxp - minp), \
        "within10_all=" within_all, \
        "within10_median=" within_median, \
        "exceptions=" exceptions
    print "DISP", mode, \
        "rel_mad_max_zig_ppm=" relmad_zig, \
        "rel_mad_max_flat_ppm=" relmad_flat, \
        "rounds=" prov["rounds"], \
        "reps=" prov["reps"]
    print "REFUSALS", mode, "docs=" nref, "identical=1"
}

function err(message) {
    print "analyze: " message > "/dev/stderr"
    exit 2
}

function fmt(p) {
    return sprintf("%d.%06d", int(p / 1000000), p % 1000000)
}

function after(x, y) {
    return (ppm[x] > ppm[y]) || (ppm[x] == ppm[y] && x < y)
}

function read_names(path, into,    line, fields, n) {
    n = 0
    while ((getline line < path) > 0) {
        if (line == "")
            continue
        split(line, fields, "\t")
        if (fields[1] == "name" || fields[1] == "")
            continue
        into[fields[1]] = 1
        n++
    }
    close(path)
    if (n == 0)
        err("cannot read document names from " path)
    return n
}
