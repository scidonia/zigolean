#!/usr/bin/env python3
"""Same-process paired benchmark for `zigolean_json.dumps` vs stdlib/orjson.

Every workload is encoded once by each candidate to check that the bytes parse
back to the same typed value, then timed in one process with alternating
repetitions.  Each cell is the median of ``--reps`` samples of ns per call;
throughput uses that candidate's own output length, because a legitimate
escaping choice changes the byte count.  ``zig/orjson`` is the median time
ratio (above 1 means the candidate is slower).  Allocation is the
``tracemalloc`` peak of one call with its result alive; RSS is the delta of
``VmHWM`` after ``clear_refs`` in a fresh child process, so allocator memory
that Python's tracemalloc cannot see is included and the measurement starts
before the first encode.

The harness runs before ``dumps`` exists: it prints a ``SKIP`` line and exits
zero when the package is not importable or has no public ``dumps``.

Run with the interpreter that installed the wheel:

    python checks/dumps_bench.py [--reps N] [--alloc-reps N] [--rss-reps N]
"""

from __future__ import annotations

import argparse
import gc
import json
import statistics
import subprocess
import sys
import time
import tracemalloc
from pathlib import Path

from dumps_corpus import (
    adapter_benchmark_workloads,
    benchmark_workloads,
    option_benchmark_workloads,
)

TARGET_NS = 50_000_000
MAX_ITERS = 100_000
SELF = Path(__file__).resolve()


def typed(value):
    """A JSON-shaped value with Python types kept explicit."""
    if isinstance(value, dict):
        return ("dict", [(key, typed(item)) for key, item in value.items()])
    if isinstance(value, list):
        return ("list", [typed(item) for item in value])
    if value is None:
        return ("none",)
    if value is True:
        return ("true",)
    if value is False:
        return ("false",)
    if isinstance(value, int):
        return ("int", int(value))
    if isinstance(value, float):
        return ("float", repr(value))
    if isinstance(value, str):
        return ("str", value)
    raise AssertionError(f"unexpected type {type(value)!r}")


def public_dumps():
    try:
        import zigolean_json
    except ImportError as exc:  # a wheel is not installed in this interpreter
        return None, f"zigolean_json is not importable: {exc}"
    dumps = getattr(zigolean_json, "dumps", None)
    if dumps is None:
        return None, "zigolean_json.dumps is not implemented yet"
    return dumps, None


def stdlib_dumps(value) -> bytes:
    return json.dumps(value).encode("utf-8")


OPTION_NAMES = (
    "OPT_INDENT_2",
    "OPT_NON_STR_KEYS",
    "OPT_SORT_KEYS",
    "OPT_STRICT_INTEGER",
    "OPT_APPEND_NEWLINE",
)

# Each row names an option combination and the workloads where it changes the
# output, so the run measures the flag's own cost on the shapes it acts on.
OPTION_BENCH = [
    ("indent", ("OPT_INDENT_2",), ("small", "nested", "wide", "records")),
    ("sort", ("OPT_SORT_KEYS",), ("small", "wide", "records")),
    ("newline", ("OPT_APPEND_NEWLINE",), ("small", "records")),
    ("nonstr", ("OPT_NON_STR_KEYS",), ("int-keys",)),
    ("strict", ("OPT_STRICT_INTEGER",), ("large-array", "records")),
    (
        "indent+sort",
        ("OPT_INDENT_2", "OPT_SORT_KEYS"),
        ("wide", "records"),
    ),
    (
        "indent+sort+newline",
        ("OPT_INDENT_2", "OPT_SORT_KEYS", "OPT_APPEND_NEWLINE"),
        ("records",),
    ),
    (
        "nonstr+sort+indent+newline",
        (
            "OPT_NON_STR_KEYS",
            "OPT_SORT_KEYS",
            "OPT_INDENT_2",
            "OPT_APPEND_NEWLINE",
        ),
        ("int-keys",),
    ),
]


def option_mask(module, names) -> int:
    mask = 0
    for name in names:
        mask |= getattr(module, name)
    return mask


def calibrate_option(fn, value, option: int) -> int:
    fn(value, option=option)
    start = time.perf_counter_ns()
    fn(value, option=option)
    one = max(1, time.perf_counter_ns() - start)
    iters = 1
    while iters * one < TARGET_NS and iters < MAX_ITERS:
        iters *= 2
    return iters


def sample_option(fn, value, option: int, iters: int) -> float:
    start = time.perf_counter_ns()
    for _ in range(iters):
        fn(value, option=option)
    return (time.perf_counter_ns() - start) / iters


def run_option_bench(dumps, orjson, reps: int) -> int:
    if orjson is None:
        print("\n# option benchmark skipped: orjson is unavailable")
        return 0
    import zigolean_json

    for name in OPTION_NAMES:
        if getattr(zigolean_json, name) != getattr(orjson, name):
            print(
                f"FAIL: {name} is {getattr(zigolean_json, name)}, "
                f"orjson's is {getattr(orjson, name)}"
            )
            return 1
    workloads = dict(option_benchmark_workloads())
    print("\n# option benchmark: same-process paired; zig/orjson above 1 is slower")
    print("workload\toption\tzig_out_B\tzig_ns\torjson_ns\tzig/orjson")
    for label, names, workload_names in OPTION_BENCH:
        ratios: list[float] = []
        for workload_name in workload_names:
            value = workloads[workload_name]
            zig_mask = option_mask(zigolean_json, names)
            orjson_mask = option_mask(orjson, names)
            try:
                zig_out = dumps(value, option=zig_mask)
                orjson_out = orjson.dumps(value, option=orjson_mask)
                if typed(json.loads(zig_out)) != typed(json.loads(orjson_out)):
                    print(f"FAIL: {workload_name}/{label}: option outputs differ")
                    return 1
            except Exception as exc:  # noqa: BLE001 - a refusal is the failure
                print(f"FAIL: {workload_name}/{label}: {type(exc).__name__}: {exc}")
                return 1
            zig_iters = calibrate_option(dumps, value, zig_mask)
            orjson_iters = calibrate_option(orjson.dumps, value, orjson_mask)
            zig_samples: list[float] = []
            orjson_samples: list[float] = []
            for repetition in range(reps):
                if repetition % 2 == 0:
                    zig_samples.append(
                        sample_option(dumps, value, zig_mask, zig_iters)
                    )
                    orjson_samples.append(
                        sample_option(orjson.dumps, value, orjson_mask, orjson_iters)
                    )
                else:
                    orjson_samples.append(
                        sample_option(orjson.dumps, value, orjson_mask, orjson_iters)
                    )
                    zig_samples.append(
                        sample_option(dumps, value, zig_mask, zig_iters)
                    )
            zig_ns = percentile_median(zig_samples)
            orjson_ns = percentile_median(orjson_samples)
            ratio = zig_ns / orjson_ns
            ratios.append(ratio)
            print(
                "\t".join(
                    [
                        workload_name,
                        label,
                        str(len(zig_out)),
                        fmt(zig_ns),
                        fmt(orjson_ns),
                        fmt(ratio),
                    ]
                )
            )
        print(
            f"# option summary {label}: median zig/orjson "
            f"{fmt(percentile_median(ratios))}"
        )
    return 0


def _adapter_call(fn, value, default):
    if default is None:
        return fn(value)
    return fn(value, default=default)


def calibrate_adapter(fn, value, default) -> int:
    _adapter_call(fn, value, default)
    start = time.perf_counter_ns()
    _adapter_call(fn, value, default)
    one = max(1, time.perf_counter_ns() - start)
    iters = 1
    while iters * one < TARGET_NS and iters < MAX_ITERS:
        iters *= 2
    return iters


def sample_adapter(fn, value, default, iters: int) -> float:
    start = time.perf_counter_ns()
    for _ in range(iters):
        _adapter_call(fn, value, default)
    return (time.perf_counter_ns() - start) / iters


def run_adapter_bench(dumps, orjson, reps: int) -> int:
    """Time the adapter types and the `default` callable on fixed values."""
    print("\n# adapter benchmark: same-process paired when orjson is available")
    print("workload\tzig_out_B\tzig_ns\torjson_ns\tzig/orjson")
    for name, value, default in adapter_benchmark_workloads():
        try:
            zig_out = _adapter_call(dumps, value, default)
            json.loads(zig_out)
        except Exception as exc:  # noqa: BLE001 - an unexpected refusal is the failure
            print(f"FAIL: {name}: {type(exc).__name__}: {exc}")
            return 1
        zig_iters = calibrate_adapter(dumps, value, default)
        if orjson is None:
            zig_samples = [
                sample_adapter(dumps, value, default, zig_iters) for _ in range(reps)
            ]
            print(
                "\t".join(
                    [
                        name,
                        str(len(zig_out)),
                        fmt(percentile_median(zig_samples)),
                        "-",
                        "-",
                    ]
                )
            )
            continue
        try:
            orjson_out = _adapter_call(orjson.dumps, value, default)
        except Exception as exc:  # noqa: BLE001
            print(f"FAIL: {name}/orjson: {type(exc).__name__}: {exc}")
            return 1
        if zig_out != orjson_out:
            print(f"FAIL: {name}: emitted {zig_out!r} != orjson {orjson_out!r}")
            return 1
        orjson_iters = calibrate_adapter(orjson.dumps, value, default)
        zig_samples: list[float] = []
        orjson_samples: list[float] = []
        for repetition in range(reps):
            if repetition % 2 == 0:
                zig_samples.append(sample_adapter(dumps, value, default, zig_iters))
                orjson_samples.append(
                    sample_adapter(orjson.dumps, value, default, orjson_iters)
                )
            else:
                orjson_samples.append(
                    sample_adapter(orjson.dumps, value, default, orjson_iters)
                )
                zig_samples.append(sample_adapter(dumps, value, default, zig_iters))
        zig_ns = percentile_median(zig_samples)
        orjson_ns = percentile_median(orjson_samples)
        print(
            "\t".join(
                [
                    name,
                    str(len(zig_out)),
                    fmt(zig_ns),
                    fmt(orjson_ns),
                    fmt(zig_ns / orjson_ns),
                ]
            )
        )
    return 0


def calibrate(fn, value) -> int:
    fn(value)
    start = time.perf_counter_ns()
    fn(value)
    one = max(1, time.perf_counter_ns() - start)
    iters = 1
    while iters * one < TARGET_NS and iters < MAX_ITERS:
        iters *= 2
    return iters


def sample(fn, value, iters: int) -> float:
    start = time.perf_counter_ns()
    for _ in range(iters):
        fn(value)
    return (time.perf_counter_ns() - start) / iters


def percentile_median(values):
    assert values
    return statistics.median(values)


def allocation_peak(fn, value) -> int:
    gc.collect()
    tracemalloc.start()
    try:
        result = fn(value)
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    del result
    return peak


def hwm_kib() -> int | None:
    try:
        with open("/proc/self/status", encoding="ascii") as status:
            for line in status:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1])
    except OSError:
        return None
    return None


def reset_hwm() -> bool:
    try:
        with open("/proc/self/clear_refs", "w", encoding="ascii") as clear:
            clear.write("5")
    except OSError:
        return False
    return True


def rss_worker(candidate: str, workload_name: str) -> int:
    """Encode one workload in this fresh process and print its peak RSS delta."""
    value = dict(benchmark_workloads())[workload_name]
    if candidate == "zig":
        fn, reason = public_dumps()
        if fn is None:
            raise SystemExit(reason)
    elif candidate == "stdlib":
        fn = stdlib_dumps
    else:
        import orjson

        fn = orjson.dumps

    gc.collect()
    if not reset_hwm():
        print(json.dumps({"delta_kib": None}))
        return 0
    baseline = hwm_kib()
    result = fn(value)
    peak = hwm_kib()
    assert result is not None
    delta = peak - baseline if baseline is not None and peak is not None else None
    print(json.dumps({"baseline_kib": baseline, "peak_kib": peak, "delta_kib": delta}))
    return 0


def rss_child(candidate: str, workload_name: str, repeats: int) -> int | None:
    values = []
    for _ in range(repeats):
        result = subprocess.run(
            [sys.executable, str(SELF), "--rss-worker", candidate, workload_name],
            capture_output=True,
            text=True,
        )
        if result.returncode != 0:
            return None
        row = json.loads(result.stdout)
        if row.get("delta_kib") is None:
            return None
        values.append(row["delta_kib"])
    assert values
    return int(statistics.median(values))


def probe_median(probe, fn, value, repeats: int):
    values = []
    for _ in range(repeats):
        got = probe(fn, value)
        if got is None:
            return None
        values.append(got)
    return int(percentile_median(values))


def fmt(value) -> str:
    if value is None:
        return "-"
    if isinstance(value, float):
        return f"{value:.1f}"
    return str(value)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--reps", type=int, default=7)
    parser.add_argument("--alloc-reps", type=int, default=3)
    parser.add_argument("--rss-reps", type=int, default=3)
    parser.add_argument("--option-reps", type=int, default=5)
    parser.add_argument("--rss-worker", nargs=2, metavar=("CANDIDATE", "WORKLOAD"), help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.rss_worker:
        return rss_worker(*args.rss_worker)
    if args.reps < 1 or args.alloc_reps < 1 or args.rss_reps < 1 or args.option_reps < 1:
        parser.error("repetition counts must be positive")

    dumps, reason = public_dumps()
    if dumps is None:
        print(f"SKIP: {reason}")
        return 0

    try:
        import orjson
    except ImportError:
        orjson = None

    candidates = [("zig", dumps)]
    if orjson is not None:
        candidates.append(("orjson", orjson.dumps))
    candidates.append(("stdlib", stdlib_dumps))

    print(
        f"python={sys.version.split()[0]} orjson="
        f"{orjson.__version__ if orjson is not None else 'unavailable'}"
    )
    header = (
        "workload\tzig_out_B\tzig_ns\tzig_MBps\tstdlib_ns\tstdlib_MBps\t"
        "orjson_out_B\torjson_ns\torjson_MBps\tzig/orjson\t"
        "zig_alloc_B\tzig_rss_KiB\torjson_alloc_B\torjson_rss_KiB"
    )
    print(header)

    gc.disable()
    try:
        for name, value in benchmark_workloads():
            expected = typed(json.loads(json.dumps(value)))
            outputs: dict[str, bytes] = {}
            for candidate, fn in candidates:
                try:
                    encoded = fn(value)
                except Exception as exc:  # noqa: BLE001 - a candidate refusal is the failure
                    print(f"FAIL: {name}/{candidate}: {type(exc).__name__}: {exc}")
                    return 1
                if not isinstance(encoded, bytes):
                    print(f"FAIL: {name}/{candidate}: returned {type(encoded).__name__}, expected bytes")
                    return 1
                try:
                    got = typed(json.loads(encoded))
                except Exception as exc:  # noqa: BLE001
                    print(f"FAIL: {name}/{candidate}: output is not JSON: {exc}")
                    return 1
                if got != expected:
                    print(f"FAIL: {name}/{candidate}: output value differs from stdlib")
                    return 1
                outputs[candidate] = encoded

            iters = {candidate: calibrate(fn, value) for candidate, fn in candidates}
            samples: dict[str, list[float]] = {candidate: [] for candidate, _ in candidates}
            for repetition in range(args.reps):
                order = candidates if repetition % 2 == 0 else list(reversed(candidates))
                for candidate, fn in order:
                    samples[candidate].append(sample(fn, value, iters[candidate]))

            zig_ns = percentile_median(samples["zig"])
            stdlib_ns = percentile_median(samples["stdlib"])
            orjson_ns = (
                percentile_median(samples["orjson"]) if "orjson" in samples else None
            )
            zig_out = len(outputs["zig"])
            stdlib_out = len(outputs["stdlib"])
            orjson_out = len(outputs["orjson"]) if "orjson" in outputs else None
            ratio = (zig_ns / orjson_ns) if orjson_ns is not None else None
            zig_alloc = probe_median(allocation_peak, dumps, value, args.alloc_reps)
            zig_rss = rss_child("zig", name, args.rss_reps)
            orjson_alloc = (
                probe_median(allocation_peak, orjson.dumps, value, args.alloc_reps)
                if orjson is not None
                else None
            )
            orjson_rss = (
                rss_child("orjson", name, args.rss_reps) if orjson is not None else None
            )
            print(
                "\t".join(
                    [
                        name,
                        str(zig_out),
                        fmt(zig_ns),
                        fmt(zig_out / zig_ns * 1e3),
                        fmt(stdlib_ns),
                        fmt(stdlib_out / stdlib_ns * 1e3),
                        fmt(orjson_out),
                        fmt(orjson_ns),
                        fmt(orjson_out / orjson_ns * 1e3)
                        if orjson_out is not None and orjson_ns is not None
                        else "-",
                        fmt(ratio),
                        fmt(zig_alloc),
                        fmt(zig_rss),
                        fmt(orjson_alloc),
                        fmt(orjson_rss),
                    ]
                )
            )
            print(
                f"# iters {name}: "
                + " ".join(f"{candidate}={iters[candidate]}" for candidate, _ in candidates)
            )
        status = run_adapter_bench(dumps, orjson, args.reps)
        if status != 0:
            return status
        status = run_option_bench(dumps, orjson, args.option_reps)
        if status != 0:
            return status
    finally:
        gc.enable()
    return 0


if __name__ == "__main__":
    sys.exit(main())
