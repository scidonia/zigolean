import gc, statistics, sys, time
sys.path.insert(0, "/tmp/fastr/python-fast")
import _zigolean_fast as fast
import orjson

def arr(items): return b"[" + b",".join(items) + b"]"

def corpus():
    n = 20000
    return [
        ("bools", arr([b"true", b"false"] * (n // 2))),
        ("nulls", arr([b"null"] * n)),
        ("small-ints", arr([str(i).encode() for i in range(n)])),
        ("large-ints", arr([str(10**15 + i).encode() for i in range(n)])),
        ("floats", arr([f"{i}.5".encode() for i in range(n)])),
        ("plain-strings", arr([b'"s"'] * n)),
        ("escaped-strings", arr([b'"s\\u00e9"'] * n)),
        ("empty-arrays", arr([b"[]"] * n)),
        ("empty-objects", arr([b"{}"] * n)),
        ("wide-object", b"{" + b",".join(b'"k%d":%d' % (i, i) for i in range(n)) + b"}"),
    ]

def measure(fn, iters):
    t = time.perf_counter()
    for _ in range(iters): fn()
    return len(fn.__closure__) if False else time.perf_counter() - t

def iters_for(fn):
    t = time.perf_counter(); fn(); one = time.perf_counter() - t
    return max(10, min(200, int(0.06 / max(one, 1e-9))))

def main():
    print("doc\tfast_MBps\torjson_MBps\tratio_fast_over_orjson")
    for name, doc in corpus():
        iters = iters_for(lambda: fast.loads(doc))
        # Warm both paths without counting.
        for _ in range(3):
            fast.loads(doc); orjson.loads(doc)
        fast_s, orj_s = [], []
        for round_no in range(5):
            if round_no % 2 == 0:
                fast_s.append(measure(lambda: fast.loads(doc), iters))
                orj_s.append(measure(lambda: orjson.loads(doc), iters))
            else:
                orj_s.append(measure(lambda: orjson.loads(doc), iters))
                fast_s.append(measure(lambda: fast.loads(doc), iters))
        f = statistics.median(len(doc) * iters / t / 1e6 for t in fast_s)
        o = statistics.median(len(doc) * iters / t / 1e6 for t in orj_s)
        print(f"{name}\t{f:.1f}\t{o:.1f}\t{f/o:.3f}")

if __name__ == "__main__":
    gc.disable(); main()
