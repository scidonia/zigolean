import gc, statistics, sys, time
sys.path.insert(0, "/tmp/fastr/python-fast")
import _zigolean_fast as fast
import orjson

def arr(items): return b"[" + b",".join(items) + b"]"

def corpus():
    n = 15000
    return [
        ("repeated-keys", arr([b'{"key":1,"value":2}'] * n)),
        ("small-objects", arr([b'{"a":1}'] * n)),
        ("empty-object-array", arr([b'{}'] * n)),
        ("empty-array-array", arr([b'[]'] * n)),
        ("wide-object", b"{" + b",".join(b'"k%d":%d' % (i, i) for i in range(n)) + b"}"),
    ]

def measure(fn, iters):
    t = time.perf_counter()
    for _ in range(iters): fn()
    return time.perf_counter() - t

def iters_for(fn):
    t = time.perf_counter(); fn(); one = time.perf_counter() - t
    return max(10, min(200, int(0.06 / max(one, 1e-9))))

def main():
    print("doc\tfast_MBps\torjson_MBps\tratio")
    for name, doc in corpus():
        iters = iters_for(lambda: fast.loads(doc))
        for _ in range(3): fast.loads(doc); orjson.loads(doc)
        fs, os = [], []
        for r in range(5):
            if r % 2 == 0:
                fs.append(measure(lambda: fast.loads(doc), iters)); os.append(measure(lambda: orjson.loads(doc), iters))
            else:
                os.append(measure(lambda: orjson.loads(doc), iters)); fs.append(measure(lambda: fast.loads(doc), iters))
        f = statistics.median(len(doc) * iters / t / 1e6 for t in fs)
        o = statistics.median(len(doc) * iters / t / 1e6 for t in os)
        print(f"{name}\t{f:.1f}\t{o:.1f}\t{f/o:.3f}")
    # Tiny docs: ns/op, not MB/s.
    print("tiny\tfast_ns\torjson_ns\tratio_time")
    for name, doc in [("[]", b"[]"), ("{}", b"{}"), ('""', b'""')]:
        iters = 200000
        for _ in range(100): fast.loads(doc); orjson.loads(doc)
        fs, os = [], []
        for r in range(5):
            if r % 2 == 0:
                fs.append(measure(lambda: fast.loads(doc), iters) / iters * 1e9)
                os.append(measure(lambda: orjson.loads(doc), iters) / iters * 1e9)
            else:
                os.append(measure(lambda: orjson.loads(doc), iters) / iters * 1e9)
                fs.append(measure(lambda: fast.loads(doc), iters) / iters * 1e9)
        f = statistics.median(fs); o = statistics.median(os)
        print(f"{name}\t{f:.1f}\t{o:.1f}\t{f/o:.3f}")

if __name__ == "__main__":
    gc.disable(); main()
