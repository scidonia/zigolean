import gc, json, sys, time
sys.path.insert(0, "/tmp/fastr/python-fast")
import _zigolean_fast as fast
import orjson

def arr(items):
    return b"[" + b",".join(items) + b"]"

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
    for _ in range(iters):
        fn()
    return time.perf_counter() - t

def iters_for(fn):
    t = time.perf_counter(); fn(); one = time.perf_counter() - t
    return max(10, min(200, int(0.08 / max(one, 1e-9))))

def main():
    print("doc\tbytes\tns_tok\tMBps\torjson_ns_tok\torjson_MBps\tratio")
    for name, doc in corpus():
        iters = iters_for(lambda: fast.loads(doc))
        t = measure(lambda: fast.loads(doc), iters)
        o = measure(lambda: orjson.loads(doc), iters)
        tokens = max(1, len(doc) // 3)
        print(f"{name}\t{len(doc)}\t{t/iters*1e9:.2f}\t{len(doc)*iters/t/1e6:.1f}\t{o/iters*1e9:.2f}\t{len(doc)*iters/o/1e6:.1f}\t{(t/o):.2f}")

if __name__ == "__main__":
    gc.disable(); main()
