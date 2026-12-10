import json, random, sys
sys.path.insert(0, "/tmp/fastr/python-fast")
import _zigolean_fast as fast

def typed(v):
    if isinstance(v, dict): return ("dict", [(k, typed(x)) for k, x in v.items()])
    if isinstance(v, list): return ("list", [typed(x) for x in v])
    if v is None: return ("none",)
    if v is True: return ("true",)
    if v is False: return ("false",)
    if isinstance(v, int): return ("int", int(v))
    if isinstance(v, float): return ("float", repr(v))
    if isinstance(v, str): return ("str", v)
    raise AssertionError((type(v), v))

def build(rng, depth):
    if depth <= 0:
        return rng.choice([None, True, False, rng.randint(-10**12, 10**12),
                           rng.choice([0.5, -0.0, 1e300, 1e-300, 3.25]),
                           rng.choice(["", "a", "café", "☃", "😀", "\u0000", 'q"q', "b\\b"])])
    if rng.randrange(3) == 0:
        return [build(rng, depth-1) for _ in range(rng.randrange(4))]
    return {f"k{rng.randrange(5)}": build(rng, depth-1) for _ in range(rng.randrange(4))}

def main():
    rng = random.Random(20261208)
    checked = 0
    for i in range(400):
        value = build(rng, rng.randrange(4))
        doc = json.dumps(value, ensure_ascii=i % 2 == 0).encode()
        got = fast.loads(doc); want = json.loads(doc)
        assert typed(got) == typed(want), (doc, typed(got), typed(want))
        checked += 1
    cases = [b"0", b"-0", b"9223372036854775807", b"9223372036854775808",
             b"-9223372036854775808", b"-9223372036854775809",
             b"18446744073709551615", b"18446744073709551616",
             b"123456789012345678901234567890",
             b"-123456789012345678901234567890",
             b"1.5", b"-2.25e3", b'"\\u00e9"', b'"\\ud83d\\ude00"']
    for doc in cases:
        got = fast.loads(doc); want = json.loads(doc)
        assert typed(got) == typed(want), (doc, typed(got), typed(want))
        checked += 1
    print("fast differential:", checked, "documents agree")

if __name__ == "__main__":
    main()
