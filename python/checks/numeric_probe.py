import json
import zigolean_json

cases = [
    b"0", b"-0", b"1", b"-1",
    b"9223372036854775807", b"9223372036854775808",
    b"-9223372036854775808", b"-9223372036854775809",
    b"18446744073709551615", b"18446744073709551616",
    b"123456789012345678901234567890",
    b"-123456789012345678901234567890",
    b"1.5", b"-2.25e3",
]
for c in cases:
    a = zigolean_json.loads(c)
    b = json.loads(c)
    assert a == b and type(a) is type(b), (c, a, b, type(a), type(b))
print("numeric-boundaries: PASS", len(cases))
