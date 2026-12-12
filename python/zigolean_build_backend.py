"""PEP 517 backend for the `zigolean-json` wheel.

The extension is a Zig shared library built by the pinned Zig toolchain in
``nix develop``.  It is compiled for the generic x86-64 baseline against Zig's
bundled glibc 2.17 stubs, so the wheel is a declared ``manylinux_2_17_x86_64``
artifact and does not link libpython, Lean, or any legacy C parser.

Environment overrides:

``ZIGOLEAN_ZIG``
    The Zig executable (default ``zig`` on ``PATH``).
``ZIGOLEAN_MANYLINUX_GLIBC``
    The glibc version in the target triple and the wheel tag (default ``2.17``).
"""

from __future__ import annotations

import base64
import hashlib
import os
import platform
import subprocess
import sys
import sysconfig
import tempfile
import zipfile
from pathlib import Path

NAME = "zigolean-json"
DIST = "zigolean_json"
VERSION = "0.1.0"

HERE = Path(__file__).resolve().parent
REPO = HERE.parent

SOURCES = [
    "python/src/zigolean_json_ext.zig",
    "Zigolean/ReleaseFast/Export/tape_flat.zig",
    "Zigolean/ReleaseFast/Export/tape_fallback.zig",
    "Zigolean/ReleaseFast/Export/tape_s1.zig",
    "Zigolean/ReleaseFast/Export/tape_entry.zig",
    "Zigolean/ReleaseFast/Export/tape_escape.zig",
    "Zigolean/ReleaseFast/Export/tape_utf8.zig",
    "Zigolean/ReleaseFast/Export/tape_helpers.zig",
    "python/src/zigolean_walk_matched.zig",
    # Last: the fused parser's own object must not shift the retained objects.
    "python/src/zigolean_fused_ext.zig",
    # The bounded short-document builder, after the fused parser.
    "python/src/zigolean_tiny_ext.zig",
]

SUMMARY = "JSON decoder with a Zig parser and direct CPython object construction"
REQUIRES_PYTHON = ">=3.12,<3.13"

_ARCH = {
    "x86_64": "x86_64",
    "amd64": "x86_64",
}.get(platform.machine(), platform.machine())


def _glibc_target() -> str:
    return os.environ.get("ZIGOLEAN_MANYLINUX_GLIBC", "2.17")


def _python_tag() -> str:
    return f"cp{sys.version_info.major}{sys.version_info.minor}"


def _platform_tag() -> str:
    return f"manylinux_{_glibc_target().replace('.', '_')}_{_ARCH}"


def _wheel_name() -> str:
    tag = _python_tag()
    return f"{DIST}-{VERSION}-{tag}-{tag}-{_platform_tag()}.whl"


def _metadata() -> str:
    return (
        "Metadata-Version: 2.1\n"
        f"Name: {NAME}\n"
        f"Version: {VERSION}\n"
        f"Summary: {SUMMARY}\n"
        f"Requires-Python: {REQUIRES_PYTHON}\n"
    )


def _wheel_metadata() -> str:
    tag = _python_tag()
    return (
        "Wheel-Version: 1.0\n"
        "Generator: zigolean-build-backend\n"
        "Root-Is-Purelib: false\n"
        f"Tag: {tag}-{tag}-{_platform_tag()}\n"
    )


def _init_source() -> str:
    return (
        '"""A JSON decoder whose parser and materializer are written in Zig.\n'
        "\n"
        "``loads(data, /)`` accepts one complete UTF-8 JSON document as a\n"
        "``bytes``, ``bytearray``, ``memoryview`` or ``str`` object and returns\n"
        "exact ``dict``, ``list``, ``None``, ``True``, ``False``, ``int`` and\n"
        "``float`` values.  The whole document is decoded in one call; there is no\n"
        "incremental API.\n"
        "\n"
        "Policy:\n"
        "\n"
        "* ``bytes``, ``bytearray`` and ``str`` subclasses are accepted; a\n"
        "  ``memoryview`` must be C-contiguous.  ``str`` is encoded to UTF-8 with\n"
        "  the interpreter's strict codec, so a lone surrogate raises\n"
        "  ``UnicodeEncodeError``.  A non-contiguous view raises ``TypeError``\n"
        "  with CPython's own ``memoryview: underlying buffer is not\n"
        "  C-contiguous`` sentence.  Any other object raises ``TypeError`` with\n"
        "  ``Input must be bytes, bytearray, memoryview, or str``.  An empty input\n"
        "  of any accepted type is the ordinary ``unexpected_byte at byte 0``\n"
        "  refusal.\n"
        "* The input is borrowed for the call and the extension makes no\n"
        "  separate copy: ``str`` is encoded to UTF-8 by the interpreter, which\n"
        "  caches that representation on the object.  A buffer-protocol reference\n"
        "  is released before return on every path, including a refusal.  The GIL\n"
        "  is held for the whole decode, so a mutable ``bytearray`` or writable\n"
        "  view cannot change underneath the parser.\n"
        "* ``loads`` takes exactly one positional argument and no keyword\n"
        "  arguments; both violations raise ``TypeError``.\n"
        "* Object keys use CPython ``dict`` semantics: a duplicate key keeps its\n"
        "  first insertion position and takes the last decoded value.  Literal and\n"
        "  escaped spellings of one key are one key.\n"
        "* String escapes are decoded once, including surrogate pairs.  A\n"
        "  noncharacter is refused whether it is written raw or as a ``\\\\u``\n"
        "  escape.\n"
        "* Integer syntax returns ``int``; fraction or exponent syntax returns\n"
        "  ``float``.  Float conversion matches CPython's own conversion, so a\n"
        "  finite decimal that overflows becomes ``inf`` and ``-0`` is the integer\n"
        "  zero.  An integer longer than the interpreter's ``int`` string-digit\n"
        "  limit raises ``ValueError`` from that conversion.\n"
        "* Refusals raise ``DecodeError``, a ``ValueError`` subclass whose message\n"
        "  is ``<reason> at byte <offset>``.  The reason and offset are the Zig\n"
        "  producer's own outcome; the Lean adapter's refusal replay is not used\n"
        "  and exact Lean diagnostic parity is not claimed.  A native allocation\n"
        "  failure raises ``MemoryError``.\n"
        "* ``_parse_tape``, ``_loads_tape``, ``_loads_dom``, ``_loads_dom_tape``,\n"
        "  ``_loads_dom_direct``, ``_loads_fused`` and ``_time_parse`` are measurement\n"
        "  hooks.  ``_loads_dom`` and ``_loads_dom_direct`` use the typed DOM and\n"
        "  direct builder.  ``_loads_fused`` is the same fused entry point as\n"
        "  ``loads``, retained for measurement.  The tape and DOM hooks are not the\n"
        "  package's decode path.  ``_loads_dom_direct`` reads\n"
        "  the parser sink and materialises no token tape.  ``_loads_tape`` checks\n"
        "  the tape's structure and span shape and decodes escapes, but trusts the\n"
        "  producer for document policy such as noncharacter refusal.\n"
        "* ``loads`` has no representational document-length bound: memory is\n"
        "  the only limit.  It decodes every document with the fused single-pass\n"
        "  parser, whose offsets are 64-bit.  A short document (at most 64 bytes)\n"
        "  is built by a bounded direct builder that falls back to that parser.\n"
        "  The tape producer remains 30-bit: ``_parse_tape``, ``_loads_dom`` and\n"
        "  ``_time_parse`` refuse a larger document with reason\n"
        "  ``input_too_long``.  One token consumes at least one byte, so the\n"
        "  token count is bounded only by the document's own size; memory, not a\n"
        "  token counter, is the limit.  Nesting is limited to 1024 containers;\n"
        "  a 1025th open container is ``depth_exceeded``.\n"
        "* ``dumps(obj, /, default=None, option=None)`` encodes one object as\n"
        "  strict JSON ``bytes``.  ``option`` is ``None`` or a non-negative\n"
        "  ``int`` formed by bitwise-or of the ``OPT_*`` constants; a bit this\n"
        "  build does not implement is ignored, exactly as orjson ignores such a\n"
        "  bit, and any other value raises ``TypeError('Invalid opts')``.  The\n"
        "  five constants below carry orjson's integer values, so one integer\n"
        "  can be passed to either library.  ``default`` is covered below.\n"
        "* ``OPT_INDENT_2`` (1) starts every object member and array item on a\n"
        "  new line, indented two spaces per open container, and writes ``\": \"``\n"
        "  between a key and its value.  An empty container stays ``[]`` or\n"
        "  ``{}``.\n"
        "* ``OPT_SORT_KEYS`` (32) writes each object's members in the byte\n"
        "  order of their serialized key, recursively; two keys that serialize\n"
        "  alike keep insertion order.\n"
        "* ``OPT_APPEND_NEWLINE`` (1024) appends one ``\\n`` after the document.\n"
        "* ``OPT_NON_STR_KEYS`` (4) admits object keys of type ``str``, ``int``,\n"
        "  ``float``, ``bool``, ``None`` and the adapter types below: an exact\n"
        "  ``datetime.datetime``, ``datetime.date`` or ``datetime.time``, an\n"
        "  exact ``uuid.UUID``, or an ``enum.Enum`` member encoded as its value.\n"
        "  An integer key must lie in ``-2**63 .. 2**64 - 1``; a float key uses\n"
        "  the shortest round-trip spelling that orjson uses, with a non-finite\n"
        "  value written as the key ``null``; a tz-aware ``time`` key raises\n"
        "  ``TypeError('datetime.time must not have tzinfo set')``; any other\n"
        "  key type raises ``TypeError``.  Without the flag every key must be\n"
        "  ``str``.  ``default`` is never called for a key.\n"
        "* ``OPT_STRICT_INTEGER`` (64) refuses an integer whose magnitude exceeds\n"
        "  ``2**53 - 1`` with ``TypeError('Integer exceeds 53-bit range')``.\n"
        "  Without it the encoder accepts an integer of any size.  The flag does\n"
        "  not apply to object keys.\n"
        "* The encoder has built-in adapters for exact ``datetime.datetime``,\n"
        "  ``datetime.date`` and ``datetime.time``, ``uuid.UUID``, ``enum.Enum``\n"
        "  instances and dataclass instances.  A date is ``YYYY-MM-DD``; a naive\n"
        "  datetime is ``YYYY-MM-DDTHH:MM:SS``; a time is ``HH:MM:SS``; each\n"
        "  gains ``.ffffff`` only when its microsecond is nonzero.  An aware\n"
        "  datetime appends a minute-rounded ``+HH:MM``/``-HH:MM`` offset from\n"
        "  ``utcoffset()`` (a ``None`` offset omits the suffix, and a raised\n"
        "  exception propagates), while a ``time`` with ``tzinfo`` raises\n"
        "  ``TypeError('datetime.time must not have tzinfo set')``.  A UUID is\n"
        "  its canonical 36-character string; an ``Enum`` member is its\n"
        "  ``.value`` under the same walk and options; a dataclass instance\n"
        "  whose type owns ``__dataclass_fields__`` is an object over its\n"
        "  instance ``__dict__`` in insertion order (extra attributes appear,\n"
        "  unset ``init=False`` and deleted fields do not), and a slots instance\n"
        "  skips an unset field.  ``OPT_INDENT_2`` applies to a dataclass, while\n"
        "  ``OPT_SORT_KEYS`` and ``OPT_NON_STR_KEYS`` do not change its own\n"
        "  keys; a nested dict value still honours them.  A subclass of an\n"
        "  exact datetime/date/time or UUID type is not claimed, and neither is\n"
        "  a dataclass subclass that does not own ``__dataclass_fields__``; an\n"
        "  ``IntEnum``, ``StrEnum`` or ``Flag`` member is an ordinary Enum\n"
        "  member and is claimed.\n"
        "* ``default`` is used only when it is callable; ``None`` or any other\n"
        "  object is silently ignored.  It is called once for an object that no\n"
        "  native type and no adapter claims, and its result is encoded with the\n"
        "  same walk and options.  An exception raised by the callback, even a\n"
        "  ``BaseException``, is cleared and the original object is refused with\n"
        "  ``TypeError('Object of type X is not JSON serializable')``.  More than\n"
        "  255 nested ``default`` calls raise\n"
        "  ``TypeError('default serializer exceeds recursion limit')``.\n"
        "  Containers that can run Python are copied before a child is encoded,\n"
        "  so a callback cannot change or free the open container or its\n"
        "  ancestors; a sibling container not yet entered is copied when its\n"
        "  own walk begins.  ``default`` is never called for a dict key, a\n"
        "  native type, an adapter-claimed type, or an adapter's own refusal.\n"
        "* ``dumps`` refusals keep this package's wording:\n"
        "  ``Object of type %s is not JSON serializable``, ``Dict keys must be\n"
        "  str, not %s``, ``Dict key must be a type serializable with\n"
        "  OPT_NON_STR_KEYS``, ``Circular reference detected``, ``Nesting depth\n"
        "  exceeds 1024``, ``Out of range float values are not JSON compliant``,\n"
        "  ``Integer exceeds 53-bit range`` and ``Dict integer key must be\n"
        "  within 64-bit range``.\n"
        "* numpy arrays are not supported by this build: no numpy adapter is\n"
        "  compiled, so a numpy value takes the unsupported-type refusal or the\n"
        "  ``default`` callable, where orjson has built-in numpy support.  Other\n"
        "  documented differences from orjson 3.13.0: more than three positional\n"
        "  arguments are refused where orjson ignores them; ``int``, ``str``,\n"
        "  ``list``, ``tuple`` and ``dict`` subclasses are not natively accepted;\n"
        "  a non-finite float is refused with ``ValueError`` rather than written\n"
        "  as ``null``; an exotic ``tzinfo`` whose ``utcoffset()`` returns\n"
        "  ``None`` omits the offset; and a slots dataclass with an unset field\n"
        "  skips it.\n"
        '"""\n'
        "\n"
        "from ._zigolean_json import (\n"
        "    DecodeError,\n"
        "    OPT_APPEND_NEWLINE,\n"
        "    OPT_INDENT_2,\n"
        "    OPT_NON_STR_KEYS,\n"
        "    OPT_SORT_KEYS,\n"
        "    OPT_STRICT_INTEGER,\n"
        "    dumps,\n"
        "    loads,\n"
        ")\n"
        "\n"
        "__all__ = [\n"
        '    "DecodeError",\n'
        '    "OPT_APPEND_NEWLINE",\n'
        '    "OPT_INDENT_2",\n'
        '    "OPT_NON_STR_KEYS",\n'
        '    "OPT_SORT_KEYS",\n'
        '    "OPT_STRICT_INTEGER",\n'
        '    "dumps",\n'
        '    "loads",\n'
        "]\n"
    )


def _check_platform() -> None:
    """The wheel is cp312-cp312 manylinux: release CPython 3.12 with glibc."""
    soabi = sysconfig.get_config_var("SOABI")
    if (
        sys.version_info[:2] != (3, 12)
        or sys.platform != "linux"
        or _ARCH != "x86_64"
        or sys.abiflags != ""
        or soabi != "cpython-312-x86_64-linux-gnu"
    ):
        raise RuntimeError(
            "zigolean-json 0.1.0 builds only for release CPython 3.12 "
            f"(glibc) on x86-64 Linux, not {sys.version.split()[0]} "
            f"{sys.platform}/{_ARCH} abiflags={sys.abiflags!r} SOABI={soabi!r}"
        )


def _zig_build(out_path: Path, workdir: Path) -> None:
    """Compile each translation unit, then link the extension.

    Zig 0.17 takes one root source file per invocation, so every unit is an
    object build and the shared library is linked from the objects.
    """
    _check_platform()
    zig = os.environ.get("ZIGOLEAN_ZIG", "zig")
    common = [
        "-O",
        "ReleaseFast",
        "-fPIC",
        "-target",
        f"x86_64-linux-gnu.{_glibc_target()}",
        "-mcpu",
        "baseline",
    ]
    objs = []
    objdir = workdir / "obj"
    objdir.mkdir(parents=True, exist_ok=True)
    for index, source in enumerate(SOURCES):
        obj = objdir / f"{index}.o"
        subprocess.run(
            [zig, "build-obj", *common, f"-femit-bin={obj}", source],
            cwd=REPO,
            check=True,
        )
        objs.append(str(obj))
    subprocess.run(
        [
            zig,
            "build-lib",
            "-dynamic",
            "-fstrip",
            "-lc",
            "-fallow-shlib-undefined",
            *common,
            f"-femit-bin={out_path}",
            *objs,
        ],
        cwd=REPO,
        check=True,
    )


def _extension_path(directory: Path) -> Path:
    suffix = sysconfig.get_config_var("EXT_SUFFIX")
    if not suffix:
        raise RuntimeError("EXT_SUFFIX is unavailable for this interpreter")
    return directory / f"_zigolean_json{suffix}"


def get_requires_for_build_wheel(config_settings=None):
    return []


def prepare_metadata_for_build_wheel(metadata_directory, config_settings=None):
    _check_platform()
    dist_info = Path(metadata_directory) / f"{DIST}-{VERSION}.dist-info"
    dist_info.mkdir(parents=True, exist_ok=True)
    (dist_info / "METADATA").write_text(_metadata(), encoding="utf-8")
    (dist_info / "WHEEL").write_text(_wheel_metadata(), encoding="utf-8")
    return dist_info.name


def _record_line(arcname: str, data: bytes) -> str:
    digest = base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b"=")
    return f"{arcname},sha256={digest.decode('ascii')},{len(data)}\n"


def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):
    name = _wheel_name()
    target = Path(wheel_directory) / name
    target.parent.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="zigolean-wheel-") as tmp:
        tmp_path = Path(tmp)
        ext = _extension_path(tmp_path)
        _zig_build(ext, tmp_path)
        payload: dict[str, bytes] = {
            f"{DIST}/__init__.py": _init_source().encode("utf-8"),
            f"{DIST}/{ext.name}": ext.read_bytes(),
            f"{DIST}-{VERSION}.dist-info/METADATA": _metadata().encode("utf-8"),
            f"{DIST}-{VERSION}.dist-info/WHEEL": _wheel_metadata().encode("utf-8"),
        }
        record = "".join(_record_line(k, v) for k, v in sorted(payload.items()))
        record += f"{DIST}-{VERSION}.dist-info/RECORD,,\n"
        payload[f"{DIST}-{VERSION}.dist-info/RECORD"] = record.encode("utf-8")

        # Fixed member timestamps make the wheel bytes a function of the
        # inputs, so the recorded hash identifies the source build.
        with zipfile.ZipFile(target, "w", zipfile.ZIP_DEFLATED) as zf:
            for arcname, data in sorted(payload.items()):
                info = zipfile.ZipInfo(arcname, date_time=(1980, 1, 1, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o644 << 16
                zf.writestr(info, data)
    return name
