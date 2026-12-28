"""P0506 registered submission reader and feasibility replay."""


import ast
import base64
import binascii
import io
import json
import math
import numbers
from pathlib import Path
import re
import struct
import zipfile
import zlib

import numpy as np

MAX_FILE = 256 * 1024**2
MAX_CONTENT = 1536 * 1024**2
MAX_ARRAYS = 512
MAX_HEADER = 4096
KEY = re.compile(r"[A-Za-z_][A-Za-z0-9_]{0,127}")
NUMERIC = {"bool", "bool_", "?", "b1", "int", "float", "double"}
NUMERIC.update(f"{s}{n}" for s in ("int", "uint", "float") for n in (8,16,32,64) if (s,n)!=("float",8))
NUMERIC.update(f"{s}{n}" for s in "iuf" for n in (1,2,4,8) if (s,n)!=("f",1))


class Invalid(ValueError):
    """The submitted data is malformed or does not satisfy its contract."""


def require(ok, message):
    if not ok:
        raise Invalid(message)


def failed(passed, category, reason):
    return dict(passed=passed, objective=None, category=category, reason=reason)


def _pairs(items):
    d = dict(items)
    require(len(items) == len(d), "Duplicate JSON keys")
    return d


def _constant(_):
    raise Invalid("Nonfinite JSON number")


def _dtype(name):
    # Never give a user-controlled structured dtype, object, subarray or
    # flexible-length type to the NumPy dtype parser.
    require(type(name) is str and name and
            (name[1:] if name[0] in "<>=|" else name) in NUMERIC, "Unsupported numeric dtype")
    dt = np.dtype(name)
    require(dt.kind in "biuf" and dt.fields is None and dt.itemsize <= 8, "Unsupported dtype")
    return dt


def _check_key(key):
    require(type(key) is str and KEY.fullmatch(key) and not key.startswith("__"),
            "Invalid array name")


def _finite(a):
    if a.dtype.kind == "f":
        require(np.isfinite(a).all(), "All decisions must be finite")
    if a.dtype.kind == "b":
        require((a.view(np.uint8) <= 1).all(), "Noncanonical Boolean array")
    return a


def _exact_cast(a, dt):
    if a.dtype == dt:
        return a
    if a.size and dt.kind in "biu":
        lo, hi = (0, 1) if dt.kind == "b" else (np.iinfo(dt).min, np.iinfo(dt).max)
        require(lo <= a.min().item() and a.max().item() <= hi, "Integer would be out of range")
        if a.dtype.kind == "f":
            require(np.equal(a, np.trunc(a)).all(), "Fractional integer")
    with np.errstate(over="raise", invalid="raise"):
        b = a.astype(dt)
        require(np.array_equal(b.astype(a.dtype), a), "Inexact conversion to requested dtype")
    return b


def _json_array(obj, remaining):
    target = None
    if type(obj) is dict:
        require(obj.keys() == {"dtype", "data"}, "Typed decision needs dtype and data")
        target = _dtype(obj["dtype"])
        obj = obj["data"]
    # Validate leaves before NumPy inference, which can promote mixed values
    # to string, object, or a floating type that silently loses integer bits.
    big = real = negative = unsigned = False
    count = 0
    def visit(v, level):
        nonlocal big, real, negative, unsigned, count
        if type(v) is list:
            require(level < 16, "Too many dimensions")
            for item in v:
                visit(item, level+1)
        else:
            require(type(v) in (int, bool, float), "Only numeric arrays or scalars are allowed")
            count += 1
            if type(v) is int:
                require(-(1 << 63) <= v < (1 << 64), "Integer outside 64-bit range")
                big |= abs(v) > 2**53
                unsigned |= v >= 2**63
                negative |= v < 0
            elif type(v) is float:
                real = True
                require(math.isfinite(v), "Nonfinite JSON number")
    visit(obj, 0)
    require(not (big and real) and not (negative and unsigned), "Use typed NPZ for mixed large numbers")
    require(count*(target.itemsize if target is not None else 1) <= remaining, "Decision too large")
    dt = np.uint64 if unsigned else np.int64 if not count else None
    a = _finite(np.asarray(obj, dtype=dt))
    require(a.dtype.kind in "biuf", "Invalid decision data")
    if target is not None:
        a = _exact_cast(a, target)
    require(a.nbytes <= remaining, "Unpacked decisions exceed budget")
    return a


def _npy(member, size):
    # Check the exact array payload size with unbounded Python integer arithmetic
    # before allocating. Never use pickle, unpack to disk, or process nested ZIPs.
    magic = member.read(8)
    require(magic[:6] == b"\x93NUMPY" and magic[6:] in (b"\x01\x00", b"\x02\x00", b"\x03\x00"),
            "Expected a numeric .npy member")
    n = 2 if magic[6] == 1 else 4
    header_size = int.from_bytes(member.read(n), "little")
    require(1 <= header_size <= MAX_HEADER, "Bad NPY header length")
    text = member.read(header_size).decode("ascii")
    # NumPy's format consists of exactly three literal fields. Beware duplicate
    # fields and do not evaluate expressions from an untrusted member.
    node = ast.parse(text.strip(), mode="eval").body
    require(isinstance(node, ast.Dict) and len(node.keys) == 3, "Invalid NPY header")
    header = ast.literal_eval(node)
    require(header.keys() == {"descr","fortran_order","shape"}, "Unexpected NPY header")
    dt, shape, order = _dtype(header["descr"]), header["shape"], header["fortran_order"]
    require(type(order) is bool and type(shape) is tuple and len(shape) <= 16 and
            all(type(s) is int and 0 <= s <= MAX_CONTENT for s in shape), "Invalid NPY shape")
    count = math.prod(shape)
    require(math.prod(max(1,s) for s in shape) <= MAX_CONTENT and
            8+n+header_size+count*dt.itemsize == size, "NPY shape/size mismatch")
    data = np.empty(count, dtype=dt)
    dest = memoryview(data).cast("B")
    for offset in range(0, len(dest), 1024**2):
        chunk = dest[offset:offset+1024**2]
        require(member.readinto(chunk) == len(chunk), "Truncated NPY member")
    require(not member.read(1), "Unexpected NPY tail")
    return _finite(data.reshape(shape, order="F" if order else "C"))


def _npz(raw):
    # NumPy savez[_compressed] uses a standard end record without an archive
    # comment at these sizes. Limit central directory size before ZipFile opens.
    require(len(raw) >= 22 and raw[-22:-18] == b"PK\x05\x06", "Expected NPZ archive")
    disk, disk0, local_count, total, directory_size, offset, comment = struct.unpack("<HHHHIIH", raw[-18:])
    require(disk == disk0 == comment == 0 and 0 < local_count == total <= MAX_ARRAYS and
            directory_size <= 1024**2 and offset + directory_size == len(raw)-22,
            "Unsupported NPZ directory")
    result = {}
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        members = archive.infolist()
        require(len(members) == total and sum(m.file_size for m in members) <= MAX_CONTENT,
                "Unpacked NPZ exceeds budget")
        for member in members:
            name = member.filename
            require(name == member.orig_filename and name.endswith(".npy")
                    and member.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                    and not member.flag_bits & 1, "Only unencrypted NPY members are allowed")
            key = name[:-4]
            _check_key(key)
            require(key not in result, "Duplicate decision member")
            with archive.open(member, "r") as stream:
                result[key] = _npy(stream, member.file_size)
    return result


def read_candidate(path, pid=None):
    limit = MAX_FILE
    try:
        require(path.is_file() and not path.is_symlink() and 0 < path.stat().st_size <= limit,
                "Missing, empty or oversized candidate.json")
        with path.open("rb") as stream:
            raw = stream.read(limit + 1)
        require(len(raw) <= limit, "Candidate exceeds case size limit")
        packet = json.loads(raw.decode("utf-8"), object_pairs_hook=_pairs, parse_constant=_constant)
        del raw
        require(type(packet) is dict, "Expected a submission object")
        # Optional self-reported numbers are annotations only. They cannot
        # influence scoring or replace any required decision.
        for key in ("objective", "objective_value"):
            if key in packet:
                value = packet.pop(key)
                require(type(value) in (int, float) and math.isfinite(value),
                        "Self-reported objective must be a finite number")
        if packet.keys() == {"npz_base64"}:
            encoded = packet["npz_base64"]
            require(type(encoded) is str, "Expected base64 string")
            return _npz(base64.b64decode(encoded, validate=True))
        require(packet.keys() == {"decisions"}, "Expected decisions or npz_base64")
        values = packet["decisions"]
        require(type(values) is dict and 0 < len(values) <= MAX_ARRAYS, "Invalid decisions object")
        remaining = MAX_CONTENT
        result = {}
        for k, v in values.items():
            _check_key(k)
            result[k] = _json_array(v, remaining)
            remaining -= result[k].nbytes
        return result
    except Invalid:
        raise
    except (ValueError, TypeError, ArithmeticError, KeyError, IndexError, EOFError,
            RecursionError, SyntaxError, zipfile.BadZipFile, zlib.error, struct.error,
            binascii.Error, NotImplementedError) as exc:
        raise Invalid(f"Malformed numeric submission ({type(exc).__name__})") from None


_CERTIFIED = {'P0506': ('brownian506_bounds', 'chain_length')}


def _replay(pid, module, special, d, arrays, sol, certificate):
    name, fields = _CERTIFIED[pid]
    keys = fields.split()
    require(keys[0] in sol, 'Expected full policy certificate ' + fields)
    require(set(sol) == set(keys), 'Expected integer certificate arrays ' + fields)
    cert = certificate
    witness = {k: _exact_cast(sol[k], np.dtype('i4')) for k in keys}
    require(witness['chain_length'].shape == (d['pools'],), 'Incorrect chain count')
    depth = witness['chain_length']
    outside = (depth < 1) | (depth > d['servers'])
    if outside.any():
        i = int(outside.argmax())
        raise Invalid(f"Invalid cyclic predecessor certificate: {int(outside.sum())} lengths outside "
                      f"[1, {d['servers']}], first chain_length[{i}]={int(depth[i])}")
    r = cert.replay(d, dict(arrays), witness)
    return dict(r, verification_scope='full_problem_certificate', objective_kind='feasible_upper_bound')


def _format(pid, report):
    if type(report) is not dict:
        return failed(None, 'judge_error', 'Unexpected verifier output')
    passed = report.get('passed')
    if passed is not None and (not isinstance(passed, (bool, np.bool_))):
        return failed(None, 'judge_error', 'Unexpected verifier status')
    reason = report.get('reason')
    if not isinstance(reason, str) or '/' in reason or '\\' in reason:
        reason = ''
    reason = ' '.join(reason.split())[:240]
    if passed is None:
        return failed(None, 'judge_error', reason or 'Trusted replay incomplete')
    if not passed:
        return failed(False, 'rejected', reason or 'Feasibility checks failed')
    objective = report.get('objective')
    if not isinstance(objective, numbers.Real) or isinstance(objective, (bool, np.bool_)):
        return failed(None, 'judge_error', 'Missing scalar objective in trusted result')
    else:
        objective = float(objective)
        if not math.isfinite(objective):
            return failed(False, 'rejected', 'Nonfinite objective')
    output = dict(passed=True, objective=objective, category='verified')
    for k in ('objective_kind', 'objective_sense', 'verification_scope', 'bound_type', 'minimum_leaf_reward', 'maximum_leaf_reward', 'mean_leaf_reward_diagnostic', 'candidate_gain_lower', 'max_violation'):
        value = report.get(k)
        if isinstance(value, str) and len(value) < 128:
            output[k] = value
        elif isinstance(value, numbers.Real) and math.isfinite(float(value)):
            output[k] = float(value)
    if report.get('verification_scope') == 'full_problem_certificate':
        for field in ('lower_bound', 'upper_bound', 'lower_ticks', 'upper_ticks',
                      'denominator', 'optimal_policy_proved', 'optimal_value_interval_closed',
                      'policy', 'model_scope', 'lower_source', 'upper_source'):
            if field in report:
                output[field] = report[field]
    return output


def check(pid, instance: Path, solution: Path, scratch: Path):
    try:
        if pid != 'P0506':
            raise ValueError('Incorrect problem ID')
        d = json.loads(Path(instance).read_bytes())
        fresh = d.get('problem', pid) == pid and d.get('case') != 'H001'
        if not fresh and (d.get('problem') != pid or d.get('case') != 'H001'):
            raise ValueError('Unexpected input')
        module = special = None
        import brownian506_bounds as certificate
        sol = read_candidate(Path(solution).resolve(strict=True), pid)
        arrays_path = Path(scratch) / 'data.npz'
        if not arrays_path.is_file():
            arrays_path = Path(instance).with_name('data.npz')
        from contextlib import nullcontext
        context = nullcontext({}) if fresh and not arrays_path.is_file() else np.load(arrays_path, allow_pickle=False)
        with context as arrays:
            try:
                with np.errstate(over='raise', invalid='raise'):
                    if fresh:
                        from generated_check import verify as check_generated
                        return check_generated(d, arrays, sol, Path(instance), Path(scratch))
                    result = _replay(pid, module, special, d, arrays, sol, certificate)
            except Invalid:
                raise
            except KeyError as exc:
                key = str(exc.args[0]) if exc.args else ''
                if not KEY.fullmatch(key) or key in sol:
                    raise
                return failed(False, 'rejected', f'Missing decision field {key}')
            except (IndexError, TypeError, ValueError, OverflowError, ZeroDivisionError, FloatingPointError, AssertionError, RecursionError) as exc:
                return failed(False, 'rejected', f'Invalid decision dimensions, domain or value ({type(exc).__name__})')
        return _format(pid, result)
    except Invalid as exc:
        return failed(False, 'malformed', str(exc))
    except Exception as exc:
        return failed(None, 'judge_error', f'Check trusted input, adapter and resources ({type(exc).__name__})')
