"""Check native decisions for P0486 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys

PROBLEM_ID = "P0486"
SOLVER = Path(__file__).resolve().parents[1] / "solver_code"


def _read(path):
    def unique(pairs):
        values = dict(pairs)
        if len(values) != len(pairs):
            raise ValueError("Duplicate JSON property")
        return values

    def invalid(value):
        raise ValueError("Invalid JSON number " + value)

    def finite(value):
        x = float(value)
        if not math.isfinite(x):
            raise ValueError("Nonfinite number")
        return x

    return json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=unique,
                      parse_constant=invalid, parse_float=finite)


def _candidate(instance, solution):
    raw = _read(solution)
    if type(raw) is not dict:
        raise ValueError("Expected a submission object")
    digest = hashlib.sha256(instance.read_bytes()).hexdigest()
    if raw.get("instance_sha256", digest) != digest or raw.get("problem_id", PROBLEM_ID) != PROBLEM_ID:
        raise ValueError("Wrong problem or instance identity")
    if not any(key in raw for key in ("schema_version", "contract_sha256", "representation", "template")):
        return raw, False
    fields = {"schema_version", "problem_id", "instance_sha256", "decisions"}
    if raw.get("schema_version") in ("benchmark.template.v1", "benchmark.solution.v1"):
        if not fields <= raw.keys() <= fields | {"instructions"}:
            raise ValueError("Fill the template and remove its blank marker")
    else:
        raise ValueError("Supply native decisions or a completed benchmark.template.v1")
    if type(raw["decisions"]) is not dict or not raw["decisions"]:
        raise ValueError("Missing decision object")
    return raw["decisions"], True


def check(pid, instance, solution, scratch):
    if pid != PROBLEM_ID:
        raise ValueError("Wrong problem")
    if not __debug__:
        raise RuntimeError("Enable Python assertions for mathematical verification")
    try:
        row, wrapped = _candidate(instance, solution)
        feedback = _feedback(_read(instance), row, solution, hashlib.sha256(instance.read_bytes()).hexdigest())
        if feedback is not None:
            return {**feedback, "problem_id": pid}
        report = _verify(instance, solution, scratch, row, wrapped)
        if type(report) is not dict or type(report.get("passed")) is not bool:
            raise RuntimeError("Mathematical checker gave no verdict")
        return {**report, "problem_id": pid}
    except (OSError, ImportError) as exc:
        return {"passed": None, "problem_id": pid, "category": "check_error",
                "reason": f"{type(exc).__name__}: {exc}"}
    except (ValueError, KeyError, TypeError, ArithmeticError, IndexError, AttributeError, AssertionError) as exc:
        return {"passed": False, "problem_id": pid, "error": f"{type(exc).__name__}: {exc}"}


def _decoder_shape(source):
    """Identify the table *decoder* syntax only. Never execute submitted Python."""
    import ast
    if type(source) is not str or len(source) > 4096:
        raise ValueError("Expected a short data-only pricing table decoder")
    try:
        tree = ast.parse(source)
    except (SyntaxError, RecursionError) as exc:
        raise ValueError("Malformed pricing table decoder") from exc

    def shape(node):
        if isinstance(node, ast.AST):
            # Ignore source positions and version-dependent optional fields.
            return (type(node).__name__, tuple((k, shape(v)) for k, v in ast.iter_fields(node)
                                               if v is not None and v != []))
        if isinstance(node, list):
            return tuple(map(shape, node))
        return node

    return hashlib.sha256(repr(shape(tree)).encode()).hexdigest()

# Hash only the decoder AST when an executable description accompanies a
# table. This allowlist disambiguates lookup conventions, never certificates,
# values, time grids or action data. New submissions can omit Python entirely
# by using the explicit "format" names below.
_DELTA_READER = "80c06231b29c59e5a3afaf4de230e666e4865ec4284ccbc13c8044fd8840fa2a"
_CAPPED_READER = "0daa6fa797ae8f5ae268ded97131a95a93cbdcef5931b3aba4bfeca2f6e9fda8"


def _delta_policy(data, policy):
    """Reverse time, sell first at s=0. Before t=144 retain the total discount."""
    import base64
    import zlib
    import numpy as np

    fields = {"grid", "table", "left_endpoints_reverse"}
    if set(policy) == fields | {"python", "entrypoint"}:
        if (policy["entrypoint"] != "make_policy(policy)(time, sold, revenue)" or
                _decoder_shape(policy["python"]) != _DELTA_READER):
            raise ValueError("Unrecognized delta price table decoder")
    elif set(policy) != fields | {"format"} or policy["format"] != "reverse_delta_i16":
        raise ValueError("Expected reverse_delta_i16 price data or matching decoder")
    grid, times = policy["grid"], policy["left_endpoints_reverse"]
    if (data["C"] != 12 or data["T"] != 256 or type(grid) is not int or
            not 1 <= grid <= 2048 or grid & (grid - 1)):
        raise ValueError("Wrong horizon, stock or price grid for reverse_delta_i16")
    if (type(times) is not list or not 1 <= len(times) <= 65536 or
            any(type(t) not in (int, float) or not 0 <= t < 256 for t in times)
            or times[-1] != 0 or 144 not in times
            or any(a <= b for a, b in zip(times, times[1:]))):
        raise ValueError("Descending time grid must split at t=144 and end at zero")
    # Sold=0 has no prior deficit. At sold >= 8, or t >= 144, it is ignored.
    starts = np.cumsum([0, 1] + [(4 + 2*s)*grid + 1 for s in range(1, 8)] + [1]*4)
    columns = [int(starts[-1]) + 1 if t < 144 else 13 for t in times]
    if (sum(columns) > 400_000_000 or type(policy["table"]) is not str
            or len(policy["table"]) > 128*1024**2):
        raise ValueError("Invalid or oversized price table")
    stream = memoryview(base64.b64decode(policy["table"], validate=True))
    decoder = zlib.decompressobj()
    cursor = 0
    try:
        for left, width in zip(times, columns):
            raw = bytearray()
            while len(raw) < 2*width:
                buf = decoder.unconsumed_tail
                if not buf:
                    buf = stream[cursor:cursor+65536]
                    cursor += len(buf)
                chunk = decoder.decompress(buf, 2*width-len(raw))
                if not chunk and (not buf or decoder.eof):
                    raise ValueError("Truncated delta price table")
                raw.extend(chunk)
            discounts = np.cumsum(np.frombuffer(raw, dtype="<i2"), dtype=np.int64)
            if discounts.min() < 0 or discounts.max() > min(32767, 16*grid):
                raise ValueError(f"Price range or signed decoder overflow at t={left}")
            if left < 144:
                for s in range(7):
                    section = discounts[starts[s]:starts[s+1]]
                    if np.max(section + np.arange(len(section))) >= starts[s+2] - starts[s+1]:
                        raise ValueError(f"Incomplete successor price grid at t={left}, sold={s}")
        if len(stream) - cursor > 16:
            raise ValueError("Trailing price stream data")
        trailer = decoder.unconsumed_tail + stream[cursor:].tobytes()
        if (len(trailer) > 16 or decoder.decompress(trailer, 1) or not decoder.eof
                or decoder.unused_data or decoder.unconsumed_tail):
            raise ValueError("Incorrect delta price stream length")
    except zlib.error as exc:
        raise ValueError("Corrupt delta price stream") from exc
    return len(times), sum(columns)


def _capped_policy(data, policy, solution):
    """Reverse, fixed time intervals. Sold-major rows with capped deficit."""
    import struct
    import zlib
    import numpy as np

    def sibling(name, limit):
        if not isinstance(name, str) or not name or Path(name).name != name or ":" in name:
            raise ValueError("Expected a sibling pricing attachment")
        path = solution.with_name(name)
        if (path.resolve().parent != solution.resolve().parent or not path.is_file()
                or path.stat().st_size > limit):
            raise ValueError("Missing, unsafe or oversized pricing attachment")
        return path.read_bytes()

    fields = {"price_denominator", "steps_per_unit", "table_file"}
    grid, rate = policy["price_denominator"], policy["steps_per_unit"]
    if (data["C"] != 33 or data["T"] != 128 or type(grid) is not int or
            type(rate) is not int or not 1 <= grid <= 4095 or not 1 <= rate <= 256):
        raise ValueError("Wrong horizon, stock or price grid for reverse_capped_u16")
    if set(policy) == fields | {"python_file", "type", "entry_point", "usage"}:
        if (policy["type"] != "feedback" or policy["entry_point"] != "quote(t,sold,revenue)"
                or (grid, rate, policy["table_file"]) != (116, 16, "pricing.bin")
                or _decoder_shape(sibling(policy["python_file"], 4096).decode("utf8")) != _CAPPED_READER):
            raise ValueError("Unrecognized capped price table decoder")
    elif set(policy) != fields | {"format"} or policy["format"] != "reverse_capped_u16":
        raise ValueError("Expected reverse_capped_u16 price data or matching decoder")
    count = 128*rate
    entries = 33*(count + 108*rate*46*grid)
    if entries > 600_000_000:
        raise ValueError("Oversized capped price table")
    packed = sibling(policy["table_file"], 256*1024**2)
    header = 8*(count+1)
    if len(packed) < header:
        raise ValueError("Truncated price index")
    offsets = struct.unpack_from(f"<{count+1}Q", packed)
    if offsets[0] != header or offsets[-1] != len(packed) or any(
            l >= r for l, r in zip(offsets, offsets[1:])):
        raise ValueError("Invalid price block offsets")
    for i, (l, r) in enumerate(zip(offsets, offsets[1:])):
        # Every deficit is clamped to a valid column. At t >= 108 the
        # quote is independent of revenue. No quote is used after stockout.
        size = 2 * 33 * (1 if i < 20*rate else 46*grid + 1)
        decoder = zlib.decompressobj()
        try:
            raw = decoder.decompress(packed[l:r], size+1)
        except zlib.error as exc:
            raise ValueError(f"Corrupt price block {i}") from exc
        if (len(raw) != size or not decoder.eof or decoder.unused_data or
                decoder.unconsumed_tail or np.frombuffer(raw, dtype="<u2").max() > 16*grid):
            raise ValueError(f"Invalid price block length or discount at reverse row {i}")
    return count, entries


def _feedback(data, row, solution, digest):
    policy = row.get("policy")
    if (data.get("F", {}).get("family") != "uniform" or data.get("p_bar") != 16
            or not isinstance(policy, dict) or not any(
                k in policy for k in ("table", "table_file", "source", "python_file", "python"))):
        return None
    if (row.get("instance_id") != data.get("metadata", {}).get("instance_id")
            or row.get("instance_sha256", digest) != digest or row.get("problem_id", PROBLEM_ID) != PROBLEM_ID):
        raise ValueError("Wrong pricing policy instance")
    cert = row.get("certificate")
    if isinstance(cert, dict) and cert.get("input_sha256", digest) != digest:
        raise ValueError("Price certificate identifies a different input")
    if row.keys() - {"policy", "objective", "status", "absolute_gap_upper", "certificate",
                    "instance_id", "instance_sha256", "problem_id"}:
        raise ValueError("Unexpected or conflicting pricing decisions")
    if "table" in policy:
        rows, entries = _delta_policy(data, policy)
    elif "table_file" in policy:
        rows, entries = _capped_policy(data, policy, solution)
    else:
        return dict(passed=None, feasibility_passed=None, objective_verified=False,
                    category="unsupported_policy",
                    reason="Dynamic policy source alone has no static quote table. Submit data; Python is never executed.")
    return dict(passed=None, feasibility_passed=True, objective_verified=False,
                optimality_passed=None, category="policy_only", time_rows=rows,
                table_entries=entries, verification_scope="Pre-sale quote, stock stop and feedback domain",
                reason="Feedback prices feasible. Expected revenue and certificate not independently verified.")


def _verify(instance, solution, scratch, row, wrapped):
    if (_read(instance).get("F", {}).get("family") == "power"
            and row.get("policy", {}).get("format") == "constant_price"):
        from power_policy import verify
        return verify(instance, row)
    sys.path.insert(0, str(SOLVER / "source"))
    from publication_check import check as verify
    if wrapped:
        solution = scratch / "submitted.json"
        solution.write_text(json.dumps(row, ensure_ascii=False, allow_nan=False), encoding="utf8")
    result = verify(instance, solution)
    return result if isinstance(result, dict) else {"passed": result}
