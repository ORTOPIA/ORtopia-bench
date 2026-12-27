"""Check native decisions for P0452 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys
from decimal import Decimal
import copy

PROBLEM_ID = "P0452"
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
    if raw.get("schema_version") == "benchmark.template.v1":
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
        report = _verify(instance, solution, scratch, row, wrapped)
        if isinstance(report, dict) and report.get("category") == "unsupported" and report.get("passed") is None:
            return {**report, "problem_id": pid}
        if type(report) is not dict or type(report.get("passed")) is not bool:
            raise RuntimeError("Mathematical checker gave no verdict")
        return {**report, "problem_id": pid}
    except (OSError, ImportError) as exc:
        return {"passed": None, "problem_id": pid, "category": "check_error",
                "reason": f"{type(exc).__name__}: {exc}"}
    except (ValueError, KeyError, TypeError, ArithmeticError, IndexError, AttributeError, AssertionError) as exc:
        return {"passed": False, "problem_id": pid, "error": f"{type(exc).__name__}: {exc}"}


SOURCE_PAPER = 49

def _unique(pairs):
    d={}
    for k,v in pairs:
        if k in d:raise ValueError('Duplicate JSON key: '+k)
        d[k]=v
    return d

def _reject(token):raise ValueError('Nonfinite JSON constant: '+token)

def _binary64(value):
    if isinstance(value,dict):return {k:_binary64(v) for k,v in value.items()}
    if isinstance(value,list):return [_binary64(v) for v in value]
    if isinstance(value,Decimal):
        number=float(value)
        if not math.isfinite(number):raise ValueError('Input exceeds binary64 range')
        return number
    return value

def read_instance(path):
    data=json.loads(Path(path).read_text(encoding='utf-8-sig'),parse_float=Decimal,
                    parse_constant=_reject,object_pairs_hook=_unique)
    # Preserve the input arithmetic of each reviewed source parser.
    return data if SOURCE_PAPER in (24,32,59,61) else _binary64(data)

def canonical_decisions(data,result):
    if not isinstance(result,dict):raise ValueError('Decisions must be an object')
    iid=data['metadata']['instance_id']
    if result.get('instance_id')!=iid:raise ValueError('Decision instance_id mismatch')
    obj=result.get('objective_value')
    if type(obj) not in (int,float) or not math.isfinite(obj):raise ValueError('Finite objective_value required')
    if not isinstance(result.get('variables'),dict):raise ValueError('Complete variables object required')
    out={'instance_id':iid,'objective_value':obj,'variables':copy.deepcopy(result['variables'])}
    if 'beta' in out['variables'] and 'daily_objective_value' in result:
        out['daily_objective_value']=result['daily_objective_value']
    return out


def _verify(instance, solution, scratch, row, wrapped):
    from check_49 import check as verify
    data = read_instance(instance)
    if "metadata" not in data and not strict_mode():
        # The native parser requires provenance fields even when they play no
        # role in any mathematical row. Bind this unnamed input by its digest.
        data["metadata"] = dict(instance_id=hashlib.sha256(instance.read_bytes()).hexdigest(),
                                size="small", scale=1, seed=0, generator="unspecified")
        if "instance_id" not in row:
            row = dict(row, instance_id=data["metadata"]["instance_id"])
    if "instance_id" not in row and "instance_sha256" in row:
        row = dict(row, instance_id=data["metadata"]["instance_id"])
    decisions = canonical_decisions(data, row)
    decisions.update(status="SUBMITTED", error=None)
    return verify(data, decisions, source_path=SOLVER / "solver.py")


def strict_mode():
    import os
    return os.getenv("ORTOPIA_STRICT") == "1" or bool(os.getenv("ORTOPIA_OFFICIAL_DIR"))
