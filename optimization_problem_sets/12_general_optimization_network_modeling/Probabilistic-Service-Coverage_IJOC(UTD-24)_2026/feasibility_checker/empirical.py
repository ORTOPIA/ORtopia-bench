"""Feasibility checks for the registered empirical instance."""
import json
import math
import base64
import binascii
import hashlib
import io
import os
from pathlib import Path
import re
import zlib

import numpy as np


def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if pid!="P0432" or packet.get("problem_id",pid)!=pid:
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong problem"}
    if packet.get("instance_id", 'I012') != 'I012':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        details = evaluate(model, decisions)
        if details.get("missing"):
            return {"passed": None, "category": "incomplete", "feasibility_passed": None,
                    "reason": "Missing authenticated volume scenarios. Use --empirical-dir with <volume_id>/scenarios.npy. Public vector checks passed, some page links or read weights remain unchecked.",
                    "checks": details}
        value = details["candidate_bytes"]
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (CoefficientError, OSError) as exc:
        return {"passed": None, "category": "incomplete", "reason": str(exc)[:300]}
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score, "checks": details}



class CoefficientError(Exception):
    """An optional sidecar cannot be authenticated against the instance."""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def vector(packet, length):
    require(type(packet) is dict and set(packet)=={"encoding","data","bit_length","sha256"},
            "Each packed decision must include encoding, data, bit_length and sha256")
    require(packet["encoding"]=="zlib+base64" and type(packet["bit_length"]) is int
            and packet["bit_length"]==length, "Invalid packed vector format or bit length")
    size=(length+7)//8
    data=packet["data"]
    require(type(data) is str and len(data)<=4*((size+size//100+1024+2)//3),
            "Invalid encoded vector size")
    try:
        coded=base64.b64decode(data, validate=True)
        require(base64.b64encode(coded).decode("ascii")==data,"Noncanonical base64")
        stream=zlib.decompressobj()
        raw=stream.decompress(coded,size+1)
        require(stream.eof and not stream.unused_data and not stream.unconsumed_tail
                and len(raw)==size,"Wrong vector length, compressed trailer or incomplete stream")
    except (zlib.error,binascii.Error) as exc:
        raise ValueError("Invalid compressed binary vector") from exc
    require(hashlib.sha256(raw).hexdigest()==packet["sha256"],"Packed vector SHA-256 mismatch")
    if length%8:
        require(raw[-1]>>(length%8)==0,"Nonzero unused padding bits")
    return np.frombuffer(raw,dtype=np.uint8)


def coefficient_file(root, name, spec, rows):
    if not root:
        return None
    require(re.fullmatch("[a-z0-9_]+",name),"Unsafe volume name")
    entries=[directory/name/"scenarios.npy" for directory in
             (root, root/"P0432", root/"I012", root/"数据实例"/"I012")]
    if name=="proj_1":
        entries.extend([root/"数据实例"/"I011"/"scenarios.npy",root/"I011"/"scenarios.npy"])
    for file in entries:
        if not file.is_file():
            continue
        if root not in file.resolve().parents or file.stat().st_size!=spec["bytes"]:
            raise CoefficientError("Unexpected scenario path or size for "+name)
        raw=file.read_bytes()
        if hashlib.sha256(raw).hexdigest()!=spec["sha256"]:
            raise CoefficientError("Scenario SHA-256 mismatch for "+name)
        values=np.load(io.BytesIO(raw),allow_pickle=False)
        if values.dtype!=np.dtype("<u4") or values.shape!=(rows,3):
            raise CoefficientError("Scenario dimension mismatch for "+name)
        return values
    return None


def replay_volume(row, scenarios, v, z):
    # Each scenario is (first listed page rank, consecutive rank count,
    # observed read count). The archived incidence file is exactly the
    # concatenation of these rank ranges. Rebuild its NPY bytes in chunks
    # and check its original digest before accepting the computed residual.
    spec=row["incidence"]
    length=row["incidences"]
    header=io.BytesIO()
    np.lib.format.write_array_header_1_0(header, {"descr":"<u4","fortran_order":False,"shape":(length,)})
    digest=hashlib.sha256(header.getvalue())
    pages=np.unpackbits(v,bitorder="little",count=row["n"])
    chosen=np.unpackbits(z,bitorder="little",count=row["s"])
    count=reads=hits=0
    broken=False
    for b in range(0,row["s"],65536):
        part=scenarios[b:b+65536]
        low,width,mass=part.astype(np.int64).T
        if not (np.all(width>0) and np.all(mass>0) and np.all(low+width<=row["n"])):
            raise CoefficientError("Invalid scenario dimensions or mass")
        starts=width.cumsum()-width
        size=int(width.sum())
        ranks=np.arange(size,dtype="<u4")
        ranks+=np.repeat((low-starts).astype("<u4"),width)
        digest.update(ranks)
        selected=chosen[b:b+len(part)]
        complete=np.bitwise_and.reduceat(pages[ranks],starts)
        broken|=bool((selected>complete).any())
        reads+=int(mass.sum())
        hits+=int(selected@mass)
        count+=size
    if (count!=length or reads!=row["reads"] or spec["bytes"]!=header.tell()+4*count
            or digest.hexdigest()!=spec["sha256"]):
        raise CoefficientError("Incidence digest or read frequency mismatch for "+row["volume_id"])
    require(not broken,"An admitted read requires an unavailable page at "+row["volume_id"])
    return hits


def evaluate(model, decisions):
    require(type(decisions) is dict and set(decisions)=={"bit_order","volumes"}
            and decisions["bit_order"]=="little","Expected little-endian packed x, v and z vectors")
    submitted=decisions["volumes"]
    volume_list=model["volumes"]
    require(type(submitted) is list and len(submitted)==len(volume_list),"Wrong volume count")
    volumes={}
    for item in submitted:
        require(type(item) is dict and set(item)=={"volume_id","decision_vectors"} and
                type(item["volume_id"]) is str and item["volume_id"] not in volumes,
                "Malformed or duplicate volume")
        volumes[item["volume_id"]]=item["decision_vectors"]
    require(set(volumes)=={row["volume_id"] for row in volume_list},"Missing or unknown volumes")
    root=os.environ.get("ORTOPIA_EMPIRICAL_DIR")
    if root:
        root=Path(root).resolve(strict=True)
    bits=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
    missing=[]
    covered=selected=upper=recognized=page_entries=link_rows=variables=0
    for row in volume_list:
        name=row["volume_id"]
        n,s=row["n"],row["s"]
        answer=volumes[name]
        require(type(answer) is dict and set(answer)=={"x","v","z"},"Expected exactly x, v and z")
        x=vector(answer["x"],n)
        v=vector(answer["v"],n)
        z=vector(answer["z"],s)
        require(not np.any(v&~x),"A service page is not resident at "+name)
        nx,nv,nz=(int(bits[q].sum()) for q in (x,v,z))
        require(nz<=nv*(nv+1)//2,"Too many distinct intervals for the service pages at "+name)
        selected+=nx
        covered+=nv
        page_entries+=n
        variables+=2*n+s
        scenarios=coefficient_file(root,name,row["scenarios"],s) if s else np.empty((0,3),dtype="<u4")
        if scenarios is None:
            missing.append(name)
            # Each distinct omitted read footprint has positive frequency.
            upper+=row["reads"]-(s-nz) if nz else 0
        else:
            hits=replay_volume(row,scenarios,v,z)
            recognized+=hits
            upper+=hits
            link_rows+=row["incidences"]
    eps=model["epsilon"]
    total=model["read_operations"]
    required=total-total*eps["numerator"]//eps["denominator"]
    require(upper>=required,"Insufficient read coverage across the measured site")
    details=dict(binary_variables=variables,volume_count=len(volumes),page_inequalities=page_entries,
                 incidence_inequalities=link_rows,resident_pages=selected,service_pages=covered,
                 authenticated_hits=recognized,read_upper_bound=upper,required_reads=required,
                 candidate_bytes=selected*model["c"]["bytes_per_resident_page"],missing=missing)
    if not missing:
        if (variables!=model["original_model_variables"] or page_entries+link_rows+1!=model["original_linear_constraints"]):
            raise CoefficientError("Instance totals do not agree")
        details["site_chance_inequality"]=True
    return details
