"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'I016') != 'I016':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (FileNotFoundError) as exc:
        return {"passed": None, "category": "missing_artifact", "reason": str(exc)[:300]}
    except (OSError, EOFError, AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "native offline makespan with fixed node placements, excluding operational release calendars",
            "optimality_checked": False, "value": score}


from pathlib import Path
from collections import defaultdict
import numpy as np
import os, csv, base64, gzip, io, hashlib

def evaluate(conf, sol):
    source=Path(os.environ.get("ORTOPIA_EMPIRICAL_DIR","."))/"operations.tsv.gz"
    if not source.is_file() or hashlib.sha256(source.read_bytes()).hexdigest()!=conf["instance_data"][source.name]:
        raise FileNotFoundError("Pass --empirical-dir containing the registered operations.tsv.gz to verify duration and node requirements")
    def stream(k):
        field=sol[k]
        assert field["encoding"]=="gzip+base64"
        return gzip.GzipFile(fileobj=io.BytesIO(base64.b64decode(field["data"],validate=True)),mode="rb")
    jobs={}
    by_node=defaultdict(list)
    with gzip.open(source,"rt") as data:
        for row in csv.DictReader(data,delimiter="\t"):
            i=int(row['job'])
            p=int(row['duration'])
            ns=tuple(row['nodes'].split(','))
            assert i not in jobs and p>0 and len(set(ns))==len(ns) and ns
            jobs[i]=(p,ns)
            for node in ns:by_node[node].append(i)
    nodes=conf["nodes"]
    assert sorted(by_node)==sorted(nodes) and len(jobs)==conf["operation_count"]
    starts={}
    with stream("schedule") as data:
        assert data.readline(80).rstrip()==b"job\tstart\tp"
        for _ in range(len(jobs)):
            i,t,p=map(int,data.readline(128).split(b"\t"))
            assert i in jobs and i not in starts and p==jobs[i][0] and 0<=t<=conf["big_M"]-p
            starts[i]=t
        assert not data.read(1)
    with stream("U") as uf:
        ranks={key:j for j,key in enumerate(nodes)}
        for i in sorted(jobs):
            row=uf.read((len(nodes)+7)//8)
            assert len(row)==(len(nodes)+7)//8 and int.from_bytes(row,"little")==sum(1<<ranks[j] for j in jobs[i][1])
        assert not uf.read(1)
    pairs=0
    with stream("X") as xf:
        for node in nodes:
            ids=sorted(by_node[node])
            seq=sorted(ids,key=starts.get)
            assert all(starts[i]+jobs[i][0]<=starts[j] for i,j in zip(seq,seq[1:])),node
            rank={i:k for k,i in enumerate(seq)}
            order=np.array([rank[i] for i in ids],dtype=np.int32)
            for j in range(len(ids)-1):
                expected=np.packbits(order[j]<order[j+1:],bitorder="little").tobytes()
                assert xf.read(len(expected))==expected
                pairs+=len(ids)-1-j
        assert not xf.read(1)
    assert pairs==conf["variables_by_family"]["X"]
    return max(starts[i]+jobs[i][0] for i in jobs)
