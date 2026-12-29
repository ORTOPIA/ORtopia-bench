"""Independent primal checks for the registered empirical instance."""
import json
import math
import hashlib
import os
from pathlib import Path
from fractions import Fraction
from collections import Counter


def attachment(d, key):
    root = os.environ.get("ORTOPIA_EMPIRICAL_DIR")
    if not root:
        raise MissingObservations(f"Provide --empirical-dir containing {key}.json")
    buf = (Path(root) / (key + ".json")).read_bytes()
    if hashlib.sha256(buf).hexdigest() != d[key + "_sha256"]:
        raise MissingObservations(f"Incorrect registered {key}.json digest")
    return buf


class MissingObservations(Exception):
    pass


def require(ok,reason):
    if not ok:
        raise ValueError(reason)

def size(d):
    return d['dimension']*len(d['groups'])


def continuous(v):
    # Exact decimal or a/b serialization of any finite real-valued design entry.
    # Keep integers unchanged so legacy query streams retain integer arithmetic.
    if type(v) is int:
        return v
    require(type(v) in (str, float, Fraction), 'invalid continuous number')
    if type(v) is float:
        require(math.isfinite(v), 'nonfinite coordinate')
    return Fraction(str(v))

def verify_schedule(d,x,batches):
    m=d['dimension']
    z=d['max_tick']
    last={}
    edges=0
    vectors=[]
    for i,(chord,velocity,hz) in enumerate(d['groups']):
        w=x[i*m:(i+1)*m]
        require(sum(w)==z,f'simplex {i}')
        if (chord,velocity) in last:
            prev=last[chord,velocity]
            for j,(u,v) in enumerate(zip(prev,w)):
                require(abs(u-v)<=d['ramp'],f'frequency change at {i},{j}')
                edges+=1
        vectors.append(w)
        last[chord,velocity]=w
    for j,column in enumerate(zip(*vectors)):
        require(sum(column)<=d['specialist_cap'],f'specialist budget {j}')

    require(type(batches)is list and 1<=len(batches)<=d['budget'],'history length')
    require(all(type(batch)is list for batch in batches) and sum(map(len,batches))<=d['budget'],'query budget')
    oracle=Oracle(d)
    for batch in batches:oracle.batch(batch)
    best=min(state[2]for state in oracle.points)
    point=tuple(map(tuple,vectors))
    require(any(p==point and value==best for p,_,value in oracle.points),'selected point is not a queried minimizer')
    score=sum(oracle.group_loss(i,w) for i,w in enumerate(vectors))/d['score_divisor']
    require(score==best/d['score_divisor'],'incremental oracle mismatch')
    return score,dict(simplex=len(vectors),adjacent_frequency=edges,specialist_budget=m)

class Oracle:
    def __init__(self,d):
        self.d=d
        self.m=d['dimension']
        self.n=len(d['groups'])
        buf=attachment(d, 'oracle')

        self.rows=[[]for _ in d['groups']]
        for i,y,*v in json.loads(buf):
            self.rows[i].append((y*d['max_tick'],v))
        self.edges=[]
        for g,a in enumerate(d['groups']):
            self.edges.append([k for k in (g-1,g+1) if 0<=k<self.n and d['groups'][k][:2]==a[:2]])
        x=((100,)*self.m,)*self.n
        self.base=(x,(100*self.n,)*self.m,sum(self.group_loss(g,v) for g,v in enumerate(x)))
        self.points=[]
        self.seen=set()

    def group_loss(self,g,w):
        delta=self.d['delta_millidb']*self.d['max_tick']
        total=0
        for y,v in self.rows[g]:
            r=abs(sum(a*b for a,b in zip(w,v))-y)
            total+=r*r if r<=delta else delta*(2*r-delta)
        return total

    def batch(self,requests):
        d=self.d
        require(type(requests)is list and 1<=len(requests)<=d['batch_cap'],'query batch size')
        offset=len(self.points)
        require(offset+len(requests)<=d['budget'],'query budget')
        for item in requests:
            require(type(item)is list and len(item)==3,'query record')
            pid,change=item[:2]
            require(type(pid)is int and -1<=pid<offset,'future or invalid parent')
            base,prev,score=self.base if pid==-1 else self.points[pid]
            require(type(change)is list and len(change)<=self.n,'invalid patch list')
            x=list(base)
            totals=list(prev)
            last=-1
            for row in change:
                require(type(row)is list and len(row)==self.m+1,'patch dimension')
                g=row[0]
                require(type(g)is int and last<g<self.n,'query group order')
                last=g
                w=tuple(continuous(v) for v in row[1:])
                require(all(0<=a<=d['max_tick'] for a in w)and sum(w)==d['max_tick'],'query simplex')
                require(w!=base[g],'redundant patch')
                totals=[a+b-c for a,b,c in zip(totals,w,base[g])]
                score+=self.group_loss(g,w)-self.group_loss(g,base[g])
                x[g]=w
            require(max(totals)<=d['specialist_cap'],'query specialist cap')
            for row in change:
                g=row[0]
                for k in self.edges[g]:
                    require(all(abs(a-b)<=d['ramp'] for a,b in zip(x[g],x[k])),'query adjacent frequency')
            key=tuple(x)
            require(key not in self.seen,'repeated query')
            self.seen.add(key)
            require(continuous(item[2])==score,'oracle response mismatch')
            self.points.append((key,tuple(totals),score))


def evaluate(d,x,batches):
    require(type(x) is list and len(x) == size(d), "Decision vector length")
    x = [continuous(v) for v in x]
    require(all(0 <= v <= d["max_tick"] for v in x), "Continuous decision range")
    value, _ = verify_schedule(d, x, batches)
    return value



def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    packet = json.loads(solution.read_bytes(), parse_float=Fraction)
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0537-AIRFOIL-FREQUENCY-GATED-ENSEMBLE-v2') != 'P0537-AIRFOIL-FREQUENCY-GATED-ENSEMBLE-v2':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, list) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions, packet["batches"])
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (MissingObservations, OSError) as exc:
        return {"passed": None, "category": "missing_empirical_data", "reason": str(exc)[:300]}
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "Query history, score replay and allocation constraints",
            "optimality_checked": False, "value": score}
