"""Two fixed demand environments, finite observation epochs, integer inventory, pure policies."""
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
from math import floor

ROOT=Path(__file__).resolve().parents[2]
PRICES=(6,10,0)  # 0 is a program index value for shutoff; no zero price is offered.
TARGET={"small":100,"medium":10000,"large":1000000}

def read(p):
    return json.loads(Path(p).read_text(encoding="utf-8"))

def write(p,obj):
    path=Path(p)
    path.parent.mkdir(parents=True,exist_ok=True)
    from tempfile import NamedTemporaryFile
    with NamedTemporaryFile("w",encoding="utf-8",newline="\n",dir=path.parent,delete=False) as tmp:
        json.dump(obj,tmp,ensure_ascii=False,allow_nan=False,indent=2)
        tmp.write("\n")
    Path(tmp.name).replace(path)

def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def history_count(stock,batches):
    @lru_cache(None)
    def count(t,x):
        if not x or t==len(batches):
            return 0
        # Three actions admit no arrival. Each ordinary action also admits a positive order.
        return 1+3*count(t+1,x)+2*count(t+1,max(0,x-batches[t]))
    return count(0,stock)

def instance(src,seed=20260727):
    p=src["parameters"]; x=p["initial_inventory"]; size=src["size"]; ident=src["instance_id"]
    curves=[src["construction"][k] for k in ("hard_curve","second_curve")]
    if any(c["A"]-c["B"]*z<=0 for c in curves for z in PRICES[:2]):
        raise ValueError("Both ordinary observation outcomes must be possible.")
    ordinal=int(ident[-2:])
    for H in range(2,20):
        # Unequal appointment intervals share a fixed total duration.
        w=[10*H+(17*j+3*j*j+(ordinal+seed-20260727)*j)%(3*H+1) for j in range(H)]
        delta=[F(i,sum(w))*F(str(p["selling_horizon"])) for i in w]
        # Every period preserves the original arrival mean before stock truncation.
        # A positive order contains B actual product units, bounded by remaining stock on sale.
        batches=[1+floor(F(str(p["demand_rate_bound"]))*dt) for dt in delta]
        nodes=history_count(x,tuple(batches))
        if nodes+2>TARGET[size] and 3*nodes+1>TARGET[size]:
            break
    else: raise ValueError("Tier not attained")
    benchmarks=[]
    for c in curves:
        A,B=F(c["A"]),F(c["B"]); a,b=F(p["price_lower"]),F(p["price_upper"]); T=F(str(p["selling_horizon"]))
        cand=[a,b]+[v for v in (A/(2*B),(A-x/T)/B) if a<=v<=b]
        benchmarks.append(str(max(price*min(F(x),T*(A-B*price)) for price in cand)))
    return {"instance_id":ident,"size":size,"calendar_seed":seed,"original_parameters":p,"ordinary_prices":[6,10],
            "shutoff_price":p["shutoff_price"],"demand_curves":curves,"benchmark_original_eq5":benchmarks,
            "epoch_durations":[str(v) for v in delta],"order_batch_units":batches,
            "size_count":{"reachable_nonterminal_histories":nodes,"binary_decisions":3*nodes,
                "continuous_variables":1,"variables":3*nodes+1,"policy_flow_equalities":nodes,
                "worst_curve_rows":2,"structural_rows":nodes+2}}

def data(d):
    p=d["original_parameters"]
    if d["ordinary_prices"]!=list(PRICES[:2]) or p["shutoff_price"]!=d["shutoff_price"]:
        raise ValueError("Inconsistent finite price actions")
    if not 0<p["price_lower"]<=PRICES[0]<PRICES[1]<=p["price_upper"]:
        raise ValueError("Ordinary prices outside source domain")
    if len(d["demand_curves"])!=2 or d["demand_curves"][0]==d["demand_curves"][1]:
        raise ValueError("Two distinct fixed demand laws required")
    durations=list(map(F,d["epoch_durations"]));T=F(str(p["selling_horizon"]));x=p["initial_inventory"]
    if not durations or min(durations)<=0 or sum(durations)!=T or type(x) is not int or x<1:
        raise ValueError("Incorrect time or stock domain")
    batches=d["order_batch_units"]
    if batches!=[1+floor(F(str(p["demand_rate_bound"]))*dt) for dt in durations]:
        raise ValueError("Batch sizes do not match the time discretization")
    # The reference prices are optima of the source's full-information fluid
    # benchmark on each curve. Check independently of stored benchmark values.
    from pricing_support.independent import _curve
    benchmarks=[_curve(p,c)[1] for c in d["demand_curves"]]
    if benchmarks!=list(map(F,d["benchmark_original_eq5"])):
        raise ValueError("Incorrect original-model fluid benchmark")
    prob=[[[F(c["A"]-c["B"]*price)*F(s)/B if price else F(0) for price in PRICES]
           for s,B in zip(d["epoch_durations"],batches)] for c in d["demand_curves"]]
    assert all(0<q<1 for theta in prob for row in theta for q in row[:2])
    return x,batches,prob,benchmarks

def evaluate(policy,d):
    x,B,P,J=data(d)
    def val(node,t,k):
        if not k or t==len(B): return (F(0),F(0))
        a=node[0]; sold=min(k,B[t]); no=val(node[1],t+1,k)
        yes=val(node[2],t+1,k-sold) if a<2 else (F(0),F(0))
        return tuple((1-P[i][t][a])*no[i]+P[i][t][a]*(PRICES[a]*sold+yes[i]) for i in (0,1))
    rev=val(policy,0,x)
    return rev,[rev[i]/J[i] for i in (0,1)]

def quote(policy,signal_history,instance):
    """Return the quote before the next epoch, using only earlier observed sales."""
    x,B,_,_=data(instance); node=policy
    for t,sale in enumerate(signal_history):
        if t>=len(B) or not x: raise ValueError("No further decision")
        allowed=(0,min(x,B[t])) if node[0]<2 else (0,)
        if sale not in allowed: raise ValueError("Impossible sale observation")
        node=node[1+int(sale>0)];x-=sale
    if node is None: return None
    return PRICES[node[0]] if node[0]<2 else instance["shutoff_price"]


def registered_directory(size, identifier):
    sizes = {"small": 3, "medium": 4, "large": 3}
    cases = {f"{size}_{i:02d}": i for i in range(1, sizes[size] + 1)}
    return ROOT / "data_instances" / size / f"I{cases[identifier]:03d}"
