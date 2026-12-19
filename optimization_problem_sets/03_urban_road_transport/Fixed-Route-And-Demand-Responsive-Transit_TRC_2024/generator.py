"""Input-only generator. Seeded independently of the solver and output files."""
import random


def _input_template(index):
    """Return a new copy of the model inputs for this draw."""
    import base64
    import json
    import lzma
    return json.loads(lzma.decompress(base64.b85decode(_INPUTS[index])))


def build(base,n,r):
    d=_input_template(1)
    m=d["completed_model"];m["max_formation"]=8; m["depot_capacity"]=[25]*m["stations"]
    if n >= 180:
        # Extend the reference's five-minute frequency over one service day
        # and the same station-to-station dynamics along a longer corridor.
        trains=n//2;stations=20;spacing=5
        d["trains"]=[dict(id=i,s_iu=2,iota_i1=spacing*i) for i in range(trains)]
        d["stations"]=[dict(id=i) for i in range(stations)]
        m.update(stations=stations,baseline_arrivals=[1+spacing*i for i in range(trains)],
                 train_order_ids=list(range(trains)),dwells=[2]*trains,shift_bounds=[[0,5] for _ in range(trains)],
                 initial_units=[3]*stations,depot_capacity=[25]*stations,indexed_arrivals=True)

    for s in m["scenarios"]:
        last = m["stations"]-1
        origins = [0,1] + [r.randrange(last) for _ in range(n-2)]
        r.shuffle(origins)
        s["passengers"]=[]
        for i,u in enumerate(origins):
            latest=m["baseline_arrivals"][-1]+u*(m["running_time"]+min(m["dwells"]))
            s["passengers"].append(dict(id=i,origin=u,destination=r.randint(u+1,last),
                 arrival=r.randint(0,latest),size=r.randint(1,5)))
    return d

def generate(seed, scale="large"):
    return build(None,dict(small=8,medium=20,large=200)[scale],random.Random(seed)),{}

# Input parameters only, stored as LZMA-compressed UTF-8 JSON.
_INPUTS = {
    1: (
        b"{Wp48S^xk9=GL@E0stWa761SMbT8$j-~zn?TU`J>h>C|}ftFiJS0hpbyW~~0H34rysrM+#T&x+5xTxVSFb>$X2~&7T7`W}wNF@#@"
        b"ouP-w#rX?-Eq8g0<}$OTsgm5deK5k<cA6VWdcS)G2n8-k4Tpqa-ski1ap&|fB@U0ISEgRK06j-2|CN*X^=b>9kIE1yTDGU*X$gmD"
        b"26jpk0mkG)d5B3%L$MUTfZ8W?n_1*-)+_!Buc3la#`FJ5c|2`TyQo?3k~hzX^nD3oN{~{eot7i$V2M|oiJ%R6UaE9;ixQAhoht@8"
        b"+y5Bd_4I-&GyG&;PqULP6S9p)nKLjg_(>$l=lpbYlb55L0G=7d$W(7GWHD8Y7G<OB45@DKt70kPmIcM0W&1vp0Lx!e@H%+KEN@f9"
        b"d(E%kh~-p1`LR?E`IN0X+#V`hax@yyP?OLx$$t#VtOhS%P3bViU*Tq#kuMrbuHt8%q2>8UH&y@uR_x@RBvw#400H*`z6AgPUR7jD"
        b"vBYQl0ssI200dcD"
    ),
}


PROBLEM = "P0123"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
