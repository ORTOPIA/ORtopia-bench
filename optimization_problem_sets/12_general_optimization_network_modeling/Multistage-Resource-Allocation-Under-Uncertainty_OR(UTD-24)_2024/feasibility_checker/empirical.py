"""I015: verify the common opening allocation and anonymous decisions on every ride."""
import base64
import hashlib
import json
import os
from pathlib import Path
from struct import Struct

# Digest of ordered binary SHA-256 digests of the three source tables per day.
SOURCE = "3430a2cb43af9bb50f0911883ecfe1318ee0077f1124bcf6576454cbe135c22b"
EVENT = Struct("<qQIIIB")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def observations(root, days):
    h = hashlib.sha256()
    tables = {}
    for day in days:
        paths = [root/(day+"."+s) for s in ("opening.tsv","opening-docks.tsv","events")]
        data = [p.read_bytes() for p in paths]
        for b in data:
            h.update(hashlib.sha256(b).digest())
        tables[day] = (data[0], data[1], paths[2], hashlib.sha256(data[2]).digest())
    if h.hexdigest() != SOURCE:
        raise FileNotFoundError("The empirical source tables do not match I015")
    return tables


def opening(stocks, docks, changes):
    available = dict(tuple(map(int,row.split())) for row in docks.splitlines()[1:])
    state = {0:[0,0,0]}
    for line in stocks.splitlines()[1:]:
        station, a, b, capacity = map(int, line.split())
        x, y = changes.get(station, (0,0))
        require(a+x >= 0 and b+y >= 0 and x+y <= min(available[station],capacity-a-b),
                "Opening action violates observed stock or dock capacity")
        state[station] = [a+x, b+y, capacity]
    require(changes.keys() <= state.keys(), "Allocation outside the common station footprint")
    return state


def replay(data, bits, state, info, signatures):
    n = info["events"]
    require(len(data)==EVENT.size*n and len(bits)==(n+7)//8, "Wrong event or decision count")
    require(n%8==0 or bits[-1] >> (n%8)==0, "Nonzero padding")
    transit = info["initial_in_transit"]
    fleet = transit + sum(a+b for a,b,_ in state.values())
    denied = held = 0
    # A departure ticket only releases its outcome to a strictly later return.
    # All events at one timestamp and station use the same pre-batch inventory.
    live = {}
    batches = {}
    current = None
    for i in range(n+1):
        if i < n:
            time, ticket, station, effective, _, flags = EVENT.unpack_from(data, i*EVENT.size)
        if i == n or current != time:
            for site, (eff, counts, takes) in batches.items():
                stock = state[site]
                room = max(0,eff-stock[0]-stock[1])
                for j in (0,1,2,3):
                    count = counts[j]
                    if not count:
                        continue
                    resource = room if j>=2 else stock[j]
                    chosen = takes[j]
                    require(chosen <= resource, "Insufficient pre-batch bikes or serviceable docks")
                    require(chosen in (0,count), "Different actions for indistinguishable requests")
                    key = (j, count, resource)
                    require(signatures.setdefault(key,chosen)==chosen, "Inconsistent anonymous policy")
                    if j>=2:
                        room -= chosen
                stock[0] += takes[2]-takes[0]
                stock[1] += takes[3]-takes[1]
                require(stock[0]+stock[1]<=stock[2], "Nominal station capacity exceeded")
            batches.clear()
            if i == n:
                break
            current = time
        action = (bits[i//8] >> (i%8)) & 1
        kind = (flags >> 1)&1
        eligible = True
        if flags & 1:
            if not flags & 8:
                eligible = live.pop(ticket)
            require(eligible or not action, "Docked return without an admitted rental")
            transit -= eligible
            held += eligible - action
            kind += 2
        else:
            if not flags & 16:
                live[ticket] = action
            denied += 1-action
            transit += action
        require(not action or flags & 4, "Action at a closed gate")
        if eligible and flags & 4:
            if station not in batches:
                batches[station] = (effective, [0]*4, [0]*4)
            eff, counts, takes = batches[station]
            require(eff==effective, "Inconsistent simultaneous dock observations")
            counts[kind] += 1
            takes[kind] += action
    require(not live and transit >= 0 and fleet==transit+held+sum(a+b for a,b,_ in state.values()),
            "Final ticket or fleet mismatch")
    return denied+held


def check(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    header = json.loads(instance.read_bytes())
    try:
        p = json.loads(solution.read_bytes())
        require(p.get("instance_id","I015")=="I015","Wrong case")
        d = p["decisions"]
        require(type(d)==dict and set(d)=={"allocation","actions"} and type(d["allocation"])==list,
                "Expected signed allocation rows and packed daily actions")
        changes = {}
        for row in d["allocation"]:
            require(type(row)==list and len(row)==3 and all(type(x)==int for x in row), "Noninteger allocation")
            s,a,b = row
            require(s>0 and s not in changes,"Invalid or repeated station")
            changes[s] = (a,b)
        require(all(sum(v[i] for v in changes.values())==0 for i in (0,1)), "Fleet imbalance by vehicle class")
        budget = header["shared_opening_allocation_rules"]["max_total_positive_allocations"]
        require(sum(max(0,x) for v in changes.values() for x in v)<=budget, "Transfer budget exceeded")
        days = sorted(header["days"])
        require(type(d["actions"])==dict and sorted(d["actions"])==days, "Incomplete scenario set")
        root = os.environ.get("ORTOPIA_EMPIRICAL_DIR")
        if not root:
            raise FileNotFoundError("Supply I015 opening and event tables with --empirical-dir")
        tables = observations(Path(root), days)
        signatures = {}
        loss = 0
        for day in days:
            stocks,docks,path,digest = tables[day]
            state = opening(stocks,docks,changes)
            bits = base64.b64decode(d["actions"][day],validate=True)
            data = path.read_bytes()
            if hashlib.sha256(data).digest()!=digest:
                raise FileNotFoundError("Empirical event table changed during verification")
            loss += replay(data,bits,state,header["days"][day],signatures)
        return dict(passed=True, category="verified", value=loss/len(days), sum_loss=loss, days=len(days),
                    scope="common allocation and deterministic anonymous group policy on all I015 events",
                    optimality_checked=False)
    except (TypeError, ValueError, KeyError, IndexError) as exc:
        return dict(passed=False, category="invalid_decisions", reason=str(exc))

