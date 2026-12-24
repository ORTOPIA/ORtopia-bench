import base64
import io
import json
import os
import sys
import time
import numpy as np
import gurobipy as gp


def load_instance(inst_path):
    with open(inst_path, "r") as f:
        inst = json.load(f)
    data_path = os.path.join(os.path.dirname(os.path.abspath(inst_path)), inst["data_file"])
    d = np.load(data_path, allow_pickle=False)
    data = {k: d[k] for k in d.files}
    return inst, data


def place_cranes_strictly(C, P, assigned_gp):
    """Given dict {g: pos_1based} for working cranes (feasible), place all C cranes strictly increasing in 1..P."""
    cpos = [0] * C
    items = sorted(assigned_gp.items())
    prev_g = -1
    prev_p = 0
    for g, p in items:
        cpos[g] = p
        for gg in range(prev_g + 1, g):
            cpos[gg] = prev_p + (gg - prev_g)
        prev_g = g
        prev_p = p
    for gg in range(prev_g + 1, C):
        cpos[gg] = prev_p + (gg - prev_g)
    return cpos


def verify_solution(inst, data, sol, verbose=False):
    """100% faithful verifier of ALL constraints in problem.md."""
    N = inst["ships"]
    P = inst["sections"]
    T = inst["slots"]
    C = inst["cranes"]
    I = inst["workers"]
    U = float(inst["max_trucks"])
    truck_rate = float(inst["truck_rate"])
    max_flow = float(inst["max_flow"])

    H = data["length"]
    W = data["work"]
    R = data["release"]
    E = data["efficiency"]
    A = data["staff_available"]
    B = data["crane_limit"]
    O = data["truck_supply"]

    berth = np.asarray(sol["berth"], dtype=np.float64)
    start = np.asarray(sol["start"], dtype=np.float64)
    finish = np.asarray(sol["finish"], dtype=np.float64)
    crane_pos = np.asarray(sol["crane_position"], dtype=np.float64)
    trucks = np.asarray(sol["trucks"], dtype=np.float64)
    rate = np.asarray(sol["rate"], dtype=np.float64)
    wc = np.asarray(sol["work_crane"], dtype=np.int64)
    wb = np.asarray(sol["work_bay"], dtype=np.int64)
    ws = np.asarray(sol["work_slot"], dtype=np.int64)
    wi = np.asarray(sol["worker"], dtype=np.int64)
    wgc = np.asarray(sol["worker_crane"], dtype=np.int64)
    wgs = np.asarray(sol["worker_slot"], dtype=np.int64)

    tol = 1e-6
    errors = []

    if berth.shape != (N,) or start.shape != (N,) or finish.shape != (N,):
        return False, float("inf"), ["Bad ship array shapes"]
    if crane_pos.shape != (C, T) or trucks.shape != (C, T) or rate.shape != (C, T):
        return False, float("inf"), ["Bad crane array shapes"]

    b_int = np.rint(berth).astype(int)
    t_int = np.rint(start).astype(int)
    c_int = np.rint(finish).astype(int)
    if np.max(np.abs(berth - b_int)) > tol or np.max(np.abs(start - t_int)) > tol or np.max(np.abs(finish - c_int)) > tol:
        errors.append("Non-integer ship schedule")

    for k in range(N):
        if not (1 <= b_int[k] <= P - int(H[k])):
            errors.append(f"Ship {k} berth {b_int[k]} out of [1, {P - int(H[k])}]")
        if not (int(R[k]) <= t_int[k] <= T):
            errors.append(f"Ship {k} start {t_int[k]} out of [{R[k]}, {T}]")
        if not (t_int[k] + 1 <= c_int[k] <= T + 1):
            errors.append(f"Ship {k} finish {c_int[k]} out of [{t_int[k]+1}, {T+1}]")

    if errors:
        return False, float("inf"), errors

    # Pairwise space-time non-overlap (with 1 idle slot in time)
    for k in range(N):
        bk0, bk1 = b_int[k], b_int[k] + int(H[k])
        tk, ck1 = t_int[k], c_int[k] + 1
        for l in range(k + 1, N):
            if not (bk1 <= b_int[l] or b_int[l] + int(H[l]) <= bk0 or ck1 <= t_int[l] or c_int[l] + 1 <= tk):
                errors.append(f"Overlap ships {k} and {l}")
                break
        if errors:
            return False, float("inf"), errors

    cp_int = np.rint(crane_pos).astype(int)
    if np.max(np.abs(crane_pos - cp_int)) > tol or np.any(cp_int < 1) or np.any(cp_int > P):
        errors.append("Invalid crane_position")
    for g in range(C - 1):
        if np.any(cp_int[g] >= cp_int[g + 1]):
            errors.append(f"Crane order violated between {g} and {g+1}")

    Q_work_bay = np.full((C, T), -1, dtype=int)
    Q_count_seg = np.zeros((P, T), dtype=int)
    for idx in range(len(wc)):
        g, p0, j0 = int(wc[idx]), int(wb[idx]), int(ws[idx])
        if not (0 <= g < C and 0 <= p0 < P and 0 <= j0 < T):
            errors.append(f"Work triple out of range: {(g, p0, j0)}")
            continue
        if Q_work_bay[g, j0] != -1:
            errors.append(f"Duplicate work for crane {g} slot {j0}")
        Q_work_bay[g, j0] = p0
        Q_count_seg[p0, j0] += 1
        if cp_int[g, j0] != p0 + 1:
            errors.append(f"Work bay {p0} != crane_pos {cp_int[g, j0]}-1")
        if B[g, j0] < 1:
            errors.append(f"Crane {g} working in slot {j0} with B=0")
    if np.any(Q_count_seg > 1):
        errors.append("Multiple cranes on same segment/slot")

    worker_used = np.zeros((I, T), dtype=int)
    crane_w_cnt = np.zeros((C, T), dtype=int)
    crane_w_eff = np.zeros((C, T), dtype=float)
    for idx in range(len(wi)):
        i_id, g, j0 = int(wi[idx]), int(wgc[idx]), int(wgs[idx])
        if not (0 <= i_id < I and 0 <= g < C and 0 <= j0 < T):
            errors.append(f"Worker triple out of range")
            continue
        worker_used[i_id, j0] += 1
        crane_w_cnt[g, j0] += 1
        crane_w_eff[g, j0] += float(E[i_id])
        if A[i_id, j0] == 0:
            errors.append(f"Unavailable worker {i_id} in slot {j0}")
        if Q_work_bay[g, j0] == -1:
            errors.append(f"Worker {i_id} on idle crane {g} slot {j0}")
    if np.any(worker_used > 1):
        errors.append("Worker double-assigned")
    for g in range(C):
        for j0 in range(T):
            if Q_work_bay[g, j0] != -1:
                if crane_w_cnt[g, j0] < 1 or crane_w_cnt[g, j0] > B[g, j0]:
                    errors.append(f"Bad worker count crane {g} slot {j0}")
            elif crane_w_cnt[g, j0] != 0:
                errors.append(f"Idle crane {g} slot {j0} has workers")

    if np.any(trucks < -tol) or np.any(rate < -tol):
        errors.append("Negative trucks or rate")
    for j0 in range(T):
        if trucks[:, j0].sum() > float(O[j0]) + tol:
            errors.append(f"Truck supply exceeded slot {j0}")
        for g in range(C):
            if Q_work_bay[g, j0] != -1:
                if not (1.0 - tol <= trucks[g, j0] <= U + tol):
                    errors.append(f"Trucks out of [1, U] crane {g} slot {j0}")
                if rate[g, j0] > crane_w_eff[g, j0] + tol:
                    errors.append(f"Rate > worker eff crane {g} slot {j0}")
                if rate[g, j0] > truck_rate * trucks[g, j0] + tol:
                    errors.append(f"Rate > truck cap crane {g} slot {j0}")
                if rate[g, j0] > max_flow + tol:
                    errors.append(f"Rate > max_flow crane {g} slot {j0}")
            else:
                if abs(trucks[g, j0]) > tol or abs(rate[g, j0]) > tol:
                    errors.append(f"Idle crane {g} slot {j0} has nonzero trucks/rate")

    if errors:
        return False, float("inf"), errors

    lam_sum = np.zeros((P, T), dtype=float)
    for g in range(C):
        for j0 in range(T):
            p0 = Q_work_bay[g, j0]
            if p0 != -1:
                lam_sum[p0, j0] += rate[g, j0]

    delta_sum = np.zeros((P, T), dtype=float)
    for k in range(N):
        b0 = b_int[k] - 1
        t0 = t_int[k] - 1
        c0 = c_int[k] - 1
        for q in range(int(H[k])):
            p0 = b0 + q
            gamma_kp = float(W[k, q])
            rem_w = gamma_kp
            tot_cred = 0.0
            for j0 in range(T):
                delta_sum[p0, j0] += rem_w
                if rem_w < -tol:
                    errors.append(f"Negative delta {rem_w} ship {k} bay {q} slot {j0}")
                if t0 <= j0 < c0:
                    mu = lam_sum[p0, j0]
                    tot_cred += mu
                    rem_w -= mu
            if tot_cred < gamma_kp - tol:
                errors.append(f"Underworked ship {k} bay {q}: {tot_cred} < {gamma_kp}")

    if np.max(Q_count_seg - delta_sum) > tol:
        errors.append("Q_count > delta_sum")

    obj = float(np.sum(finish))
    if verbose:
        print(f"[VERIFY] obj={obj:.1f}, errors={len(errors)}", flush=True)
        for e in errors[:5]:
            print("  ERR:", e, flush=True)
    return len(errors) == 0, obj, errors


def build_sol_from_slot_work(inst, berth, start, finish, slot_work):
    C, P, T = inst["cranes"], inst["sections"], inst["slots"]
    crane_pos = np.zeros((C, T), dtype=np.float64)
    trucks = np.zeros((C, T), dtype=np.float64)
    rate = np.zeros((C, T), dtype=np.float64)
    wc, wb, ws, wi, wgc, wgs = [], [], [], [], [], []
    for j0 in range(T):
        assigned = {g: p0 + 1 for g, (p0, _, _, _) in slot_work[j0].items()}
        cpos = place_cranes_strictly(C, P, assigned)
        for g in range(C):
            crane_pos[g, j0] = float(cpos[g])
        for g, (p0, rv, tv, wlist) in slot_work[j0].items():
            rate[g, j0] = float(rv)
            trucks[g, j0] = float(tv)
            wc.append(g)
            wb.append(p0)
            ws.append(j0)
            for i_id in wlist:
                wi.append(i_id)
                wgc.append(g)
                wgs.append(j0)
    return {
        "berth": berth.astype(np.float64),
        "start": start.astype(np.float64),
        "finish": finish.astype(np.float64),
        "crane_position": crane_pos,
        "trucks": trucks,
        "rate": rate,
        "work_crane": np.array(wc, dtype=np.int64),
        "work_bay": np.array(wb, dtype=np.int64),
        "work_slot": np.array(ws, dtype=np.int64),
        "worker": np.array(wi, dtype=np.int64),
        "worker_crane": np.array(wgc, dtype=np.int64),
        "worker_slot": np.array(wgs, dtype=np.int64),
        "integer_error": np.array([0.0], dtype=np.float64),
    }


def extract_slot_work(inst, sol):
    T = inst["slots"]
    slot_work = [{} for _ in range(T)]
    w_by_gs = {}
    for i_id, g, j0 in zip(sol["worker"], sol["worker_crane"], sol["worker_slot"]):
        w_by_gs.setdefault((int(g), int(j0)), []).append(int(i_id))
    for g, p0, j0 in zip(sol["work_crane"], sol["work_bay"], sol["work_slot"]):
        g, p0, j0 = int(g), int(p0), int(j0)
        slot_work[j0][g] = (p0, float(sol["rate"][g, j0]), float(sol["trucks"][g, j0]), w_by_gs.get((g, j0), []))
    return slot_work


def tighten_starts(inst, data, berth, start, finish, slot_work):
    """Tighten start[k] to the first slot where ship k actually receives work (always >= R[k])."""
    N, H, R = inst["ships"], data["length"], data["release"]
    new_start = start.copy()
    for k in range(N):
        b0 = int(berth[k]) - 1
        t0 = int(start[k]) - 1
        c0 = int(finish[k]) - 1
        first_j = None
        for j0 in range(t0, c0):
            for g, (p0, rv, tv, wlist) in slot_work[j0].items():
                if b0 <= p0 < b0 + int(H[k]) and rv > 1e-7:
                    first_j = j0
                    break
            if first_j is not None:
                break
        if first_j is not None and first_j + 1 >= int(R[k]):
            new_start[k] = first_j + 1
    return new_start


def solve_slot_mip_forward(
    inst,
    data,
    e_levels,
    e_workers_by_slot,
    bonus=100.0,
    bonus_next=20.0,
    alpha=25.0,
    power=1.0,
    bn_boost=0.5,
    berth_mode="center",
    ship_mult=None,
    timelimit=0.30,
    init_state=None,
    start_j0=0,
    deadline=None,
):
    """Exact per-slot Gurobi MIP forward scheduler (supports suffix re-solve from start_j0)."""
    N, P, T, C, I = inst["ships"], inst["sections"], inst["slots"], inst["cranes"], inst["workers"]
    U, truck_rate = float(inst["max_trucks"]), float(inst["truck_rate"])
    H, W, R, E, B, O = data["length"], data["work"], data["release"], data["efficiency"], data["crane_limit"], data["truck_supply"]

    if ship_mult is None:
        ship_mult = np.ones(N, dtype=np.float64)

    if init_state is None:
        rem = W.astype(np.float64).copy()
        berth = np.zeros(N, dtype=int)
        start = np.zeros(N, dtype=int)
        finish = np.zeros(N, dtype=int)
        seg_free_from = np.zeros(P, dtype=int)
        seg_owner = np.full(P, -1, dtype=int)
        slot_work = [{} for _ in range(T)]
    else:
        rem, berth, start, finish, seg_free_from, seg_owner, slot_work = (
            init_state["rem"].copy(),
            init_state["berth"].copy(),
            init_state["start"].copy(),
            init_state["finish"].copy(),
            init_state["seg_free_from"].copy(),
            init_state["seg_owner"].copy(),
            [dict(d) for d in init_state["slot_work"]],
        )
        for j0 in range(start_j0, T):
            slot_work[j0] = {}

    for j0 in range(start_j0, T):
        if deadline is not None and time.time() > deadline:
            return None
        slot = j0 + 1
        cands = [k for k in range(N) if int(R[k]) <= slot and finish[k] == 0]
        if not cands:
            continue

        cands.sort(key=lambda k: (rem[k, :int(H[k])].sum() / ship_mult[k], int(H[k]), k))
        for k in cands:
            if berth[k] == 0:
                hk = int(H[k])
                best_b0, best_sc = -1, 1e18
                for b0 in range(0, P - hk):
                    ok = True
                    for q in range(hk):
                        if seg_owner[b0 + q] != -1 or seg_free_from[b0 + q] > j0:
                            ok = False
                            break
                    if not ok:
                        continue
                    center = b0 + 0.5 * hk
                    if berth_mode == "center":
                        sc = abs(center - 24.5)
                    elif berth_mode == "spread":
                        occ = [p for p in range(P) if seg_owner[p] != -1]
                        if not occ:
                            sc = abs(center - 24.5)
                        else:
                            min_d = min(abs(center - p) for p in occ)
                            sc = -min_d + 0.05 * abs(center - 24.5)
                    elif berth_mode == "left_small":
                        # Small ships near center, large ships slightly wider
                        target = 24.5 if hk <= 2 else (14.0 if k % 2 == 0 else 35.0)
                        sc = abs(center - target)
                    else:
                        sc = abs(center - 24.5)
                    if b0 < 6 or b0 + hk - 1 > 42:
                        sc += 100.0
                    if sc < best_sc:
                        best_sc, best_b0 = sc, b0
                if best_b0 != -1:
                    berth[k] = best_b0 + 1
                    start[k] = slot
                    for q in range(hk):
                        seg_owner[best_b0 + q] = k

        active_ships = [k for k in cands if berth[k] > 0]
        bays = []
        ship_bays = {}
        for k in active_ships:
            for q in range(int(H[k])):
                if rem[k, q] >= 1.0 - 1e-7:
                    b_idx = len(bays)
                    bays.append((k, q, berth[k] + q, float(rem[k, q])))
                    ship_bays.setdefault(k, []).append(b_idx)
        M = len(bays)
        avail_c = [g for g in range(C) if B[g, j0] > 0]
        if M == 0 or not avail_c or O[j0] < 1:
            continue

        m = gp.Model()
        m.setParam("OutputFlag", 0)
        m.setParam("Threads", 2)
        m.setParam("MIPGap", 5e-4)
        m.setParam("FeasibilityTol", 1e-8)
        m.setParam("IntFeasTol", 1e-8)
        m.setParam("TimeLimit", timelimit)

        valid_gb = [(g, b) for g in avail_c for b in range(M) if g + 1 <= bays[b][2] <= P - (C - 1 - g)]
        y = m.addVars(valid_gb, vtype=gp.GRB.BINARY)
        z = m.addVars(valid_gb, lb=0.0, ub=10.5)
        qg = m.addVars(avail_c, vtype=gp.GRB.BINARY)
        ceg = m.addVars(len(e_levels), avail_c, vtype=gp.GRB.INTEGER)
        w = m.addVars(avail_c, lb=0.0, ub=U)
        th = m.addVars(avail_c, lb=0.0, ub=10.5)
        pg = m.addVars(C, lb=1.0, ub=float(P))
        do_b = m.addVars(M, lb=0.0)
        fin_b = m.addVars(M, vtype=gp.GRB.BINARY)

        for g in range(C - 1):
            m.addConstr(pg[g + 1] - pg[g] >= 1.0)
        for g in avail_c:
            g_bays = [b for (gg, b) in valid_gb if gg == g]
            m.addConstr(gp.quicksum(y[g, b] for b in g_bays) == qg[g])
            expr = gp.quicksum(bays[b][2] * y[g, b] for b in g_bays)
            m.addConstr(pg[g] >= expr + 1.0 * (1 - qg[g]))
            m.addConstr(pg[g] <= expr + float(P) * (1 - qg[g]))
            m.addConstr(gp.quicksum(ceg[e_idx, g] for e_idx in range(len(e_levels))) <= int(B[g, j0]) * qg[g])
            m.addConstr(gp.quicksum(ceg[e_idx, g] for e_idx in range(len(e_levels))) >= qg[g])
            m.addConstr(w[g] >= qg[g])
            m.addConstr(w[g] <= U * qg[g])
            m.addConstr(th[g] <= gp.quicksum(e_levels[e_idx] * ceg[e_idx, g] for e_idx in range(len(e_levels))))
            m.addConstr(th[g] <= truck_rate * w[g])
            m.addConstr(gp.quicksum(z[g, b] for b in g_bays) <= th[g])
        for e_idx, ev in enumerate(e_levels):
            m.addConstr(gp.quicksum(ceg[e_idx, g] for g in avail_c) <= len(e_workers_by_slot[j0][ev]))
        m.addConstr(gp.quicksum(w[g] for g in avail_c) <= float(O[j0]) - 1e-5)

        for (g, b) in valid_gb:
            m.addConstr(z[g, b] <= min(10.5, bays[b][3]) * y[g, b])
        for b in range(M):
            rval = bays[b][3]
            m.addConstr(gp.quicksum(y[g, bb] for (g, bb) in valid_gb if bb == b) <= 1)
            m.addConstr(do_b[b] == gp.quicksum(z[g, bb] for (g, bb) in valid_gb if bb == b))
            if j0 < T - 1:
                m.addConstr(do_b[b] <= rval - 1.001 + 1.001 * fin_b[b])
                m.addConstr(do_b[b] >= rval * fin_b[b])
            else:
                m.addConstr(do_b[b] <= rval)
                m.addConstr(do_b[b] >= rval * fin_b[b])

        fin_k = m.addVars(list(ship_bays.keys()), vtype=gp.GRB.BINARY)
        ready_next = {}
        for k, blist in ship_bays.items():
            max_r = max(bays[b][3] for b in blist)
            if max_r > 10.5 + 1e-9 or len(blist) > len(avail_c):
                m.addConstr(fin_k[k] == 0)
            else:
                for b in blist:
                    m.addConstr(fin_k[k] <= fin_b[b])
            if bonus_next > 0 and j0 < T - 1:
                bn_bays = [b for b in blist if bays[b][3] > 10.5 + 1e-9]
                if bn_bays:
                    ready_next[k] = m.addVar(vtype=gp.GRB.BINARY)
                    for b in bn_bays:
                        m.addConstr(do_b[b] >= (bays[b][3] - 10.5) * ready_next[k])

        obj = gp.quicksum((bonus * ship_mult[k]) * fin_k[k] for k in ship_bays)
        if bonus_next > 0 and ready_next:
            obj += gp.quicksum(
                (bonus_next * ship_mult[k] / (1.0 + 0.05 * rem[k, :int(H[k])].sum())) * ready_next[k]
                for k in ready_next
            )
        for b, (k, q, pos, rval) in enumerate(bays):
            tot_rem = rem[k, :int(H[k])].sum()
            wt = (1.0 + alpha / ((tot_rem + 1.0) ** power)) * ship_mult[k]
            if rval > 10.5:
                wt += bn_boost * ship_mult[k]
            obj += wt * do_b[b]
        m.setObjective(obj, gp.GRB.MAXIMIZE)
        m.optimize()

        if m.SolCount == 0:
            return None

        used_e_ptr = {ev: 0 for ev in e_levels}
        for (g, b) in valid_gb:
            if y[g, b].X > 0.5:
                k, q, pos, rval = bays[b]
                wlist = []
                sum_e = 0.0
                for e_idx, ev in enumerate(e_levels):
                    cnt = int(round(ceg[e_idx, g].X))
                    for _ in range(cnt):
                        wlist.append(e_workers_by_slot[j0][ev][used_e_ptr[ev]])
                        used_e_ptr[ev] += 1
                        sum_e += float(ev)
                tw = float(w[g].X)
                tw = max(1.0, min(U, tw))
                done = float(do_b[b].X)
                if fin_b[b].X > 0.5:
                    done = rval
                    # Ensure tw covers rval if within 1e-5
                    if truck_rate * tw < done:
                        tw = min(U, done / truck_rate)
                else:
                    done = min(done, sum_e, truck_rate * tw, rval - 1.0)
                    done = max(0.0, done)
                rem[k, q] -= done
                if rem[k, q] < 1e-6:
                    rem[k, q] = 0.0
                slot_work[j0][g] = (pos - 1, done, tw, wlist)

        for k in active_ships:
            if rem[k, :int(H[k])].sum() <= 1e-6:
                finish[k] = slot + 1
                b0 = berth[k] - 1
                for q in range(int(H[k])):
                    seg_owner[b0 + q] = -1
                    seg_free_from[b0 + q] = j0 + 2

    if np.any(finish == 0):
        return None
    start = tighten_starts(inst, data, berth, start, finish, slot_work)
    return build_sol_from_slot_work(inst, berth, start, finish, slot_work)


def build_state_at_slot(inst, data, sol, j_cut):
    """Build exact simulation state right BEFORE slot j_cut from a verified solution."""
    N, P, T = inst["ships"], inst["sections"], inst["slots"]
    H, W = data["length"], data["work"]
    berth_full = np.rint(sol["berth"]).astype(int)
    start_full = np.rint(sol["start"]).astype(int)
    finish_full = np.rint(sol["finish"]).astype(int)
    slot_work = extract_slot_work(inst, sol)

    rem = W.astype(np.float64).copy()
    berth = np.zeros(N, dtype=int)
    start = np.zeros(N, dtype=int)
    finish = np.zeros(N, dtype=int)
    seg_free_from = np.zeros(P, dtype=int)
    seg_owner = np.full(P, -1, dtype=int)

    for k in range(N):
        t0 = start_full[k] - 1
        c0 = finish_full[k] - 1  # exclusive
        b0 = berth_full[k] - 1
        hk = int(H[k])
        if t0 < j_cut:
            berth[k] = berth_full[k]
            start[k] = start_full[k]
            for j0 in range(t0, min(c0, j_cut)):
                for g, (p0, rv, tv, wlist) in slot_work[j0].items():
                    q = p0 - b0
                    if 0 <= q < hk:
                        rem[k, q] -= rv
            for q in range(hk):
                if rem[k, q] < 1e-6:
                    rem[k, q] = 0.0
            if c0 <= j_cut:
                finish[k] = finish_full[k]
                # Last active slot was c0 - 1; idle slot is c0; free from c0 + 1
                for q in range(hk):
                    seg_free_from[b0 + q] = max(seg_free_from[b0 + q], c0 + 1)
            else:
                for q in range(hk):
                    seg_owner[b0 + q] = k

    return {
        "rem": rem,
        "berth": berth,
        "start": start,
        "finish": finish,
        "seg_free_from": seg_free_from,
        "seg_owner": seg_owner,
        "slot_work": slot_work,
    }


def lns_window_pass(inst, data, e_levels, e_workers_by_slot, sol, max_win=5, stride=2, reverse=False, timelimit=1.5, deadline=None):
    """Exact adaptive multi-slot Gurobi Window LNS pass over a verified feasible solution."""
    N, P, T, C = inst["ships"], inst["sections"], inst["slots"], inst["cranes"]
    U, truck_rate = float(inst["max_trucks"]), float(inst["truck_rate"])
    H, W, R, B, O = data["length"], data["work"], data["release"], data["crane_limit"], data["truck_supply"]

    berth = np.rint(sol["berth"]).astype(int).copy()
    start = np.rint(sol["start"]).astype(int).copy()
    finish = np.rint(sol["finish"]).astype(int).copy()
    slot_work = extract_slot_work(inst, sol)

    def compute_bay_do():
        bay_do = [np.zeros((int(H[k]), T), dtype=np.float64) for k in range(N)]
        for k in range(N):
            b0 = berth[k] - 1
            t0 = start[k] - 1
            c0 = finish[k] - 1
            for j0 in range(t0, c0):
                for g, (p0, rv, tv, wlist) in slot_work[j0].items():
                    q = p0 - b0
                    if 0 <= q < int(H[k]):
                        bay_do[k][q, j0] = rv
        return bay_do

    max_j = int(finish.max()) - 1
    ja_list = list(range(0, max(1, max_j - 1), stride))
    if reverse:
        ja_list.reverse()

    improved_total = 0

    for ja in ja_list:
        if deadline is not None and time.time() > deadline:
            break

        bay_do = compute_bay_do()

        # Adaptively choose largest W_eff <= max_win that fits all worked bays under Gurobi 1920 limit
        chosen_setup = None
        for w_try in range(min(max_win, T - ja), 1, -1):
            jb = ja + w_try - 1
            rem_start = [W[k, :int(H[k])].astype(np.float64) - bay_do[k][:, :ja].sum(axis=1) for k in range(N)]
            rem_end_old = [W[k, :int(H[k])].astype(np.float64) - bay_do[k][:, :jb + 1].sum(axis=1) for k in range(N)]
            for k in range(N):
                rem_start[k] = np.where(rem_start[k] < 1e-6, 0.0, rem_start[k])
                rem_end_old[k] = np.where(rem_end_old[k] < 1e-6, 0.0, rem_end_old[k])

            win_ships = [k for k in range(N) if start[k] - 1 <= jb and finish[k] - 1 > ja and rem_start[k].sum() > 1e-6]
            if not win_ships:
                continue

            ship_lo_j = {}
            ship_hi_j = {}
            for k in win_ships:
                b0, b1 = berth[k], berth[k] + int(H[k]) - 1
                prev_end = -10
                next_start = T + 10
                for l in range(N):
                    if l == k:
                        continue
                    l0, l1 = berth[l], berth[l] + int(H[l]) - 1
                    if not (b1 < l0 or l1 < b0):
                        if finish[l] <= start[k]:
                            prev_end = max(prev_end, finish[l])
                        elif start[l] >= finish[k]:
                            next_start = min(next_start, start[l])
                lo_j = max(ja, int(R[k]) - 1, prev_end if prev_end > 0 else 0)
                if bay_do[k][:, :ja].sum() > 1e-6:
                    lo_j = ja
                hi_j = min(jb, (next_start - 3) if next_start <= T else jb)
                if finish[k] - 1 > jb:
                    hi_j = min(hi_j, jb)
                ship_lo_j[k] = lo_j
                ship_hi_j[k] = hi_j

            # Sort: ships worked in [ja, jb] MUST be included
            worked_flags = {k: (bay_do[k][:, ja:jb + 1].sum() > 1e-6) for k in win_ships}
            win_ships.sort(key=lambda k: (0 if worked_flags[k] else 1, rem_start[k].sum()))

            bays = []
            ship_bays = {}
            fit_ok = True
            for k in win_ships:
                if ship_lo_j[k] > ship_hi_j[k]:
                    if worked_flags[k]:
                        fit_ok = False
                        break
                    continue
                kb = []
                for q in range(int(H[k])):
                    if rem_start[k][q] >= 1.0 - 1e-6:
                        kb.append((k, q, berth[k] + q, float(rem_start[k][q]), float(rem_end_old[k][q])))
                if not kb:
                    continue
                new_M = len(bays) + len(kb)
                est_vars = w_try * (2 * C * new_M + 7 * C + 3 * new_M + len(ship_bays) + 2)
                est_cons = w_try * (5 * C + 5 * new_M + C * new_M + 6 + 3 * (len(ship_bays) + 2))
                if est_vars > 1900 or est_cons > 1900:
                    if worked_flags[k]:
                        fit_ok = False
                        break
                    continue
                for item in kb:
                    b_idx = len(bays)
                    bays.append(item)
                    ship_bays.setdefault(k, []).append(b_idx)

            if fit_ok and len(bays) > 0:
                chosen_setup = (w_try, jb, bays, ship_bays, ship_lo_j, ship_hi_j)
                break

        if chosen_setup is None:
            continue

        W_eff, jb, bays, ship_bays, ship_lo_j, ship_hi_j = chosen_setup
        M = len(bays)

        m = gp.Model()
        m.setParam("OutputFlag", 0)
        m.setParam("Threads", 2)
        m.setParam("TimeLimit", timelimit)
        m.setParam("MIPGap", 1e-4)
        m.setParam("FeasibilityTol", 1e-8)
        m.setParam("IntFeasTol", 1e-8)

        y, z, qg, ceg, w, th, pg, do_b, rem_b, fin_b, fin_k = {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}

        for t in range(W_eff):
            j0 = ja + t
            avail_c = [g for g in range(C) if B[g, j0] > 0]
            for g in range(C):
                pg[t, g] = m.addVar(lb=1.0, ub=float(P))
            for g in range(C - 1):
                m.addConstr(pg[t, g + 1] - pg[t, g] >= 1.0)

            for g in avail_c:
                qg[t, g] = m.addVar(vtype=gp.GRB.BINARY)
                w[t, g] = m.addVar(lb=0.0, ub=U)
                th[t, g] = m.addVar(lb=0.0, ub=10.5)
                for e_idx, ev in enumerate(e_levels):
                    ub_c = min(int(B[g, j0]), len(e_workers_by_slot[j0][ev]))
                    ceg[t, e_idx, g] = m.addVar(lb=0, ub=ub_c, vtype=gp.GRB.INTEGER)
                m.addConstr(gp.quicksum(ceg[t, e_idx, g] for e_idx in range(len(e_levels))) <= int(B[g, j0]) * qg[t, g])
                m.addConstr(gp.quicksum(ceg[t, e_idx, g] for e_idx in range(len(e_levels))) >= qg[t, g])
                m.addConstr(w[t, g] >= qg[t, g])
                m.addConstr(w[t, g] <= U * qg[t, g])
                m.addConstr(th[t, g] <= gp.quicksum(e_levels[e_idx] * ceg[t, e_idx, g] for e_idx in range(len(e_levels))))
                m.addConstr(th[t, g] <= truck_rate * w[t, g])

            for e_idx, ev in enumerate(e_levels):
                m.addConstr(gp.quicksum(ceg[t, e_idx, g] for g in avail_c) <= len(e_workers_by_slot[j0][ev]))
            m.addConstr(gp.quicksum(w[t, g] for g in avail_c) <= float(O[j0]) - 1e-5)

            active_b = [b for b in range(M) if ship_lo_j[bays[b][0]] <= j0 <= ship_hi_j[bays[b][0]]]
            active_set = set(active_b)
            for b in range(M):
                k, q, pos, r0, rend = bays[b]
                do_b[t, b] = m.addVar(lb=0.0, ub=(min(10.5, r0) if b in active_set else 0.0))
                rem_b[t, b] = m.addVar(lb=0.0, ub=r0)
                fin_b[t, b] = m.addVar(vtype=gp.GRB.BINARY)
                prev_r = r0 if t == 0 else rem_b[t - 1, b]
                m.addConstr(rem_b[t, b] == prev_r - do_b[t, b])
                if j0 < T - 1:
                    m.addConstr(rem_b[t, b] <= r0 * (1 - fin_b[t, b]))
                    m.addConstr(rem_b[t, b] >= 1.001 * (1 - fin_b[t, b]))
                else:
                    m.addConstr(rem_b[t, b] <= r0 * (1 - fin_b[t, b]))

            for g in avail_c:
                g_bays = []
                for b in active_b:
                    pos = bays[b][2]
                    if g + 1 <= pos <= P - (C - 1 - g):
                        y[t, g, b] = m.addVar(vtype=gp.GRB.BINARY)
                        z[t, g, b] = m.addVar(lb=0.0, ub=min(10.5, bays[b][3]))
                        m.addConstr(z[t, g, b] <= min(10.5, bays[b][3]) * y[t, g, b])
                        g_bays.append(b)
                m.addConstr(gp.quicksum(y[t, g, b] for b in g_bays) == qg[t, g])
                m.addConstr(gp.quicksum(z[t, g, b] for b in g_bays) <= th[t, g])
                expr = gp.quicksum(bays[b][2] * y[t, g, b] for b in g_bays)
                m.addConstr(pg[t, g] >= expr + 1.0 * (1 - qg[t, g]))
                m.addConstr(pg[t, g] <= expr + float(P) * (1 - qg[t, g]))

            for b in active_b:
                m.addConstr(gp.quicksum(y[t, g, b] for g in avail_c if (t, g, b) in y) <= 1)
                m.addConstr(do_b[t, b] == gp.quicksum(z[t, g, b] for g in avail_c if (t, g, b) in z))

            for k, blist in ship_bays.items():
                fin_k[t, k] = m.addVar(vtype=gp.GRB.BINARY)
                for b in blist:
                    m.addConstr(fin_k[t, k] <= fin_b[t, b])

        for b in range(M):
            rend = bays[b][4]
            if rend <= 1e-6:
                m.addConstr(rem_b[W_eff - 1, b] == 0.0)
            else:
                m.addConstr(rem_b[W_eff - 1, b] <= rend)

        old_fin_score = 0
        for k in ship_bays:
            for t in range(W_eff):
                if finish[k] - 2 <= ja + t:
                    old_fin_score += 1

        obj = gp.quicksum(fin_k[t, k] for t in range(W_eff) for k in ship_bays)
        for b in range(M):
            rend = bays[b][4]
            if rend > 1e-6:
                obj += 1e-3 * (rend - rem_b[W_eff - 1, b])
        m.setObjective(obj, gp.GRB.MAXIMIZE)
        m.optimize()

        if m.SolCount == 0:
            continue

        new_fin_score = int(round(sum(fin_k[t, k].X for t in range(W_eff) for k in ship_bays)))
        new_rem_red = sum(bays[b][4] - rem_b[W_eff - 1, b].X for b in range(M) if bays[b][4] > 1e-6)

        if new_fin_score > old_fin_score or (new_fin_score == old_fin_score and new_rem_red > 0.05):
            # Test on copies first, commit only if 100% verified!
            new_slot_work = [dict(d) for d in slot_work]
            new_start = start.copy()
            new_finish = finish.copy()

            # Track exact remaining work per bay through the window so fin_b==1 snaps cleanly!
            cur_bay_rem = [bays[b][3] for b in range(M)]
            for t in range(W_eff):
                j0 = ja + t
                avail_c = [g for g in range(C) if B[g, j0] > 0]
                new_slot_work[j0] = {}
                used_e_ptr = {ev: 0 for ev in e_levels}
                for g in avail_c:
                    for b in range(M):
                        if (t, g, b) in y and y[t, g, b].X > 0.5:
                            k, q, pos, r0, rend = bays[b]
                            wlist = []
                            sum_e = 0.0
                            for e_idx, ev in enumerate(e_levels):
                                cnt = int(round(ceg[t, e_idx, g].X))
                                for _ in range(cnt):
                                    wlist.append(e_workers_by_slot[j0][ev][used_e_ptr[ev]])
                                    used_e_ptr[ev] += 1
                                    sum_e += float(ev)
                            tw = max(1.0, min(U, float(w[t, g].X)))
                            done = float(do_b[t, b].X)
                            if fin_b[t, b].X > 0.5:
                                done = cur_bay_rem[b]
                                if truck_rate * tw < done:
                                    tw = min(U, done / truck_rate)
                            else:
                                done = min(done, sum_e, truck_rate * tw, max(0.0, cur_bay_rem[b] - 1.0))
                                done = max(0.0, done)
                            if done < 1e-7:
                                continue
                            cur_bay_rem[b] -= done
                            if cur_bay_rem[b] < 1e-6:
                                cur_bay_rem[b] = 0.0
                            new_slot_work[j0][g] = (pos - 1, done, tw, wlist)

            # Scale down suffix (> jb) for any bay with cur_bay_rem[b] < rend
            for b in range(M):
                k, q, pos, r0, rend = bays[b]
                p0 = pos - 1
                new_rem = cur_bay_rem[b]
                if rend > 1e-6 and new_rem < rend - 1e-6:
                    cur_rem = new_rem
                    for j0 in range(jb + 1, new_finish[k] - 1):
                        found_g = None
                        for g, (gp0, rv, tv, wlist) in new_slot_work[j0].items():
                            if gp0 == p0:
                                found_g = g
                                break
                        if found_g is None:
                            continue
                        gp0, rv, tv, wlist = new_slot_work[j0][found_g]
                        if cur_rem <= 1e-6:
                            del new_slot_work[j0][found_g]
                        elif cur_rem <= rv + 1e-6:
                            do_now = cur_rem
                            tw = max(1.0, min(U, do_now / truck_rate))
                            new_slot_work[j0][found_g] = (p0, do_now, tw, wlist)
                            cur_rem = 0.0
                        else:
                            if cur_rem - rv >= 1.0 - 1e-6:
                                do_now = rv
                            else:
                                do_now = cur_rem - 1.0
                            tw = max(1.0, min(U, do_now / truck_rate))
                            new_slot_work[j0][found_g] = (p0, do_now, tw, wlist)
                            cur_rem -= do_now

            for k in ship_bays:
                b0 = berth[k] - 1
                scan_lo = min(new_start[k] - 1, ship_lo_j[k])
                scan_hi = max(new_finish[k] - 2, ship_hi_j[k])
                first_j = None
                last_j = None
                for j0 in range(scan_lo, scan_hi + 1):
                    for g, (p0, rv, tv, wlist) in new_slot_work[j0].items():
                        if b0 <= p0 < b0 + int(H[k]) and rv > 1e-7:
                            if first_j is None:
                                first_j = j0
                            last_j = j0
                if first_j is not None:
                    new_start[k] = first_j + 1
                    new_finish[k] = last_j + 2

            cand_sol = build_sol_from_slot_work(inst, berth, new_start, new_finish, new_slot_work)
            ok, cand_obj, _ = verify_solution(inst, data, cand_sol, verbose=False)
            if ok and cand_obj <= float(finish.sum()) + 1e-6:
                diff = int(round(float(finish.sum()) - cand_obj))
                slot_work = new_slot_work
                start = new_start
                finish = new_finish
                improved_total += diff

    return build_sol_from_slot_work(inst, berth, start, finish, slot_work), improved_total


def export_solution(output_path, sol, obj):
    buf = io.BytesIO()
    np.savez_compressed(
        buf,
        berth=np.asarray(sol["berth"], dtype=np.float64),
        start=np.asarray(sol["start"], dtype=np.float64),
        finish=np.asarray(sol["finish"], dtype=np.float64),
        crane_position=np.asarray(sol["crane_position"], dtype=np.float64),
        trucks=np.asarray(sol["trucks"], dtype=np.float64),
        rate=np.asarray(sol["rate"], dtype=np.float64),
        work_crane=np.asarray(sol["work_crane"], dtype=np.int64),
        work_bay=np.asarray(sol["work_bay"], dtype=np.int64),
        work_slot=np.asarray(sol["work_slot"], dtype=np.int64),
        worker=np.asarray(sol["worker"], dtype=np.int64),
        worker_crane=np.asarray(sol["worker_crane"], dtype=np.int64),
        worker_slot=np.asarray(sol["worker_slot"], dtype=np.int64),
        integer_error=np.asarray(sol["integer_error"], dtype=np.float64),
    )
    b64 = base64.b64encode(buf.getvalue()).decode("ascii")
    payload = {
        "npz_base64": b64,
        "objective": float(obj),
    }
    with open(output_path, "w") as f:
        json.dump(payload, f)


def main():
    if len(sys.argv) < 3:
        print("Usage: python -IB solver.py INSTANCE_PATH OUTPUT_PATH", file=sys.stderr)
        sys.exit(1)

    t_start = time.time()
    inst_path = sys.argv[1]
    out_path = sys.argv[2]

    secs_left = float(os.environ.get("ORTOPIA_SECONDS_LEFT", "600"))
    # Use up to 420s for Draft 1 (reserving time for export and potential revisions)
    run_budget = min(420.0, max(30.0, secs_left - 45.0))
    hard_deadline = t_start + run_budget

    inst, data = load_instance(inst_path)
    N, T, I = inst["ships"], inst["slots"], inst["workers"]
    H, W, R, E, A = data["length"], data["work"], data["release"], data["efficiency"], data["staff_available"]

    e_levels = sorted(list(set(int(e) for e in E)))
    e_workers_by_slot = [
        {e: [i for i in range(I) if A[i, j0] > 0 and int(E[i]) == e] for e in e_levels}
        for j0 in range(T)
    ]

    best_sol = None
    best_obj = float("inf")
    best_cfg = None

    # Phase 1: Diverse Multi-Start Exact Per-Slot Gurobi MIP (~40% of budget)
    p1_deadline = t_start + 0.40 * run_budget
    configs = [
        # (bonus, bonus_next, alpha, power, bn_boost, berth_mode, tl)
        (100.0, 20.0, 25.0, 1.0, 0.5, "center", 0.30),
        (100.0, 0.0, 15.0, 1.0, 0.5, "center", 0.30),
        (150.0, 25.0, 60.0, 1.0, 1.0, "center", 0.30),
        (200.0, 0.0, 300.0, 1.2, 2.0, "center", 0.30),
        (120.0, 35.0, 40.0, 1.0, 0.5, "center", 0.30),
        (80.0, 15.0, 20.0, 1.0, 0.5, "left_small", 0.30),
        (100.0, 20.0, 80.0, 1.1, 1.0, "left_small", 0.30),
        (150.0, 40.0, 120.0, 1.1, 1.5, "center", 0.30),
        (100.0, 10.0, 35.0, 1.0, 0.0, "spread", 0.30),
        (250.0, 50.0, 200.0, 1.2, 1.0, "center", 0.30),
    ]

    print(f"[SOLVER] Starting Phase 1 (budget={run_budget:.1f}s)", flush=True)
    for idx, cfg in enumerate(configs):
        if time.time() > p1_deadline and best_sol is not None:
            break
        bonus, bnext, alpha, power, bn, bmode, tl = cfg
        sol = solve_slot_mip_forward(
            inst, data, e_levels, e_workers_by_slot,
            bonus=bonus, bonus_next=bnext, alpha=alpha, power=power,
            bn_boost=bn, berth_mode=bmode, timelimit=tl, deadline=hard_deadline,
        )
        if sol is not None:
            ok, obj, errs = verify_solution(inst, data, sol, verbose=False)
            print(f"  [P1 #{idx}] cfg=({bonus:.0f},{bnext:.0f},{alpha:.0f},{power:.1f},{bmode}) obj={obj:.1f} feas={ok} elapsed={time.time()-t_start:.1f}s", flush=True)
            if ok and obj < best_obj:
                best_obj = obj
                best_sol = sol
                best_cfg = cfg

    # Fallback if somehow no solution yet
    if best_sol is None:
        sol = solve_slot_mip_forward(
            inst, data, e_levels, e_workers_by_slot,
            bonus=100.0, bonus_next=0.0, alpha=10.0, power=1.0,
            bn_boost=0.5, berth_mode="center", timelimit=0.5,
        )
        ok, obj, _ = verify_solution(inst, data, sol, verbose=False)
        if ok:
            best_sol, best_obj = sol, obj
            best_cfg = configs[0]

    # Phase 2: Destroy-and-Repair Suffix Re-Optimization (ALNS) (~30% of budget)
    p2_deadline = t_start + 0.70 * run_budget
    rng = np.random.default_rng(42)
    min_dur = np.array([int(np.ceil(W[k, :int(H[k])].max() / 10.5)) for k in range(N)], dtype=int)
    base_bonus, base_bnext, base_alpha, base_power, base_bn, base_bmode, _ = best_cfg
    print(f"[SOLVER] Starting Phase 2 Suffix ALNS from obj={best_obj:.1f}", flush=True)

    p2_iter = 0
    while time.time() < p2_deadline and best_sol is not None:
        p2_iter += 1
        fin = np.rint(best_sol["finish"]).astype(int)
        delays = fin - R - min_dur
        # Find ships with delay >= 2, favoring small ships!
        score_k = np.where(delays >= 2, delays / (1.0 + 0.3 * W.sum(axis=1) / 10.0), 0.0)
        if score_k.sum() <= 0:
            break
        probs = score_k / score_k.sum()
        # Pick 1 to 3 delayed ships to boost
        n_pick = int(rng.integers(1, 4))
        chosen_k = rng.choice(N, size=min(n_pick, int((score_k > 0).sum())), replace=False, p=probs)
        j_cut = max(0, int(min(R[k] for k in chosen_k)) - int(rng.integers(1, 4)))

        mult = np.ones(N, dtype=np.float64)
        for k in chosen_k:
            mult[k] = float(rng.uniform(1.3, 2.5))
        # Small random noise on nearby ships
        for k in range(N):
            if j_cut <= R[k] - 1 <= j_cut + 20 and k not in chosen_k:
                mult[k] = float(rng.uniform(0.92, 1.08))

        state = build_state_at_slot(inst, data, best_sol, j_cut)
        sol = solve_slot_mip_forward(
            inst, data, e_levels, e_workers_by_slot,
            bonus=base_bonus * float(rng.uniform(0.85, 1.25)),
            bonus_next=base_bnext * float(rng.uniform(0.5, 1.5)),
            alpha=base_alpha * float(rng.uniform(0.7, 1.4)),
            power=base_power,
            bn_boost=base_bn,
            berth_mode=base_bmode,
            ship_mult=mult,
            timelimit=0.25,
            init_state=state,
            start_j0=j_cut,
            deadline=p2_deadline,
        )
        if sol is not None:
            ok, obj, _ = verify_solution(inst, data, sol, verbose=False)
            if ok and obj < best_obj - 0.5:
                print(f"  [P2 #{p2_iter}] j_cut={j_cut} IMPROVED {best_obj:.1f} -> {obj:.1f} elapsed={time.time()-t_start:.1f}s", flush=True)
                best_obj = obj
                best_sol = sol

    # Phase 3: Exact Multi-Slot Gurobi Window LNS Polishing (~30% of budget)
    print(f"[SOLVER] Starting Phase 3 Exact Window LNS from obj={best_obj:.1f}", flush=True)
    lns_schedule = [
        (4, 2, False, 1.2),
        (4, 2, True, 1.2),
        (5, 2, False, 1.5),
        (5, 1, True, 1.5),
        (5, 1, False, 1.5),
    ]
    for p_idx, (mw, st, rev, tl) in enumerate(lns_schedule):
        if time.time() > hard_deadline - 15.0:
            break
        cand_sol, imp = lns_window_pass(
            inst, data, e_levels, e_workers_by_slot, best_sol,
            max_win=mw, stride=st, reverse=rev, timelimit=tl, deadline=hard_deadline - 15.0,
        )
        ok, obj, _ = verify_solution(inst, data, cand_sol, verbose=False)
        print(f"  [P3 #{p_idx+1}] max_win={mw} stride={st} rev={rev}: obj={obj:.1f} (imp={imp}) feas={ok} elapsed={time.time()-t_start:.1f}s", flush=True)
        if ok and obj < best_obj:
            best_obj = obj
            best_sol = cand_sol
        if imp == 0 and p_idx >= 2:
            break

    ok, final_obj, errs = verify_solution(inst, data, best_sol, verbose=True)
    if not ok:
        raise RuntimeError(f"Final solution failed verification: {errs[:5]}")

    export_solution(out_path, best_sol, final_obj)
    print(f"[SOLVER] Done! Final verified objective = {final_obj:.1f}, total time = {time.time()-t_start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
