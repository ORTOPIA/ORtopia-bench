import math

import gurobipy as gp
from gurobipy import GRB


def build_model(data):
    U = float(data["demand"]["constants"]["U"])
    K = float(data["K"])
    c = float(data["c"])
    alpha_b = float(data["alpha_b"])
    alpha_t = float(data["alpha_t"])
    a = 1.0 + alpha_b

    model = gp.Model("supplier_pricing")
    wc = model.addVar(lb=c, ub=1.0, name="w_c")
    wt = model.addVar(lb=c, ub=1.0, name="w_t")
    model.addConstr(wt >= wc, name="price_order")

    context = {
        "U": U,
        "K": K,
        "a": a,
        "w_c": wc,
        "w_t": wt,
    }

    # All modeled quantities and monetary amounts, except unit prices,
    # are divided by U. Use a strict comparison to preserve boundary states.
    peak_price = max(c, 0.5)
    max_cash_requirement = U * (peak_price * (1.0 - peak_price))
    if K > max_cash_requirement:
        model.setObjective((wc - c) * (1.0 - wc), GRB.MAXIMIZE)
        start_price = 0.5 * (1.0 + c)
        model.update()
        wc.Start = start_price
        wt.Start = start_price
        return model, context

    k = K / U
    bank_bound = (1.0 - c) / a

    q = model.addVar(lb=0.0, ub=1.0, name="q_over_U")
    qc = model.addVar(lb=0.0, ub=1.0, name="q_c_over_U")
    qt = model.addVar(lb=0.0, ub=1.0 - k, name="q_t_over_U")
    b = model.addVar(lb=0.0, ub=bank_bound, name="theta_b_over_U")
    t = model.addVar(lb=0.0, ub=1.0, name="theta_t_over_U")
    unused = model.addVar(lb=0.0, ub=k, name="unused_cash_over_U")
    margin = model.addVar(lb=0.0, ub=1.0 - c, name="bank_margin")
    z0 = model.addVar(vtype=GRB.BINARY, name="z_0")
    zb = model.addVar(vtype=GRB.BINARY, name="z_b")
    zt = model.addVar(vtype=GRB.BINARY, name="z_t")

    model.addConstr(z0 + zb + zt == 1, name="one_financing_state")
    model.addConstr(q == qc + qt, name="allocate_order")
    model.addQConstr(t == b + wt * qt, name="total_threshold")
    model.addConstr(t <= q, name="threshold_within_order")

    marginal_recovery = 1.0 - a * b
    recovery = b - 0.5 * a * b * b
    model.addQConstr(wc * qc + unused == k + recovery, name="cash_balance")
    model.addQConstr(margin == wt * marginal_recovery - wc,
                     name="bank_margin_definition")

    model.addConstr(unused <= k * z0, name="cash_exhaustion")
    model.addConstr(b <= bank_bound * (1.0 - z0), name="no_loan_without_financing")
    model.addConstr(qt <= (1.0 - k) * zt, name="trade_credit_state")
    model.addConstr(margin <= (1.0 - c) * (1.0 - zt),
                    name="trade_credit_bank_margin")

    # With no financing this gives q=1-wc; with only bank financing
    # t=b. With trade credit, wt*m=wc and m>0, giving 1-q=wt*(1-t).
    model.addQConstr((1.0 - q) * marginal_recovery == wc * (1.0 - t),
                     name="retailer_response")

    # In the bank state the nonnegative margin restricts b to [0,b0],
    # where the implied cash requirement strictly decreases with b.
    # In the trade state the margin fixes b=b0, and qt>=0 enforces the
    # cash requirement at the trade-credit transition. Both boundaries
    # retain their overlapping state representations.
    model.addConstr(qc >= k * (1.0 - z0), name="cash_purchase_lower_bound")
    model.addConstr(q >= 1.0 - wt, name="order_lower_bound")
    model.addConstr(q <= 1.0 - c + c * t, name="order_upper_bound")

    # Substitute the cash balance in the supplier's full payoff.
    nominal_trade = t - b
    model.setObjective(
        k - unused + t - c * q
        - 0.5 * (t * t + alpha_b * b * b
                 + alpha_t * nominal_trade * nominal_trade),
        GRB.MAXIMIZE,
    )

    context.update({
        "q": q,
        "q_c": qc,
        "q_t": qt,
        "theta_b": b,
        "theta_t": t,
        "z_0": z0,
        "z_b": zb,
        "z_t": zt,
    })

    # Start with a cash-only contract, using the high-price root if cash
    # does not cover the unconstrained order at the cash-only optimum.
    start_price = 0.5 * (1.0 + c)
    if start_price * (1.0 - start_price) > k:
        start_price = max(start_price, 0.5 + math.sqrt(max(0.0, 0.25 - k)))
    start_q = 1.0 - start_price
    model.update()
    for var, value in (
        (wc, start_price), (wt, start_price),
        (q, start_q), (qc, start_q), (qt, 0.0),
        (b, 0.0), (t, 0.0), (margin, 0.0),
        (unused, max(0.0, k - start_price * start_q)),
        (z0, 1.0), (zb, 0.0), (zt, 0.0),
    ):
        var.Start = value
    return model, context


def extract_solution(model, context, data):
    decisions = {
        "instance_id": data.get("metadata", {}).get("instance_id"),
        "objective_value": None,
        "variables": None,
    }
    if model.SolCount == 0:
        return decisions

    U = context["U"]
    K = context["K"]
    a = context["a"]
    wc = float(context["w_c"].X)
    wt = float(context["w_t"].X)
    if "q" in context:
        q = U * float(context["q"].X)
        qc = U * float(context["q_c"].X)
        qt = U * float(context["q_t"].X)
        b = U * float(context["theta_b"].X)
        t = U * float(context["theta_t"].X)
        z0, zb, zt = (int(round(context[key].X)) for key in ("z_0", "z_b", "z_t"))
    else:
        q = U * (1.0 - wc)
        qc = q
        qt = b = t = 0.0
        z0, zb, zt = 1, 0, 0

    survival_q = 1.0 - q / U
    survival_b = 1.0 - b / U
    survival_t = 1.0 - t / U
    recovery = b * (1.0 - 0.5 * a * (b / U))
    marginal_recovery = 1.0 - a * (b / U)
    margin = wt * marginal_recovery - wc

    decisions["variables"] = {
        "w_c": wc,
        "w_t": wt,
        "q": q,
        "q_c": qc,
        "q_t": qt,
        "theta_b": b,
        "theta_t": t,
        "z_0": z0,
        "z_b": zb,
        "z_t": zt,
        "r_1": q - U * (1.0 - wc),
        "r_2": qc - q,
        "r_3": b,
        "r_4": t,
        "r_5": K - wc * q,
        "r_6": qc - q,
        "r_7": t - b,
        "r_8": wc * q - K - recovery,
        "r_9": survival_q * marginal_recovery - wc * survival_b,
        "r_10": margin,
        "r_11": margin,
        "r_12": wc * qc - K - recovery,
        "r_13": wt * survival_t - survival_q,
    }
    nominal_trade = t - b
    decisions["objective_value"] = (
        wc * qc - float(data["c"]) * q
        + nominal_trade * survival_t
        + 0.5 * (1.0 - float(data["alpha_t"])) * nominal_trade * (nominal_trade / U)
    )
    return decisions