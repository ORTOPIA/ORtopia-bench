"""Feasibility of finite-table DSM-R policies on the full countable state space.

This checks policy feasibility, not the claimed long-run value or optimality.
Unlisted states must use the empty action, so their capacity constraints hold
analytically without imposing a queue cap.
"""
import math


def check_policy(data, result, tolerance=1e-9):
    groups = {key: {"checked": 0, "passed": None} for key in
              ("A_integer_capacity", "S_residual_state", "R_reward", "T1_rate",
               "T2_arrival", "T3_departure", "initial_empty", "nonanticipativity", "unlisted_states")}
    errors, states_checked = [], 0
    try:
        names = list(data["types"])
        if not names or len(names) != len(set(names)):
            raise ValueError("Types must be distinct and nonempty")
        index = {name: i for i, name in enumerate(names)}
        lam = [float(data["arrival_rate"][name]) for name in names]
        mu = [float(data["patience_rate"][name]) for name in names]
        if not all(math.isfinite(v) and v > 0 for v in lam+mu):
            raise ValueError("T1-T3 require finite strictly positive arrival and patience rates")
        rewards = [[float(data["reward"][a][b]) for b in names] for a in names]
        if not all(math.isfinite(rewards[i][j]) and abs(rewards[i][j]-rewards[j][i]) <= tolerance
                   for i in range(len(names)) for j in range(len(names))):
            raise ValueError("Rewards must be finite and symmetric")
        policy = result["policy"]
        if policy["name"] == "wait":
            if set(policy)-{"name"}:
                raise ValueError("Unrecognized wait-policy fields")
            table = {}
        elif policy["name"] == "state_table":
            if set(policy)-{"name", "actions", "unlisted_state_action"}:
                raise ValueError("Policy must depend only on the current type-count state")
            if policy.get("unlisted_state_action") != "wait":
                raise ValueError("Unlisted infinite-domain states must explicitly use wait")
            table = policy["actions"]
            if not isinstance(table, dict):
                raise ValueError("Policy actions must be a finite state dictionary")
        else:
            raise ValueError("Unsupported policy representation; feasibility not certified")
        canonical = set()
        records = list(table.items())
        zero_key = ",".join("0" for _ in names)
        if zero_key not in table:
            records.append((zero_key, []))
        # Unlisted states wait. If every listed action earns zero as well,
        # the policy's reward vanishes on every path, for any time horizon.
        zero_reward = True
        for key, actions in records:
            state = tuple(int(x) for x in key.split(","))
            if len(state) != len(names) or any(v < 0 for v in state):
                raise ValueError("State must have one nonnegative integer count per type")
            if state in canonical or key != ",".join(map(str, state)):
                raise ValueError("Duplicate or noncanonical state key")
            canonical.add(state)
            used = [0]*len(names)
            reward = 0.0
            pairs = set()
            for row in actions:
                if set(row) != {"i", "j", "count"}:
                    raise ValueError("An action must contain only i,j,count")
                i, j = index[row["i"]], index[row["j"]]
                count = row["count"]
                if isinstance(count, bool) or not isinstance(count, (int, float)) or not math.isfinite(count) or count < 0 or count != round(count):
                    raise ValueError("A requires nonnegative integer pair counts")
                edge = tuple(sorted((i, j)))
                if edge in pairs:
                    raise ValueError("Duplicate unordered action pair")
                pairs.add(edge)
                used[i] += int(count)
                used[j] += int(count)  # same-type matches consume two distinct people
                reward += rewards[i][j]*count
                if count and rewards[i][j]:
                    zero_reward = False
            residual = [state[i]-used[i] for i in range(len(names))]
            if any(v < 0 for v in residual):
                raise ValueError("A violated: action exceeds a type's available people")
            if not math.isfinite(reward):
                raise ValueError("R has a nonfinite action reward")
            q = sum(lam)+sum(mu[i]*residual[i] for i in range(len(names)))
            if not math.isfinite(q) or q <= 0:
                raise ValueError("T1 has invalid exponential event rate")
            arrival = [v/q for v in lam]
            departure = [mu[i]*residual[i]/q for i in range(len(names))]
            if abs(sum(arrival)+sum(departure)-1) > tolerance or any(v < 0 for v in arrival+departure):
                raise ValueError("T2/T3 probabilities are invalid")
            if any(residual[i] == 0 and departure[i] != 0 for i in range(len(names))):
                raise ValueError("T3 must not remove people from empty types")
            if not any(state) and any(used):
                raise ValueError("Initial empty state must choose empty action")
            states_checked += 1
            for group in ("A_integer_capacity", "S_residual_state", "R_reward", "T1_rate", "T2_arrival", "T3_departure"):
                groups[group]["checked"] += 1
                groups[group]["passed"] = True
        for group in ("initial_empty", "nonanticipativity", "unlisted_states"):
            groups[group]["checked"] = 1
            groups[group]["passed"] = True
    except (KeyError, TypeError, ValueError, OverflowError) as exc:
        errors.append(str(exc))
    return {"passed": not errors, "scope": "complete_policy_feasibility", "certificate_type": "policy_feasibility_certificate",
            "groups": groups, "listed_states_checked": states_checked,
            "objective_recomputed": 0 if not errors and zero_reward else None, "errors": errors,
            "infinite_state_argument": "For every unlisted nonnegative integer state, a=0 gives v=nu, g=0 and satisfies A; positive finite rates yield q>0 and the T2/T3 probabilities sum to one. The finite table and empty fallback depend only on current state.",
            "initial_state": "nu0=0,tau0=0,a0=0", "optimality_checked": False}
