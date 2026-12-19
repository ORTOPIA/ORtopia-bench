"""Independent regret check under the paper's charge-then-shutoff transaction convention."""
from fractions import Fraction


def lower_price_quote(parameters, sold_before):
    """Quote before the next arrival, after debiting all preceding sales."""
    if type(sold_before) is not int or sold_before < 0:
        raise ValueError("sold_before must be a nonnegative integer")
    if sold_before >= int(Fraction(str(parameters["initial_inventory"]))):
        return dict(parameters["shutoff_price"])
    return {"kind": "ordinary", "price": parameters["price_lower"]}


def fixed_price_bound(parameters):
    def q(field):
        return Fraction(str(parameters[field]))

    inventory, horizon = q("initial_inventory"), q("selling_horizon")
    low, high = q("price_lower"), q("price_upper")
    rate_cap, peak_floor = q("demand_rate_bound"), q("minimum_peak_revenue_rate")
    if not (0 < low < high and min(inventory, horizon, rate_cap, peak_floor) > 0):
        raise ValueError("The paper's positive input domain is required")
    if peak_floor > high * rate_cap:
        raise ValueError("The declared demand class is empty")
    stock = int(inventory)
    # All admissible curves satisfy lambda(low) >= max_p p*lambda(p)/high.
    a = horizon * peak_floor / high
    # In stock equal-length time blocks, every nonempty block of the unstopped
    # Poisson process contributes a distinct arrival up to the cap of stock.
    # Each block is occupied with probability >= 1-exp(-a/stock) >= a/(stock+a).
    units = stock*a/(stock+a)
    revenue_floor = low * units
    benchmark_cap = high * min(inventory, horizon * rate_cap)
    return dict(max_units_sold=stock, policy_selling_price=str(low),
                policy="Sell at the lower price until the available integer units are exhausted, then use the shutoff price.",
                assured_expected_revenue=str(revenue_floor), deterministic_benchmark_ceiling=str(benchmark_cap),
                minimax_regret_lower="0", minimax_regret_upper=str(1-revenue_floor/benchmark_cap),
                scope="All curves in the nonempty class, conditional on charging the outstanding quote on the final sale before shutoff. The benchmark uses equations (4)-(6).",
                timing_condition="If the quote at the stockout instant in a stochastic integral is interpreted differently, this calculation requires a separate admissibility and revenue proof.")
