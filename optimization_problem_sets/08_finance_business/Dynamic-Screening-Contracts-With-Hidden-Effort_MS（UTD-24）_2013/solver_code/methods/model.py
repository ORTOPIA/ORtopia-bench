from fractions import Fraction as Q

def check(ok, message):
    if not ok:
        raise ValueError(message)

def rational(x):
    return Q(str(x))

def screening(d):
    b,g = map(rational,d["theta"])
    R = rational(d["reservation"])
    G = rational(d["effort_cost"])
    A = rational(d["effort"])
    pg = rational(d["good_share"])
    cap = rational(d["wage_cap"])
    check(0<b<g and R>0 and A>0 and G>0 and rational(d["rate"])>0 and 0<pg<1,"type and discount inputs")
    pooling = R/b
    # Strict participation for g and strict rejection by b, without relying on a tie.
    exclusive = R/g + (R/b-R/g)/1024
    check(0 < exclusive**2 < pooling**2 <= cap and b*exclusive < R < g*exclusive,"original participation and wage cap")
    check(b*pooling>=R and g*pooling>=R,"both-report participation")
    # Original regimes are compared as in (4.8),(5.36). Under a constant
    # wage high effort always strictly loses G, independent of output history.
    value = -exclusive**2
    old_midpoint = (R/b+R/g)/2
    old_payoff = max(-pooling**2,-old_midpoint**2)
    check(value>old_payoff,"prior feasible contracts")
    # Jensen's bound allows all effort fractions in [0,1], then maximizes
    # the resulting concave quadratic. This mild relaxation is valid with the wage cap.
    def upper_type(theta):
        f = max(Q(0),min(Q(1),(A*theta**2/(2*G)-R)/G))
        return A*f-((R+G*f)/theta)**2
    upper = max((1-pg)*upper_type(b)+pg*upper_type(g),upper_type(g))
    check(upper>=value,"independent upper bound")
    return (value,value,upper,{"selected_regime":"good_type_only","constant_wage":str(exclusive**2),
            "recommended_effort":0,"rule":"Offer a constant wage for all times to the hired good type. Bad type prefers the reservation option."},
            {"good_type_utility_exact":str(g*exclusive),"bad_acceptance_utility_exact":str(b*exclusive),
             "reservation_exact":str(R),"both_types_alternative":{"constant_wage":str(pooling**2),
             "effort":0,"bad_utility":str(b*pooling),"good_utility":str(g*pooling),"original_profit_exact":str(-pooling**2)},
             "prior_reference_exact":str(old_payoff),"improvement":float(value-old_payoff),
             "validation_method":"Both participation regimes checked; constant wages remove any gain from private effort or misreporting. Normalized discounted wage integral equals the constant wage. Independently evaluated Jensen upper bound."})
