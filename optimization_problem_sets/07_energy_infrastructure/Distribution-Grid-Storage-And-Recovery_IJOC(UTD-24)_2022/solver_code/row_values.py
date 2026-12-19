"""Pure arithmetic kernels for per-paper row audits; no solver, generated code or network."""
import math


def equation(lhs, rhs):
    return abs(lhs - rhs)


def upper(lhs, rhs):
    return max(0.0, lhs - rhs)


def interval(value, low, high):
    return max(0.0, low-value, value-high)


def binary(value):
    return min(abs(value), abs(1-value))


def complementary(x, y):
    return max(0.0, -x, -y, abs(x*y))


def paper06_line(v_from, v_to, active, reactive, r, x, rating, failed, big_m):
    drop = v_to - v_from + 2*(r*active + x*reactive)
    return (upper(active**2 + reactive**2,(1-failed)*rating**2),
            upper(abs(drop),failed*big_m))


def paper06_storage(w, previous_w, y, delta_t, p, q, inverter_cap, energy_cap, pieces):
    return (equation(w,previous_w-y*delta_t),
            upper(math.hypot(p,q),inverter_cap),
            interval(w,0,energy_cap),
            [upper(p,slope*y+offset) for slope,offset in pieces])


def paper06_recourse_time(td, waiting, tau, horizon, *, root=False):
    next_td=td+waiting+(0 if root else tau)
    # The cost is truncated at T. Terminal branches have no child state reference.
    return min(next_td-1,horizon), next_td if next_td<=horizon else None


def paper13_effective(c, effective, active, threshold, concentration_max):
    return (upper(0,effective),upper(c-threshold,effective),
            upper(effective,concentration_max*active),
            upper(effective,c-threshold+concentration_max*(1-active)),binary(active))


def paper13_kinetics(c_next, c, dose, elimination, volume, step):
    return equation(c_next,c-step*elimination*c+dose/volume)


def paper13_population(p_next, p, n_inf, growth, step, time, terms):
    drug_effect=sum(eta*math.exp(-decay*time)*effective for eta,decay,effective in terms)
    return equation(p_next,p+step*(growth*(math.log(n_inf)-p)-drug_effect))


def paper13_surgery(p_final, n_initial, n_total, log_surgery, log_cap, indicator):
    return upper(p_final,log_surgery+math.log(n_initial/n_total)+log_cap*(1-indicator))


def paper14_polar(v_from,v_to,theta_from,theta_to,conductance,susceptance,charging):
    angle=theta_from-theta_to
    cross=v_from*v_to
    co,si=math.cos(angle)*cross,math.sin(angle)*cross
    # (15)/(17) printed self terms use unsquared magnitudes. Never reuse paper 15 here.
    return (conductance*v_from-conductance*co-susceptance*si,
            -(susceptance+charging/2)*v_from**2+susceptance*co-conductance*si,
            conductance*v_to-conductance*co+susceptance*si,
            -(susceptance+charging/2)*v_to**2+susceptance*co+conductance*si)


def paper14_response(p,base_p,q,pmin,pmax,qmin,qmax,droop,delta,rho_up,rho_down,nu_up,nu_down):
    return (complementary(nu_down,qmax-q),complementary(nu_up,q-qmin),
            equation(rho_up-rho_down,p-base_p-droop*delta),
            complementary(rho_down,pmax-p),complementary(rho_up,p-pmin))


def paper15_rating(flow_from,flow_to,limit_from,limit_to,shared_slack):
    # For lines limit = i_max*v_end; for transformers limit = s_max at each end.
    return (upper(-shared_slack,0),
            upper(sum(x*x for x in flow_from),(limit_from+shared_slack)**2),
            upper(sum(x*x for x in flow_to),(limit_to+shared_slack)**2))


def paper15_segments(slack,segments,caps,prices):
    if not (len(segments)==len(caps)==len(prices)):
        raise ValueError("Penalty segment domains differ")
    return (equation(slack,sum(segments)),
            [interval(value,0,cap) for value,cap in zip(segments,caps)],
            sum(price*value for price,value in zip(prices,segments)))

