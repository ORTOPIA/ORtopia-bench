def generate(tier, k):
    levels={"small":6, "medium":12, "large":18}
    return dict(periods=levels[tier]+k%2, theta=[1.0,1.46+0.03*k],
                good_share=0.46+k*0.015, reservation=0.43+0.007*k,
                effort=1.2, effort_cost=0.045+0.002*k,
                sigma=0.85+0.04*k, dt=0.5, rate=0.18+k*0.005, wage_cap=1.5,
                public_signal="Sign of output increment; within-step effort is constant.",
                menu="Two fixed wages from original witnesses and two history-dependent streams.",
                variable_streams=[[0.035+0.003*k,0.95,0.46],[0.080,0.54+0.01*k,0.39]],
                terminal="At horizon freeze wage determined by observed signs and continue at zero effort.",
                source="Paper 11 model (2.1)–(2.4), exclusion (4.8), joint choice (5.36).")
