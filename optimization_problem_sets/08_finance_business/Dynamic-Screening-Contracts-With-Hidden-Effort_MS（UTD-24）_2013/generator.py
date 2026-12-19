import numpy as np


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


def base(tier, k):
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


def generate(seed, scale="large"):
    j=slot(seed,scale)
    rng=np.random.default_rng(seed)
    d=base(scale,j)
    d.pop('variable_streams')
    d.update(public_signal='Observed real output increment each step',menu='Any adapted wage in [0,wage_cap] at every history',terminal='No wage freeze or mandatory zero effort. Periods specify a finite diagnostic prefix only.',wage_domain=[0,d['wage_cap']],sigma=rng.uniform(.6,1.2),good_share=rng.uniform(.3,.68))
    d['utility']='sqrt(wage)'
    d['effort_levels']=[0,d.pop('effort')]
    d['diagnostic_steps']=d.pop('periods')
    return d,{}


PROBLEM = "P0510"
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
