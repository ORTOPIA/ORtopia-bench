import copy
from fractions import Fraction as F
import numpy as np


def slot(seed, scale):
    return seed % (4 if scale == "medium" else 3)


# Per-tier market parameters. Each draw uses a fresh copy.
_MARKETS = {'large_01': {'instance_id': 'large_01',
              'original_parameters': {'initial_inventory': 60000,
                                      'selling_horizon': 1,
                                      'price_lower': 5,
                                      'price_upper': 10,
                                      'shutoff_price': {'kind': 'finite', 'value': 20},
                                      'demand_rate_bound': 190000,
                                      'demand_slope_lower': 2500.0,
                                      'demand_slope_upper': 11250.0,
                                      'minimum_peak_revenue_rate': 320000.00834465027,
                                      'poisson_process': {'family': 'poisson', 'rate': 1}},
              'epoch_durations': ['100/1177',
                                  '11/107',
                                  '117/1177',
                                  '119/1177',
                                  '127/1177',
                                  '10/107',
                                  '130/1177',
                                  '125/1177',
                                  '126/1177',
                                  '102/1177'],
              'size': 'large'},
 'large_02': {'instance_id': 'large_02',
              'original_parameters': {'initial_inventory': 70000,
                                      'selling_horizon': 1,
                                      'price_lower': 5,
                                      'price_upper': 10,
                                      'shutoff_price': {'kind': 'finite', 'value': 20},
                                      'demand_rate_bound': 190000,
                                      'demand_slope_lower': 2500.0,
                                      'demand_slope_upper': 11250.0,
                                      'minimum_peak_revenue_rate': 320000.3045797348,
                                      'poisson_process': {'family': 'poisson', 'rate': 1}},
              'epoch_durations': ['50/549',
                                  '1/9',
                                  '119/1098',
                                  '1/9',
                                  '50/549',
                                  '115/1098',
                                  '35/366',
                                  '101/1098',
                                  '103/1098',
                                  '37/366'],
              'size': 'large'},
 'large_03': {'instance_id': 'large_03',
              'original_parameters': {'initial_inventory': 60000,
                                      'selling_horizon': 1,
                                      'price_lower': 5,
                                      'price_upper': 10,
                                      'shutoff_price': {'kind': 'finite', 'value': 20},
                                      'demand_rate_bound': 190000,
                                      'demand_slope_lower': 2500.0,
                                      'demand_slope_upper': 11250.0,
                                      'minimum_peak_revenue_rate': 320000.4482269287,
                                      'poisson_process': {'family': 'poisson', 'rate': 1}},
              'epoch_durations': ['100/1143',
                                  '41/381',
                                  '121/1143',
                                  '125/1143',
                                  '104/1143',
                                  '40/381',
                                  '37/381',
                                  '12/127',
                                  '37/381',
                                  '40/381'],
              'size': 'large'},
 'medium_01': {'instance_id': 'medium_01',
               'original_parameters': {'initial_inventory': 6000,
                                       'selling_horizon': 1,
                                       'price_lower': 5,
                                       'price_upper': 10,
                                       'shutoff_price': {'kind': 'finite', 'value': 20},
                                       'demand_rate_bound': 19000,
                                       'demand_slope_lower': 250.0,
                                       'demand_slope_upper': 1125.0,
                                       'minimum_peak_revenue_rate': 32000.004410743713,
                                       'poisson_process': {'family': 'poisson', 'rate': 1}},
               'epoch_durations': ['70/569', '91/569', '74/569', '85/569', '80/569', '81/569', '88/569'],
               'size': 'medium'},
 'medium_02': {'instance_id': 'medium_02',
               'original_parameters': {'initial_inventory': 5000,
                                       'selling_horizon': 1,
                                       'price_lower': 5,
                                       'price_upper': 10,
                                       'shutoff_price': {'kind': 'finite', 'value': 20},
                                       'demand_rate_bound': 19000,
                                       'demand_slope_lower': 250.0,
                                       'demand_slope_upper': 1125.0,
                                       'minimum_peak_revenue_rate': 32000.018775463104,
                                       'poisson_process': {'family': 'poisson', 'rate': 1}},
               'epoch_durations': ['40/371', '51/371', '40/371', '89/742', '52/371', '50/371', '51/371', '85/742'],
               'size': 'medium'},
 'medium_03': {'instance_id': 'medium_03',
               'original_parameters': {'initial_inventory': 7000,
                                       'selling_horizon': 1,
                                       'price_lower': 5,
                                       'price_upper': 10,
                                       'shutoff_price': {'kind': 'finite', 'value': 20},
                                       'demand_rate_bound': 19000,
                                       'demand_slope_lower': 250.0,
                                       'demand_slope_upper': 1125.0,
                                       'minimum_peak_revenue_rate': 32000.033140182495,
                                       'poisson_process': {'family': 'poisson', 'rate': 1}},
               'epoch_durations': ['10/81', '71/567', '26/189', '13/81', '88/567', '13/81', '26/189'],
               'size': 'medium'},
 'medium_04': {'instance_id': 'medium_04',
               'original_parameters': {'initial_inventory': 6000,
                                       'selling_horizon': 1,
                                       'price_lower': 5,
                                       'price_upper': 10,
                                       'shutoff_price': {'kind': 'finite', 'value': 20},
                                       'demand_rate_bound': 19000,
                                       'demand_slope_lower': 250.0,
                                       'demand_slope_upper': 1125.0,
                                       'minimum_peak_revenue_rate': 32000.047504901886,
                                       'poisson_process': {'family': 'poisson', 'rate': 1}},
               'epoch_durations': ['35/261', '4/29', '40/261', '4/29', '35/261', '37/261', '14/87'],
               'size': 'medium'},
 'small_01': {'instance_id': 'small_01',
              'original_parameters': {'initial_inventory': 800,
                                      'selling_horizon': 1,
                                      'price_lower': 5,
                                      'price_upper': 10,
                                      'shutoff_price': {'kind': 'positive_infinity'},
                                      'demand_rate_bound': 1900,
                                      'demand_slope_lower': 25.0,
                                      'demand_slope_upper': 112.5,
                                      'minimum_peak_revenue_rate': 3200.000709295273,
                                      'poisson_process': {'family': 'poisson', 'rate': 1}},
              'epoch_durations': ['2/9', '4/15', '49/180', '43/180'],
              'size': 'small'},
 'small_02': {'instance_id': 'small_02',
              'original_parameters': {'initial_inventory': 900,
                                      'selling_horizon': 1,
                                      'price_lower': 5,
                                      'price_upper': 10,
                                      'shutoff_price': {'kind': 'positive_infinity'},
                                      'demand_rate_bound': 1900,
                                      'demand_slope_lower': 25.0,
                                      'demand_slope_upper': 112.5,
                                      'minimum_peak_revenue_rate': 3200.002145767212,
                                      'poisson_process': {'family': 'poisson', 'rate': 1}},
              'epoch_durations': ['20/93', '49/186', '17/62', '23/93'],
              'size': 'small'},
 'small_03': {'instance_id': 'small_03',
              'original_parameters': {'initial_inventory': 1000,
                                      'selling_horizon': 1,
                                      'price_lower': 5,
                                      'price_upper': 10,
                                      'shutoff_price': {'kind': 'positive_infinity'},
                                      'demand_rate_bound': 1900,
                                      'demand_slope_lower': 25.0,
                                      'demand_slope_upper': 112.5,
                                      'minimum_peak_revenue_rate': 3200.003582239151,
                                      'poisson_process': {'family': 'poisson', 'rate': 1}},
              'epoch_durations': ['40/179', '50/179', '40/179', '49/179'],
              'size': 'small'}}


def generate(seed, scale="large"):
    rng=np.random.default_rng(seed)
    d = copy.deepcopy(_MARKETS[f'{scale}_{slot(seed,scale)+1:02}'])
    d['calendar_seed']=seed

    p=d['original_parameters']
    a,b=p['price_lower'],p['price_upper']
    q=p['demand_rate_bound']/1900
    # The continuous uncertainty class is the original class, not this diagnostic set.
    curves=[]
    for _ in range(10000):
        B=float(rng.uniform(42,84)*q)
        C=float(rng.uniform(.12,1.35)*q)
        A=float(rng.uniform(1350,1790)*q)
        if A-B*b-C*b*b<=0:continue
        if not p['demand_slope_lower']<B+2*C*a<B+2*C*b<p['demand_slope_upper']:continue
        opt=min(b,max(a,(-B+np.sqrt(B*B+3*C*A))/(3*C)))
        if (A-B*opt-C*opt**2)*opt>p['minimum_peak_revenue_rate']:
            curves.append(dict(A=A,B=B,C=C))
        if len(curves)==8:break
    if len(curves)<8:raise ValueError('market bounds')
    n=len(d['epoch_durations'])+2
    weights=rng.integers(20,70,n)
    times=[F(int(x),int(weights.sum()))*F(str(p['selling_horizon'])) for x in weights]
    d.update(epoch_durations=list(map(str,times)),order_batch_units=[int(np.ceil(float(t)*p['demand_rate_bound'])) for t in times],price_interval=[a,b],shutoff_price=p['shutoff_price'],diagnostic_curves=curves,model='Continuous observation, nonparametric class in Assumption 1. For diagnostics only, D(p)=A-B*p-C*p^2 on the selling interval, zero at shutoff.')
    d['diagnostic_calendar']=d.pop('epoch_durations')
    d['diagnostic_order_batches']=d.pop('order_batch_units')
    return d,{}


PROBLEM = "P0522"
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
