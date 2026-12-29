"""Trusted coordinate and row profiles for native whole-reference submissions.

Field entries specify meanings, axes in reference order, input/decision, sort,
and a Lean accessor over p,d,x. Row text and code come from the referee.
"""
from dataclasses import dataclass, field


@dataclass(frozen=True)
class Profile:
    axes: dict
    symbols: dict
    rows: dict
    unfold: tuple
    witnesses: tuple = ()
    anchors: dict = field(default_factory=dict)
    supporting_lemmas: str = ""
    coordinate_model: str = "WholeReference.model"
    coordinate_certificate: str = ""
    compare_observation: str = ""
    cover_unfold: tuple = ()
    cover_proofs: dict = field(default_factory=dict)
    expand_witness_axes: bool = True
    row_simp: tuple = ()
    embeddings: dict = field(default_factory=dict)
    witness_simp: tuple = ()
    imports: tuple = ()
    source_shapes: dict = field(default_factory=dict)


def dispatch_profile():
    axes = {'G': (['发电机组'], 'p.generators'), 'K': (['单机停运情景'], 'p.outages')}
    symbols = {
        'c': (['共同需求'], [], 'input', 'number', 'd.demand'),
        'upper': (['机组容量'], ['G'], 'input', 'number', 'd.upper'),
        'q': (['发电二次系数'], ['G'], 'input', 'number', 'd.quadratic'),
        'linear': (['发电线性系数'], ['G'], 'input', 'number', 'd.linear'),
        'responder': (['响应机组'], [], 'input', 'index:G', 'd.responder'),
        'failed': (['故障停运机组'], ['K'], 'input', 'index:G', 'd.failed'),
        'Q': (['缺供二次系数'], [], 'input', 'number', 'd.shortageQuadratic'),
        'B': (['缺供线性系数'], [], 'input', 'number', 'd.shortageLinear'),
        'base': (['正常出力'], ['G'], 'decision', 'number', 'x.base'),
        'delta': (['故障响应调整量'], ['K'], 'decision', 'number', 'x.adjustment'),
        'shortage': (['故障缺供量'], ['K'], 'decision', 'number', 'x.shortage'),
    }
    rows = {
        'cases': ('input', ['故障集合非空'], '0 < (p.outages : ℝ)'),
        'domain': ('input', ['输入范围'], '0 ≤ d.demand ∧ '
            '(∀ i, 0 ≤ d.upper i ∧ 0 < d.quadratic i ∧ 0 ≤ d.linear i) ∧ '
            '0 < d.shortageQuadratic ∧ 0 ≤ d.shortageLinear ∧ '
            '(∀ j, d.failed j ≠ d.responder) ∧ (∀ j k, d.failed j = d.failed k → j = k)'),
        'capacity': ('constraint', ['正常出力上下限'],
                     '(∀ i, 0 ≤ x.base i) ∧ (∀ i, x.base i ≤ d.upper i)'),
        'balance': ('constraint', ['正常工况供需平衡'], '(∑ i, x.base i) = d.demand'),
        'outage': ('constraint', ['响应容量与故障供需平衡'],
                   '∀ j, 0 ≤ x.base d.responder + x.adjustment j ∧ '
                   'x.base d.responder + x.adjustment j ≤ d.upper d.responder ∧ '
                   '0 ≤ x.shortage j ∧ x.adjustment j + x.shortage j = x.base (d.failed j)'),
        'objective': ('objective', ['正常费用加故障平均缺供费'], 'WholeReference.cost d x'),
    }
    p = '(⟨2,1⟩ : Parameter)'
    data = '⟨1,fun _ => 1,fun _ => 1,fun _ => 0,1,fun _ => 0,10,3⟩'
    points = tuple((p, data, plan) for plan in (
        '⟨fun i => if i = 0 then 1 else 0,fun _ => 0,fun _ => 1⟩',
        '⟨fun i => if i = 0 then 1 else 0,fun _ => 1,fun _ => 0⟩',
        '⟨fun _ => 0,fun _ => 0,fun _ => 0⟩'))
    return Profile(axes, symbols, rows, ('WholeReference.model', 'WholeReference.accepts',
                   'WholeReference.feasible', 'WholeReference.cost', 'WholeReference.G',
                   'WholeReference.K', 'forall_and'), points)


PROFILES = {"P0210": dispatch_profile()}

from .tables import registered_profiles
PROFILES.update(registered_profiles(Profile))
from .submit_menus import menu_profile
PROFILES["P0111"] = menu_profile(Profile)
from .submit_relief import relief_profile
PROFILES["P0310"] = relief_profile(Profile)
from .submit_robots import robot_profile
PROFILES["P0347"] = robot_profile(Profile)
from .submit_ac import ac_profile
PROFILES["P0176"] = ac_profile(Profile)
from .submit_rideshare import rideshare_profile
PROFILES["P0115"] = rideshare_profile(Profile)
from .submit_storage import storage_profile
PROFILES["P0062"] = storage_profile(Profile)
from .submit_hubs import hub_profile
PROFILES["P0063"] = hub_profile(Profile)
from .submit_electric_dispatch import electric_profile
PROFILES["P0451"] = electric_profile(Profile)
from .submit_personalization import personalization_profile
PROFILES["P0045"] = personalization_profile(Profile)
from .submit_wildfire import wildfire_profile
PROFILES["P0201"] = wildfire_profile(Profile)
from .submit_acquisition import acquisition_profile
PROFILES["P0044"] = acquisition_profile(Profile)
from .submit_portfolio import portfolio_profile
PROFILES["P0074"] = portfolio_profile(Profile)
from .submit_assortment import assortment_profile
PROFILES["P0095"] = assortment_profile(Profile)
from .submit_surgery import surgery_profile
PROFILES["P0012"] = surgery_profile(Profile)
from .submit_mines import mine_profile
PROFILES["P0215"] = mine_profile(Profile)
from .submit_drone_profit import drone_profile
PROFILES["P0039"] = drone_profile(Profile)
from .submit_scenario_schedule import schedule_profile
PROFILES["P0079"] = schedule_profile(Profile)
from .submit_transit_reroute import reroute_profile
PROFILES["P0077"] = reroute_profile(Profile)

from .submit_drone_bases import drone_profile as drone_base_profile
PROFILES["P0018"] = drone_base_profile(Profile)
from .submit_gas import gas_profile
PROFILES["P0213"] = gas_profile(Profile)
from .submit_relay_network import relay_profile
PROFILES["P0164"] = relay_profile(Profile)
