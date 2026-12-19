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
    parts = ("第一台机组", "第二台机组", "第三台机组")
    symbols = {}
    for group, stem, label in (("正常", "base", "正常"), ("故障", "outage", "故障")):
        for n, subscript in enumerate("₁₂₃"):
            key = stem + subscript
            symbols[key] = ([parts[n] + label + "出力", label + "工况" + parts[n] + "发电出力"],
                            [], "decision", "number", "x." + key)
    symbols["shortage"] = (["故障缺供量", "故障工况的缺供量"], [], "decision", "number", "x.shortage")
    symbols["adjustment"] = (["响应调整量", "第三台机组故障调整量"], [], "decision", "number", "x.adjustment")
    rows = {}
    for n, t in enumerate("₁₂₃"):
        rows["base-" + str(n+1)] = ("constraint", [parts[n]+"正常出力上下限"],
                                     f"0 ≤ x.base{t} ∧ x.base{t} ≤ " + ("1" if n<2 else "1 / 4"))
    for key, text, term in [
            ("base-balance", "正常工况供需平衡", "x.base₁ + x.base₂ + x.base₃ = 1"),
            ("outage-one", "故障时第一台机组停机", "x.outage₁ = 0"),
            ("outage-two", "第二台机组保持正常出力", "x.outage₂ = x.base₂"),
            ("recourse", "第三台机组按调整量响应", "x.outage₃ = x.base₃ + x.adjustment"),
            ("outage-three", "第三台机组故障出力上下限", "0 ≤ x.outage₃ ∧ x.outage₃ ≤ 1 / 4"),
            ("shortage-domain", "缺供非负", "0 ≤ x.shortage"),
            ("outage-balance", "故障工况供需平衡", "x.outage₁ + x.outage₂ + x.outage₃ + x.shortage = 1")]:
        rows[key] = ("constraint", [text], term)
    rows["objective"] = ("objective", ["发电及缺供总费用"], "WholeReference.cost x")
    return Profile({}, symbols, rows, ("WholeReference.model", "WholeReference.cost", "WholeReference.feasible"),
                   (("()", "()", "(⟨1, 0, 0, 0, 0, 0, 1, 0⟩ : WholeReference.Dispatch)"),
                    ("()", "()", "(⟨0, 1, 0, 0, 1, 0, 0, 0⟩ : WholeReference.Dispatch)"),
                    ("()", "()", "(⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : WholeReference.Dispatch)")))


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
