"""P0176 full rectangular AC-OPF, including both independent branch-flow equalities."""
from pathlib import Path


INPUTS = {
    "generator": ("发电机母线标记", "bus", "bool", "d.generator"),
    "start": ("有向支路的第一端点", "edge bus", "prop", "fun a i => d.fromBus a = i"),
    "end": ("有向支路的第二端点", "edge bus", "prop", "fun a i => d.toBus a = i"),
}
for key,label,axes in [
    ("demandP","有功需求","bus"), ("demandQ","无功需求","bus"), ("shuntG","有功并联导纳系数","bus"),
    ("shuntH","无功并联导纳系数","bus"), ("conductance","支路导电系数","edge"), ("susceptance","支路电纳系数","edge"),
    ("thermal","支路热限值","edge"), ("minAngleTangent","角度下界正切值","edge"), ("maxAngleTangent","角度上界正切值","edge"),
    ("lowerP","有功发电下界","bus"), ("upperP","有功发电上界","bus"), ("lowerQ","无功发电下界","bus"), ("upperQ","无功发电上界","bus"),
    ("lowerV","电压幅值下界","bus"), ("upperV","电压幅值上界","bus"), ("quadratic","第一成本系数","bus"),
    ("linear","第二成本系数","bus"), ("fixed","固定成本项","bus")]:
    INPUTS[key] = label,axes,"number","d."+key

OUTPUTS = {
    "p": ("有功出力","bus","number","x.plan.generateP"), "q": ("无功出力","bus","number","x.plan.generateQ"),
    "real": ("母线电压实部","bus","number","x.plan.realV"), "imag": ("母线电压虚部","bus","number","x.plan.imagV"),
    "active": ("有向支路有功潮流","edge","number","x.active"), "reactive": ("有向支路无功潮流","edge","number","x.reactive"),
}


def ac_profile(profile):
    axes = {"edge": (["有向支路"],"p.branches"), "bus": (["母线"],"p.buses")}
    fields = {k: ([label], order.split(), category, sort, access)
              for category,group in (("input",INPUTS),("decision",OUTPUTS)) for k,(label,order,sort,access) in group.items()}
    rows = {"convex-cost": ("input", ["发电母线第一成本系数非负"], "∀ i, d.generator i = true → 0 ≤ d.quadratic i")}
    for tag,meaning,expr in [
        ("p-balance","母线有功平衡","∀ i, x.plan.generateP i - d.demandP i = d.shuntG i * magnitudeSq x.plan i + ∑ a, if d.fromBus a = i then x.active a else 0"),
        ("q-balance","母线无功平衡","∀ i, x.plan.generateQ i - d.demandQ i = -d.shuntH i * magnitudeSq x.plan i + ∑ a, if d.fromBus a = i then x.reactive a else 0"),
        ("p-flow","支路有功潮流定义","∀ a, x.active a = flowP d x.plan a"),
        ("q-flow","支路无功潮流定义","∀ a, x.reactive a = flowQ d x.plan a"),
        ("thermal","有功无功潮流满足热限","∀ a, (x.active a)^2 + (x.reactive a)^2 ≤ (d.thermal a)^2"),
        ("p-lower","有功发电出力下界","∀ i, d.generator i = true → d.lowerP i ≤ x.plan.generateP i"),
        ("p-upper","有功发电出力上界","∀ i, d.generator i = true → x.plan.generateP i ≤ d.upperP i"),
        ("q-lower","无功发电出力下界","∀ i, d.generator i = true → d.lowerQ i ≤ x.plan.generateQ i"),
        ("q-upper","无功发电出力上界","∀ i, d.generator i = true → x.plan.generateQ i ≤ d.upperQ i"),
        ("p-inactive","非发电母线有功出力为零","∀ i, ¬ d.generator i = true → x.plan.generateP i = 0"),
        ("q-inactive","非发电母线无功出力为零","∀ i, ¬ d.generator i = true → x.plan.generateQ i = 0"),
        ("v-lower","电压幅值平方下界","∀ i, (d.lowerV i)^2 ≤ magnitudeSq x.plan i"),
        ("v-upper","电压幅值平方上界","∀ i, magnitudeSq x.plan i ≤ (d.upperV i)^2"),
        ("angle-lower","交叉乘积差角度下界","∀ a, d.minAngleTangent a * dotV d x.plan a ≤ crossV d x.plan a"),
        ("angle-upper","交叉乘积差角度上界","∀ a, crossV d x.plan a ≤ d.maxAngleTangent a * dotV d x.plan a"),
        ("nonnegative-dot","同向乘积和非负","∀ a, 0 ≤ dotV d x.plan a"),
    ]:
        rows[tag] = "constraint",[meaning],expr
    rows["objective"] = ("objective",["发电总费用"],"(WholeReference.model p).value d x.plan")
    includes = Path(__file__).with_name("submit_ac_reference.lean").read_text(encoding="utf-8")
    # Two generators at unit active output supply their own loads. An explicit
    # zero-flow branch connects distinct buses; each has unit marginal cost.
    data = ["fun _ => true", "fun _ => 0", "fun _ => 1", "fun _ => 1", *["fun _ => 0"]*8,
            "fun _ => 0","fun _ => 1","fun _ => 0","fun _ => 1","fun _ => 0","fun _ => 1",
            "fun _ => 0","fun _ => 1","fun _ => 0"]
    point = ("(⟨2,1⟩ : Parameter)", "⟨"+",".join(data)+"⟩",
             "(⟨⟨fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0⟩,fun _ => 0,fun _ => 0⟩ : ACExpanded.Raw ⟨2,1⟩)")
    row_coverage = """  constructor
  · rintro ⟨⟨gen, voltage, pb, qb, edge⟩, fp, fq⟩
    have running (i : Bus p) (hi : d.generator i = true) :
        d.lowerP i ≤ x.plan.generateP i ∧ x.plan.generateP i ≤ d.upperP i ∧
        d.lowerQ i ≤ x.plan.generateQ i ∧ x.plan.generateQ i ≤ d.upperQ i := by
      simpa [hi] using gen i
    have stopped (i : Bus p) (hi : ¬ d.generator i = true) :
        x.plan.generateP i = 0 ∧ x.plan.generateQ i = 0 := by
      simpa [hi] using gen i
    exact ⟨pb, qb, fp, fq, fun a => (edge a).1,
      fun i h => (running i h).1, fun i h => (running i h).2.1,
      fun i h => (running i h).2.2.1, fun i h => (running i h).2.2.2,
      fun i h => (stopped i h).1, fun i h => (stopped i h).2,
      fun i => (voltage i).1, fun i => (voltage i).2,
      fun a => (edge a).2.1, fun a => (edge a).2.2.1, fun a => (edge a).2.2.2⟩
  · rintro ⟨pb, qb, fp, fq, heat, pl, pu, ql, qu, pz, qz, vl, vu, al, au, dn⟩
    refine ⟨⟨?_, fun i => ⟨vl i, vu i⟩, pb, qb, fun a => ⟨heat a, al a, au a, dn a⟩⟩, fp, fq⟩
    intro i
    split <;> rename_i h
    · exact ⟨pl i h, pu i h, ql i h, qu i h⟩
    · exact ⟨pz i h, qz i h⟩"""
    return profile(axes,fields,rows,("ACExpanded.expanded","ACExpanded.rows","WholeReference.model","WholeReference.legal",
                   "WholeReference.flowP","WholeReference.flowQ","WholeReference.magnitudeSq","WholeReference.dotV",
                   "WholeReference.crossV","pow_two"),
                   (point,),supporting_lemmas=includes,coordinate_model="ACExpanded.expanded",
                   coordinate_certificate="ACExpanded.bridge",
                   compare_observation="change y.plan = WITNESS.plan at hp; cases y; simp only at hp; subst_vars",
                   cover_unfold=("ACExpanded.expanded","ACExpanded.rows","WholeReference.model","WholeReference.legal",
                                 "ite_prop_iff_and","forall_and","imp_and"),
                   cover_proofs={"constraint": row_coverage})


def ac_sample():
    def at(k, *idx): return ["at",k,*idx]
    def add(a,b): return ["add",a,b]
    def mul(a,b): return ["mul",a,b]
    def sub(a,b): return ["sub",a,b]
    def sq(t): return mul(t,t)
    def edge(k): return at(k,"a")
    def bus(k): return at(k,"i")
    def endpoint(which,field):
        return ["sum","v","bus",["ifProp",at(which,"a","v"),at(field,"v"),0]]
    vr,vi,tr,ti = [endpoint(side,k) for side in ("start","end") for k in ("real","imag")]
    v = add(sq(bus("real")),sq(bus("imag")))
    first_v = add(sq(vr),sq(vi))
    dot = add(mul(vr,tr),mul(vi,ti))
    cross = sub(mul(tr,vi),mul(vr,ti))
    g,b = edge("conductance"),edge("susceptance")
    def outgoing(k):
        return ["sum","a","edge",["ifProp",at("start","a","i"),edge(k),0]]
    gen = ["eq",bus("generator"),["bool",True]]
    rows = [
        ("发电母线第一成本系数非负","i",["implies",gen,["le",0,bus("quadratic")]]),
        ("母线有功平衡","i",["eq",sub(bus("p"),bus("demandP")),add(mul(bus("shuntG"),v),outgoing("active"))]),
        ("母线无功平衡","i",["eq",sub(bus("q"),bus("demandQ")),add(mul(sub(0,bus("shuntH")),v),outgoing("reactive"))]),
        ("支路有功潮流定义","a",["eq",edge("active"),add(mul(sub(0,g),sub(first_v,dot)),mul(b,cross))]),
        ("支路无功潮流定义","a",["eq",edge("reactive"),add(mul(b,sub(first_v,dot)),mul(g,cross))]),
        ("有功无功潮流满足热限","a",["le",add(sq(edge("active")),sq(edge("reactive"))),sq(edge("thermal"))]),
        ("有功发电出力下界","i",["implies",gen,["le",bus("lowerP"),bus("p")]]),
        ("有功发电出力上界","i",["implies",gen,["le",bus("p"),bus("upperP")]]),
        ("无功发电出力下界","i",["implies",gen,["le",bus("lowerQ"),bus("q")]]),
        ("无功发电出力上界","i",["implies",gen,["le",bus("q"),bus("upperQ")]]),
        ("非发电母线有功出力为零","i",["implies",["not",gen],["eq",bus("p"),0]]),
        ("非发电母线无功出力为零","i",["implies",["not",gen],["eq",bus("q"),0]]),
        ("电压幅值平方下界","i",["le",sq(bus("lowerV")),v]), ("电压幅值平方上界","i",["le",v,sq(bus("upperV"))]),
        ("交叉乘积差角度下界","a",["le",mul(edge("minAngleTangent"),dot),cross]),
        ("交叉乘积差角度上界","a",["le",cross,mul(edge("maxAngleTangent"),dot)]),
        ("同向乘积和非负","a",["le",0,dot]),
    ]
    formulas = [dict(id=f"a{i}",meaning=m,kind="input" if i==0 else "constraint",
                     expr=["all",v,"bus" if v=="i" else "edge",body]) for i,(m,v,body) in enumerate(rows)]
    value = add(add(mul(bus("quadratic"),sq(bus("p"))),mul(bus("linear"),bus("p"))),bus("fixed"))
    formulas.append(dict(id="value",meaning="发电总费用",kind="objective",expr=["sum","i","bus",["ifProp",gen,value,0]]))
    symbols = [dict(id=k,meaning=label,axes=order.split(),kind=kind,sort=sort)
               for kind,group in (("input",INPUTS),("decision",OUTPUTS)) for k,(label,order,sort,_) in group.items()]
    return dict(version="formula-meaning-1",axes={"bus":"母线","edge":"有向支路"},sense="min",symbols=symbols,formulas=formulas)
