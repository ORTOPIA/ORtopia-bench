"""P0045 individual personalization, including the finite membership data assumptions."""
AXES = {"person": (["个体"],"p.people"), "action": (["个性化行动"],"p.actions"),
        "group": (["人群分组"],"p.groups"), "slot": (["组内成员序号"],"d.size","group")}
FIELDS = {
    "size": ("组内成员人数","group","nat","fun g => (d.size g : ℝ)"),
    "member": ("组内成员对应的个体","group slot","index:person","d.member"),
    "gain": ("个体行动收益","person action","number","d.gain"),
    "resource": ("个体行动资源消耗","person action","number","d.resource"),
    "effect": ("个体行动效果","person action","number","d.effect"),
    "low": ("组内行动接触量下限","group action","number","d.low"),
    "high": ("组内行动接触量上限","group action","number","d.high"),
    "lower": ("组内总资源下限","group","number","d.lower"),
    "upper": ("组内总资源上限","group","number","d.upper"),
    "multiple": ("跨组接触率倍数","group group action","number","d.multiple"),
    "tolerance": ("跨组接触率容差","group group action","number","d.tolerance"),
    "ratio": ("跨组效果倍数","group group","number","d.ratio"),
    "slack": ("跨组效果容差","group group","number","d.slack"),
    "budget": ("个体可执行行动上限","person","number","d.budget"),
    "choice": ("个体行动分配比例","person action","number","x"),
}
ROWS = [
    ("membership","每组成员不重复","input","∀ g u v, d.member g u = d.member g v → u = v"),
    ("nonempty","参与跨组比较的分组非空","input","∀ g h, g ≠ h → 0 < (d.size g : ℝ)"),
    ("contacts","各组各项行动的接触量区间","constraint",
     "∀ g a, d.low g a ≤ P0045.contact d x g a ∧ P0045.contact d x g a ≤ d.high g a"),
    ("resource","各组总资源区间","constraint",
     "∀ g, d.lower g ≤ P0045.resource d x g ∧ P0045.resource d x g ≤ d.upper g"),
    ("contact-comparison","各组行动人均接触量比较","constraint",
     "∀ a g h, g ≠ h → (1 / P0045.scalar (d.size g)) * P0045.contact d x g a ≤ "
     "d.multiple g h a * ((1 / P0045.scalar (d.size h)) * P0045.contact d x h a) + d.tolerance g h a"),
    ("effect-comparison","各组人均效果比较","constraint",
     "∀ g h, g ≠ h → (1 / P0045.scalar (d.size g)) * P0045.effect d x g ≤ "
     "d.ratio g h * ((1 / P0045.scalar (d.size h)) * P0045.effect d x h) + d.slack g h"),
    ("limit","个体行动量上限","constraint","∀ i, Audit.total p.actions (x i) ≤ d.budget i"),
    ("box","行动分配比例在零到一之间","constraint","∀ i a, 0 ≤ x i a ∧ x i a ≤ 1"),
    ("objective","最大化总行动收益","objective","P0045.value d x"),
]


def personalization_profile(profile):
    symbols = {k:([m],s.split(),"decision" if k=="choice" else "input",sort,access)
               for k,(m,s,sort,access) in FIELDS.items()}
    rows = {tag:(kind,[m],term) for tag,m,kind,term in ROWS}
    lemmas = """theorem personSum (n : Nat) (f : Fin n → ℝ) : Audit.total n f = ∑ i, f i := by
  induction n with
  | zero => simp [Audit.total]
  | succ n ih => rw [Audit.total, ih, Fin.sum_univ_castSucc]
theorem personCard (n : Nat) : (P0045.scalar n : ℝ) = (n : ℝ) := by
  induction n with
  | zero => simp [P0045.scalar]
  | succ n ih => simp [P0045.scalar, ih]
"""
    inputs = """  change True ↔ _
  constructor
  · intro _
    refine ⟨d.noRepeat, ?_⟩
    intro g h hne
    exact_mod_cast d.posCompared g h hne
  · intro _
    trivial"""
    simple=("P0045.value","P0045.contact","P0045.resource","P0045.effect","personSum","personCard")
    dims = "(⟨1,1,1⟩ : Parameter)"
    data = ("⟨fun _ => 1,fun _ k => k,fun _ _ _ h => h,fun _ _ _ => Nat.zero_lt_succ 0,"
            "fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ _ => 0,fun _ _ => 1,"
            "fun _ => 0,fun _ => 1,fun _ _ _ => 1,fun _ _ _ => 0,"
            "fun _ _ => 1,fun _ _ => 0,fun _ => 1⟩")
    point = (dims, data, "(fun _ _ => (1 : ℝ))")
    return profile(AXES,symbols,rows,("WholeReference.model","P0045.Reference",*simple),(point,),
                   supporting_lemmas=lemmas,cover_proofs={"input":inputs},row_simp=simple)


def personalization_sample():
    def at(k,*idx): return ["at",k,*idx]
    def all_(variables,body):
        for v in reversed(variables):
            body=["all",v,{"g":"group","h":"group","a":"action","i":"person"}[v],body]
        return body
    def member(g,k): return at("member",g,k)
    def contact(g):
        return ["sumIn","k","slot",g,at("choice",member(g,"k"),"a")]
    def aggregated(field,g):
        m=member(g,"k")
        return ["sumIn","k","slot",g,["sum","a","action",["mul",at(field,m,"a"),at("choice",m,"a")]]]
    def box(x,low,high): return ["and",["le",low,x],["le",x,high]]
    def mean(g,term): return ["mul",["div",1,at("size",g)],term]
    def compare(lhs,factor,rhs,slack):
        return ["implies",["not",["idxEq","g","h"]],["le",lhs,["add",["mul",factor,rhs],slack]]]
    formulas=[
        all_("g",["allIn","u","slot","g",["allIn","v","slot","g",
                  ["implies",["idxEq",member("g","u"),member("g","v")],["idxEq","u","v"]]]]),
        all_("gh",["implies",["not",["idxEq","g","h"]],["lt",0,at("size","g")]]),
        all_("ga",box(contact("g"),at("low","g","a"),at("high","g","a"))),
        all_("g",box(aggregated("resource","g"),at("lower","g"),at("upper","g"))),
        all_("agh",compare(mean("g",contact("g")),at("multiple","g","h","a"),mean("h",contact("h")),at("tolerance","g","h","a"))),
        all_("gh",compare(mean("g",aggregated("effect","g")),at("ratio","g","h"),mean("h",aggregated("effect","h")),at("slack","g","h"))),
        all_("i",["le",["sum","a","action",at("choice","i","a")],at("budget","i")]),
        all_("ia",box(at("choice","i","a"),0,1)),
        ["sum","i","person",["sum","a","action",["mul",at("gain","i","a"),at("choice","i","a")]]],
    ]
    decls=[]
    for k,(m,axes,sort,_) in FIELDS.items():
        decl=dict(id=k,meaning=m,axes=axes.split(),kind="decision" if k=="choice" else "input",sort=sort)
        if k=="member": decl.update(sort="index",target_axis="person")
        decls.append(decl)
    return dict(version="formula-meaning-1",axes={k:v[0][0] for k,v in AXES.items()},symbols=decls,sense="max",
                formulas=[dict(id=f"r{i}",meaning=m,kind=kind,expr=term)
                          for i,((_,m,kind,_),term) in enumerate(zip(ROWS,formulas,strict=True))])
