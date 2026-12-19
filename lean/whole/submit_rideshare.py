"""P0115 12-stage MDP with a fixed table of 216 regional price/wage actions."""
AXES = {"stage":("小时决策阶段","12"), "regime":("需求与车辆状态组合","9"), "action":("区域价格工资组合","216")}
FIELDS = {
    "reward": ("期望净收益","stage regime action","input","d.reward"),
    "next": ("下一非终止状态概率","stage regime action stage regime","input","d.next"),
    "terminal": ("进入终止状态概率","stage regime action","input","d.terminal"),
    "initial": ("初始状态分布","regime","input","d.initial"),
    "policy": ("状态下的行动概率","stage regime action","decision","x.policy"),
    "value": ("状态延续价值","stage regime","decision","x.continuation"),
}


def rideshare_profile(profile):
    axes = {k:([meaning],n) for k,(meaning,n) in AXES.items()}
    fields = {k:([meaning],axis.split(),kind,"number",access) for k,(meaning,axis,kind,access) in FIELDS.items()}
    rows = {}
    for kind, group in [
        ("input", [
            ("initial-domain","初始状态概率非负","∀ s, 0 ≤ d.initial s"),
            ("initial-sum","初始状态概率之和为一","(∑ s, d.initial s) = 1"),
            ("terminal-domain","终止概率非负","∀ t s a, 0 ≤ d.terminal t s a"),
            ("terminal-time","末阶段前终止概率为零","∀ t s a, t.val + 1 < 12 → d.terminal t s a = 0"),
            ("transition-domain","非终止转移概率非负","∀ t s a u k, 0 ≤ d.next t s a u k"),
            ("next-stage","只转移到下一小时","∀ t s a u k, u.val ≠ t.val+1 → d.next t s a u k = 0"),
            ("kernel","每个状态行动对转移概率之和为一","∀ t s a, (∑ u, ∑ k, d.next t s a u k) + d.terminal t s a = 1")]),
        ("constraint", [
            ("policy-domain","行动概率非负","∀ t s a, 0 ≤ x.policy t s a"),
            ("policy-sum","每状态行动概率之和为一","∀ t s, (∑ a, x.policy t s a) = 1"),
            ("bellman","每个非终止状态满足贝尔曼等式","∀ t s, x.continuation t s = ∑ a, x.policy t s a * "
             "(d.reward t s a + (97 / 100 : ℝ) * ∑ u, ∑ k, d.next t s a u k * x.continuation u k)")]),
        ("objective", [("objective","初始分布加权的总收益","∑ s, d.initial s * x.continuation 0 s")])]:
        for tag,meaning,term in group:
            rows[tag] = kind,[meaning],term
    lemmas = """theorem nativeStageZeroNat (t : Hour) : t.val = 0 ↔ t = 0 := by
  constructor
  · intro h; apply Fin.ext; exact h
  · rintro rfl; rfl
theorem nativeStageZero (t : Hour) : ((t.val : ℝ) = 0) ↔ t = 0 := by
  constructor
  · intro h; apply Fin.ext; exact Nat.cast_eq_zero.mp h
  · rintro rfl; simp
theorem nativeClockLt (t : Hour) : ((t.val : ℝ) + 1 < 12) ↔ t.val+1 < 12 := by exact_mod_cast Iff.rfl
theorem nativeClockEq (t u : Hour) : ((u.val : ℝ) = (t.val : ℝ)+1) ↔ u.val=t.val+1 := by
  exact_mod_cast Iff.rfl
noncomputable def emptyRideData : Input () :=
  ⟨Fintype.equivOfCardEq (by simp), fun _ _ _ => 0,fun _ _ _ _ _ => 0,fun _ _ _ => 0,fun _ => 0⟩
"""
    return profile(axes,fields,rows,("WholeReference.model","WholeReference.legal","WholeReference.feasible",
                   "nativeStageZero","nativeStageZeroNat","nativeClockLt","nativeClockEq","forall_and","emptyRideData"),
                   (("()", "emptyRideData", "(⟨fun _ _ _ => 0,fun _ _ => 0⟩ : Decision ())"),),
                   supporting_lemmas=lemmas,expand_witness_axes=False)


def rideshare_sample():
    def at(key,*idx): return ["at",key,*idx]
    dims=dict(t="stage",u="stage",a="action",s="regime",k="regime")
    def bind(op, idx, body):
        for i in reversed(idx):
            body = [op,i,dims[i],body]
        return body
    def all_(indices, body): return bind("all",indices,body)
    def total(indices, body): return bind("sum",indices,body)
    terminal=at("terminal","t","s","a")
    kernel=at("next","t","s","a","u","k")
    policy=at("policy","t","s","a")
    next_time=["add",["indexValue","t"],1]
    rows=[
        ("初始状态概率非负",all_("s",["le",0,at("initial","s")])),
        ("初始状态概率之和为一",["eq",total("s",at("initial","s")),1]),
        ("终止概率非负",all_("tsa",["le",0,terminal])),
        ("末阶段前终止概率为零",all_("tsa",["implies",["lt",next_time,["size","stage"]],["eq",terminal,0]])),
        ("非终止转移概率非负",all_("tsauk",["le",0,kernel])),
        ("只转移到下一小时",all_("tsauk",["implies",["not",["eq",["indexValue","u"],next_time]],["eq",kernel,0]])),
        ("每个状态行动对转移概率之和为一",all_("tsa",["eq",["add",total("uk",kernel),terminal],1])),
        ("行动概率非负",all_("tsa",["le",0,policy])),
        ("每状态行动概率之和为一",all_("ts",["eq",total("a",policy),1])),
    ]
    future=total("uk",["mul",kernel,at("value","u","k")])
    q=["add",at("reward","t","s","a"),["mul",["rat",97,100],future]]
    rows.append(("每个非终止状态满足贝尔曼等式",all_("ts",["eq",at("value","t","s"),total("a",["mul",policy,q])])))
    first=total("t",["ifProp",["eq",["indexValue","t"],0],at("value","t","s"),0])
    rows.append(("初始分布加权的总收益",total("s",["mul",at("initial","s"),first])))
    return dict(version="formula-meaning-1",axes={k:v[0] for k,v in AXES.items()},sense="max",
                symbols=[dict(id=k,meaning=m,axes=a.split(),kind=g,sort="number") for k,(m,a,g,_) in FIELDS.items()],
                formulas=[dict(id=f"r{i}",meaning=m,expr=expr,kind="input" if i<7 else "constraint" if i<10 else "objective")
                          for i,(m,expr) in enumerate(rows)])
