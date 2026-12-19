"""P0077 demand-sensitive rerouting and its six signed sensitivity components."""
from copy import deepcopy

AXES = {"period":(["出发时段"],"p.times"),"pair":(["乘客起终点对"],"p.odPairs"),
        "path":(["该起终点对的替代路径"],"p.paths","pair"),
        "direction":(["需求偏差方向"],"p.directions"),"group":(["波动影响记录组"],"6")}
FIELDS = {
    "nominal":("名义客运需求","period pair","fun t k => d.nominal (t,k)"),
    "upper":("各项需求上限","period pair","fun t k => d.upper (t,k)"),
    "lower":("各项需求下限","period pair","fun t k => d.lower (t,k)"),
    "timeUpper":("时段总需求上限","period","d.timeUpper"),
    "timeLower":("时段总需求下限","period","d.timeLower"),
    "aggregate":("从单项需求汇总到时段总量的系数","period period pair","fun t u h => d.aggregate t (u,h)"),
    "dev":("各项需求的偏差系数","period pair direction","fun u h j => d.deviation (u,h) j"),
    "response":("各路径针对各项需求的响应系数","period pair path period pair",
                "fun t k r u h => d.response t k r (u,h)"),
    "radius":("需求置信半径","","d.radius"),
    "totalRatio":("总需求比例因子","","d.totalRatio"),
    "refFlow":("参考路径流量","period pair path","d.referenceFlow"),
    "marginal":("参考流量处的边际出行费用","period pair path","d.marginal"),
    "reference":("参考总出行时间","","d.referenceCost"),
    "share":("各组合的路径推荐比例","period pair path","x.share"),
    "odUp":("单项需求上限权重","period pair","fun t k => x.odUpper (t,k)"),
    "odLow":("单项需求下限权重","period pair","fun t k => x.odLower (t,k)"),
    "tUp":("时段总量上限权重","period","x.timeUpper"),
    "tLow":("时段总量下限权重","period","x.timeLower"),
    "total":("总需求权重","","x.totalWeight"),
    "effect":("六组有符号的波动影响记录","group direction","x.sensitivity"),
}
OUTPUTS = {"share","odUp","odLow","tUp","tLow","total","effect"}
INDEX = {"t":"period","u":"period","h":"pair","k":"pair","r":"path","j":"direction","a":"group"}


def at(key,*indices):
    return ["at",key,*indices]


def bind(op,indices,term):
    for i in reversed(indices):
        term = [op+"In",i,"path","k",term] if i=="r" else [op,i,INDEX[i],term]
    return term


def times(a,b):
    return ["mul",a,b]


def plus(*terms):
    first,*tail = terms
    for term in tail:
        first = ["add",first,term]
    return first


def formulas():
    def su(keys,term): return bind("sum",keys,term)
    def eff(k): return at("effect",["indexConst","group",k],"j")
    dev = at("dev","u","h","j")
    nom = at("nominal","u","h")
    agg = at("aggregate","t","u","h")
    aggdev = su("uh",times(agg,dev))
    aggnom = su("uh",times(agg,nom))
    share = at("share","t","k","r")
    rows = {}
    def put(key,meaning,indices,term,kind="constraint"):
        rows[key] = (kind,[meaning],bind("all",indices,term))
    put("radius","置信半径非负","",["le",0,at("radius")],"input")
    for k,key,label,var in [(1,"odUp","单项需求上限权重的偏差贡献","odUp"),(2,"odLow","单项需求下限权重的反向偏差贡献","odLow"),
                            (3,"timeUp","时段上限权重的汇总偏差贡献","tUp"),(4,"timeLow","时段下限权重的反向汇总偏差贡献","tLow")]:
        expr = su("uh",times(dev,at(var,"u","h"))) if k<3 else su("t",times(aggdev,at(var,"t")))
        put(key,label,"j",["eq",eff(k),expr if k%2 else ["sub",0,expr]])
    put("aggregateEffect","总需求权重的偏差贡献","j",["eq",eff(5),times(su("uh",dev),at("total"))])
    pathdev = su("uh",times(at("response","t","k","r","u","h"),dev))
    put("balance","六组影响的逐方向平衡","j",["eq",su("a",at("effect","a","j")),su("tkr",times(pathdev,share))])
    for var,name in [("odUp","单项需求上限权重非负"),("odLow","单项需求下限权重非负"),
                     ("tUp","时段总量上限权重非负"),("tLow","时段总量下限权重非负"),("total","总需求权重非负")]:
        keys = "uh" if var.startswith("od") else "t" if var!="total" else ""
        put(var+"Domain",name,keys,["le",0,at(var,*keys)])
    put("conserve","每个时段每对起终点的路径比例之和为一","tk",["eq",su("r",share),1])
    put("lowerShare","路径推荐比例非负","tkr",["le",0,share])
    put("upperShare","路径推荐比例至多为一","tkr",["le",share,1])
    path = su("tkr",times(at("marginal","t","k","r"),["sub",times(at("nominal","t","k"),share),at("refFlow","t","k","r")]))
    radiusCost = times(at("radius"),["sqrt",su("j",["powNat",eff(0),2])])
    odCost = su("uh",plus(times(["sub",at("upper","u","h"),nom],at("odUp","u","h")),
                          times(["sub",nom,at("lower","u","h")],at("odLow","u","h"))))
    tCost = su("t",plus(times(["sub",at("timeUpper","t"),aggnom],at("tUp","t")),
                       times(["sub",aggnom,at("timeLower","t")],at("tLow","t"))))
    totalCost = times(times(["sub",at("totalRatio"),1],su("uh",nom)),at("total"))
    put("objective","参考成本、路径线性化与稳健需求权重的总成本","",
        plus(path,radiusCost,odCost,tCost,totalCost,at("reference")),"objective")
    return rows


LEMMA = """
namespace TransitScore
def byPeriod {p : Parameter} (d : Input p) (t : H p) (j : J p) :=
  ∑ i, d.aggregate t i * d.deviation i j
def nominal {p : Parameter} (d : Input p) (t : H p) :=
  ∑ i, d.aggregate t i * d.nominal i
def norm {p : Parameter} (f : J p → ℝ) :=
  Classical.epsilon (fun v : ℝ => 0 ≤ v ∧ v*v = ∑ j, (f j)^2)
theorem norm_eq {p : Parameter} (f : J p → ℝ) : norm f = Real.sqrt (∑ j, (f j)^2) := by
  have hn : 0 ≤ ∑ j, (f j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : 0 ≤ norm f ∧ norm f * norm f = ∑ j, (f j)^2 :=
    @Classical.epsilon_spec ℝ (fun v => 0 ≤ v ∧ v*v = ∑ j, (f j)^2)
      ⟨_,Real.sqrt_nonneg _,by simpa only [← sq] using Real.sq_sqrt hn⟩
  nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (∑ j, (f j)^2)]
end TransitScore
"""


def reroute_profile(profile):
    symbols = {k:([label],axes.split(),"decision" if k in OUTPUTS else "input","number",access)
               for k,(label,axes,access) in FIELDS.items()}
    dims = "(⟨1,1,0,fun _ => 1⟩ : Parameter)"
    def case(r):
        return (f"⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,"
                f"fun _ _ => 0,fun _ _ _ _ => 0,{r},1,fun _ _ _ => 0,fun _ _ _ => 0,4⟩")
    plan = "⟨fun _ _ _ => 1,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0,fun _ _ => 0⟩"
    ag = "(∀ j, x.sensitivity 1 j = (∑ i,d.deviation i j*x.odUpper i) ∧ x.sensitivity 2 j = -(∑ i,d.deviation i j*x.odLower i) ∧ x.sensitivity 3 j=(∑ t,TransitScore.byPeriod d t j*x.timeUpper t) ∧ x.sensitivity 4 j= -(∑ t,TransitScore.byPeriod d t j*x.timeLower t) ∧ x.sensitivity 5 j=(∑ i,d.deviation i j)*x.totalWeight ∧ (∑ a,x.sensitivity a j)=∑ t, ∑ k, ∑ r, (∑ i,d.response t k r i*d.deviation i j)*x.share t k r) ∧ "
    domains = "(∀ i,0≤x.odUpper i ∧ 0≤x.odLower i) ∧ (∀ t,0≤x.timeUpper t ∧ 0≤x.timeLower t) ∧ 0≤x.totalWeight ∧ (∀ t k,(∑ r,x.share t k r)=1) ∧ (∀ t k r,0≤x.share t k r ∧ x.share t k r≤1)"
    proof = ("  change ("+ag+domains+") ↔ _\n  simp only ["+
             ",".join("gold"+str(i) for i in range(1,15))+
             ",TransitScore.byPeriod,Fintype.sum_prod_type,Prod.forall,forall_and,zero_sub,and_assoc]")
    value = ("(∑ t,∑ k,∑ r,d.marginal t k r*(d.nominal (t,k)*x.share t k r-d.referenceFlow t k r)) + "
             "d.radius*TransitScore.norm (x.sensitivity 0) + (∑ i,((d.upper i - d.nominal i)*x.odUpper i+(d.nominal i-d.lower i)*x.odLower i)) + "
             "(∑ t,((d.timeUpper t-TransitScore.nominal d t)*x.timeUpper t+(TransitScore.nominal d t-d.timeLower t)*x.timeLower t)) + "
             "(d.totalRatio-1)*(∑ i,d.nominal i)*x.totalWeight + d.referenceCost")
    return profile(AXES,symbols,formulas(),("WholeReference.model",),
                   ((dims,case("1"),plan),),supporting_lemmas=LEMMA,
                   imports=("Mathlib.Data.Real.Sqrt",),cover_proofs={"constraint":proof,
                   "objective":"  change "+value+" = _\n  simp only [gold15,TransitScore.norm_eq,TransitScore.nominal,Fintype.sum_prod_type]"},
                   witness_simp=("Fintype.sum_prod_type","Real.sqrt_zero"))


def reroute_sample():
    return dict(version="formula-meaning-1",sense="min",axes={k:v[0][0] for k,v in AXES.items()},
                symbols=[dict(id=k,meaning=m,axes=a.split(),kind="decision" if k in OUTPUTS else "input",sort="number")
                         for k,(m,a,_) in FIELDS.items()],formulas=[dict(id=f"rule{i}",kind=kind,meaning=m[0],expr=deepcopy(e))
                         for i,(kind,m,e) in enumerate(formulas().values())])
