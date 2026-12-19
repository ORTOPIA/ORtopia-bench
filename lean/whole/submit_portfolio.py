"""P0074 robust portfolio, SOCP with independently supplied feasible sets."""
from copy import deepcopy

AXES={"sample":(["市场观察样本"],"p.samples"),"feature":(["市场特征坐标"],"p.observationDim"),
      "asset":(["投资配置坐标"],"p.allocationDim")}
FIELDS={
    "obs":("已观测市场特征","sample feature","number"),"returns":("样本资产收益","sample asset","number"),
    "query":("查询市场特征","feature","number"),"allowed":("允许的投资配置向量集合","","real-vector-set:asset"),
    "rangeB":("允许的收益阈值集合","","real-set"),"rho":("半径成本系数","","number"),
    "eps":("邻域质量参数","","number"),"eta":("均值方差的权衡系数","","number"),
    "a":("投资配置分量","asset","number"),"b":("选择的收益阈值","","number"),
    "lam":("非负对偶乘子","","number"),"v":("自由对偶变量","","number"),
    "eval":("样本目标上界辅助变量","sample","number"),"link":("样本锥连接辅助变量","sample","number"),
    "w":("单位区间锥辅助变量","","number"),
}
OUTPUTS={"a","b","lam","v","eval","link","w"}

LEMMAS="""namespace PortfolioScore
noncomputable def root (v : ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, 0 ≤ r ∧ r*r = v then Classical.choose h else 0

theorem root_eq (v : ℝ) : root v = Real.sqrt v := by
  classical
  unfold root
  split
  next h =>
    obtain ⟨hp,hq⟩ := Classical.choose_spec h
    have hv : 0 ≤ v := hq ▸ mul_self_nonneg _
    exact ((Real.sqrt_eq_iff_mul_self_eq hv hp).mpr hq).symm
  next h =>
    by_cases hv : 0 ≤ v
    · exact (h ⟨Real.sqrt v, Real.sqrt_nonneg v, Real.mul_self_sqrt hv⟩).elim
    · exact (Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hv)).symm

theorem finiteSum (n : Nat) (f : Fin n → ℝ) : Audit74.total n f = ∑ i, f i := by
  induction n with
  | zero => simp [Audit74.total]
  | succ n ih => rw [Audit74.total, ih, Fin.sum_univ_castSucc]

theorem distance {n : Nat} (a b : Fin n → ℝ) :
    Audit74.sq (root (Audit74.dist2 a b)) = ∑ j, (a j-b j)*(a j-b j) := by
  unfold Audit74.dist2 Audit74.sq
  rw [root_eq, finiteSum, Real.mul_self_sqrt (nativeSumNonnegative (fun _ => mul_self_nonneg _))]
end PortfolioScore
"""


def portfolio_rows():
    def at(s,*i): return ["at",s,*i]
    def sq(a): return ["mul",a,a]
    def total(v,axis,t):return ["sum",v,axis,t]
    def each(t):return ["all","i","sample",t]
    def cone(lhs,rhs):return ["and",["le",0,rhs],["le",lhs,sq(rhs)]]
    two=["rat",2,1];w=at("w");lam=at("lam");v=at("v");eps=at("eps");eta=at("eta");b=at("b")
    el=["mul",eps,lam];oneW=["sub",1,w];z=at("link","i")
    dist=total("j","feature",sq(["sub",at("query","j"),at("obs","i","j")]))
    alloc=total("j","asset",sq(["mul",two,at("a","j")]))
    dot=total("j","asset",["mul",at("returns","i","j"),at("a","j")])
    zvalues=["add",["add",["add",["add",["mul",eps,at("eval","i")],["mul",["mul",eps,dist],lam]],
                      ["mul",eps,v]],["mul",["rat",1,4],sq(eta)]],["mul",eta,b]]
    dotgap=["sub",["sub",["mul",two,dot],["mul",two,b]],eta]
    return {
       "samples":("input",["样本数为正"],["lt",0,["size","sample"]]),
       "features":("input",["观测特征维度为正"],["lt",0,["size","feature"]]),
       "assets":("input",["配置向量维度为正"],["lt",0,["size","asset"]]),
       "allocation":("constraint",["配置向量属于给定可行集合"],["inVectorSet","allowed","j","asset",at("a","j")]),
       "returnRange":("constraint",["收益阈值属于给定可行集合"],["inSet",at("rangeB"),b]),
       "lambda":("constraint",["第一对偶乘子非负"],["le",0,lam]),
       "sampleBound":("constraint",["样本目标上界辅助变量非负"],each(["le",0,at("eval","i")])),
       "linkBound":("constraint",["样本锥连接辅助变量非负"],each(["le",0,z])),
       "unit":("constraint",["锥辅助变量在单位区间"],["and",["le",0,w],["le",w,1]]),
       "firstCone":("constraint",["配置向量与第一对偶乘子的二阶锥"],
                    cone(["add",alloc,sq(["sub",oneW,el])],["add",oneW,el])),
       "sampleLink":("constraint",["样本观测距离与辅助变量联立等式"],each(["eq",z,zvalues])),
       "sampleCone":("constraint",["样本收益偏差的二阶锥"],each(cone(["add",sq(dotgap),sq(["sub",z,w])],["add",z,w]))),
       "objective":("objective",["半径和邻域成本加样本上界平均值"],["add",["add",["mul",at("rho"),lam],["mul",eps,v]],
                        ["mul",["div",1,["size","sample"]],total("i","sample",at("eval","i"))]]),
    }


def portfolio_profile(profile):
    syms={k:([m],axes.split(),"decision" if k in OUTPUTS else "input",sort,("x." if k in OUTPUTS else "d.")+k)
          for k,(m,axes,sort) in FIELDS.items()}
    rows=portfolio_rows()
    defs=", ".join(f"gold{i}" for i in range(3,12))
    cover=("  change Audit74.reference PortfolioScore.root d x ↔ _\n"
           "  simp only [Audit74.reference, PortfolioScore.distance]\n"
           f"  simp only [PortfolioScore.root_eq, PortfolioScore.finiteSum, "
           f"Audit74.sq, Real.sqrt_le_iff, pow_two, forall_and, and_assoc, {defs}, div_one]")
    dims="(⟨1,1,1⟩ : Parameter)"
    def data(rangeB):
        return f"⟨fun _ _ => 0,fun _ _ => 0,fun _ => 0,fun _ => True,{rangeB},1,1,0⟩"
    solution="(⟨fun _ => 0,0,0,0,fun _ => 0,fun _ => 0,0⟩ : Audit74.Choice ℝ 1 1)"
    simplify=("WholeReference.model","Audit74.referenceCost","PortfolioScore.finiteSum")
    return profile(AXES,syms,rows,simplify,
                   ((dims,data("fun r => r=1"),solution),(dims,data("fun _ => True"),solution)),
                   supporting_lemmas=LEMMAS,imports=("Mathlib.Data.Real.Sqrt",),cover_proofs={"constraint":cover},
                   cover_unfold=(*simplify,"Nat.cast_pos"),
                   witness_simp=("div_one",),compare_observation=
                   "obtain ⟨ca,cb,cl,cv,ce,cz,cw⟩ := y; have obsB := congrArg Prod.snd hp; "
                   "change cb = (WITNESS).b at obsB; subst cb")


def portfolio_sample():
    ds=[]
    for k,(m,axes,sort) in FIELDS.items():
        d=dict(id=k,meaning=m,axes=axes.split(),kind="decision" if k in OUTPUTS else "input",sort=sort)
        if sort.startswith("real-vector-set:"):d.update(sort="real-vector-set",vector_axis="asset")
        ds.append(d)
    return dict(version="formula-meaning-1",axes={k:v[0][0] for k,v in AXES.items()},symbols=ds,sense="min",
                formulas=[dict(id=f"c{i}",meaning=m[0],kind=kind,expr=deepcopy(term)) for i,(kind,m,term) in enumerate(portfolio_rows().values())])
