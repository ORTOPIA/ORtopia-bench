"""P0095 Assort-MILP equations (6a)–(15) on each nest's own segment index."""
from copy import deepcopy

AXES={"product":(["候选商品"],"p.products"),"nest":(["重叠商品巢"],"p.nests"),"limit":(["组合线性约束"],"p.rows"),
      "piece":(["该巢的有序分段"],"p.pieces","nest")}
FIELDS={
 "included":("商品是否属于商品巢","product nest","bool"),"c":("线性分式分母常数","","number"),
 "a":("商品巢目标系数","product nest","number"),"b":("商品巢分段交互目标系数","product nest piece","number"),
 "d":("分段浓度系数","nest piece","number"),"outside":("各巢外部选项效用","nest","number"),
 "utility":("商品效用","product","number"),"alpha":("商品在各巢的分配系数","product nest","number"),
 "lower":("各巢近似函数基准","nest","number"),"delta":("各巢分段宽度","nest piece","number"),
 "weight":("组合线性约束系数","limit product","number"),"bound":("组合线性约束右端","limit","number"),
 "picked":("商品是否选入组合","product","bool"),"level":("各巢分段是否启用","nest piece","bool"),
 "w":("分式变换缩放因子","","number"),"xt":("缩放后的商品选择","product","number"),
 "yt":("缩放后的分段选择","nest piece","number"),"zt":("缩放后的分段份额","nest piece","number"),
 "st":("缩放后的商品与分段交互","product nest piece","number"),
}
OUTPUTS={"picked","level","w","xt","yt","zt","st"}


def assortment_rows():
    def at(s,*i):return ["at",s,*i]
    def bit(s,*i):return ["if",["eq",at(s,*i),["bool",True]],1,0]
    def bind(op,indices,expr):
        for i in reversed(indices):
            axis={"i":"product","n":"nest","k":"piece","j":"piece","r":"limit"}[i]
            expr=[op+"In",i,axis,"n",expr] if axis=="piece" else [op,i,axis,expr]
        return expr
    def every(ix,e):return bind("all",ix,e)
    def summ(ix,e):return bind("sum",ix,e)
    rows={}
    def row(tag,label,expr,kind="constraint"):rows[tag]=(kind,[label],expr)
    c=at("c");den=["add",c,summ("nk",at("d","n","k"))]
    positive=["lt",0,c];nonzero=["not",["eq",den,0]]
    L=["div",1,den];U=["div",1,c]
    row("cPositive","分母常数严格为正",positive,"input")
    row("denNonzero","缩放下界分母非零",nonzero,"input")
    row("interval","缩放上下界相容",["implies",positive,["implies",nonzero,["le",L,U]]],"input")
    w=at("w");x=at("xt","i");y=at("yt","n","k");z=at("zt","n","k");s=at("st","i","n","k")
    row("14","缩放因子区间",["and",["le",L,w],["le",w,U]])
    row("6a","分式分母归一化",["eq",["add",["mul",c,w],summ("nk",["mul",at("d","n","k"),z])],1])
    weighted=summ("i",["if",["eq",at("included","i","n"),["bool",True]],["mul",["mul",at("alpha","i","n"),at("utility","i")],x],0])
    row("6b","各巢效用与分段值平衡",every("n",["eq",["add",["mul",at("outside","n"),w],weighted],
        ["add",["mul",at("lower","n"),w],summ("k",["mul",at("delta","n","k"),z])]]))
    step=["eq",["indexValue","j"],["add",["indexValue","k"],1]]
    hasNext=["lt",["add",["indexValue","j"],1],["sizeIn","piece","n"]]
    row("7","相邻分段开启与本段份额的顺序",every("nkj",["implies",step,["and",["le",at("yt","n","j"),y],["le",y,z]]]))
    row("8","非末端后继分段份额不能超过当前开启量",every("nkj",["implies",step,["implies",hasNext,["le",at("zt","n","j"),y]]]))
    row("9","交互量受商品和分段两者限制",every("ink",["and",["le",s,x],["le",s,z]]))
    row("10","交互量乘积下界",every("ink",["le",["sub",["add",x,z],w],s]))
    row("11","缩放后的组合线性约束",every("r",["le",summ("i",["mul",at("weight","r","i"),x]),["mul",at("bound","r"),w]]))
    for tag,ix,tr,b,label in [("12","i",x,bit("picked","i"),"缩放商品选择"),("13","nk",y,bit("level","n","k"),"缩放分段选择")]:
        for part,text,expr in [("lower","由未选状态给出的下界",["le",["sub",w,["mul",U,["sub",1,b]]],tr]),
                               ("scale","不大于缩放因子",["le",tr,w]),("nonneg","非负",["le",0,tr]),
                               ("switch","受二元开启量限制",["le",tr,["mul",U,b]])]:
            row(tag+"-"+part,label+text,every(ix,expr))
    row("15z","缩放分段份额取值范围",every("nk",["and",["le",0,z],["le",z,w]]))
    row("15s","缩放交互量取值范围",every("ink",["and",["le",0,s],["le",s,w]]))
    row("objective","商品及交互项的近似总收益",["add",summ("in",["mul",at("a","i","n"),x]),summ("ink",["mul",at("b","i","n","k"),s])],"objective")
    return rows


def assortment_profile(profile):
    fields={k:([l],axes.split(),"decision" if k in OUTPUTS else "input",s,("x." if k in OUTPUTS else "d.")+k)
            for k,(l,axes,s) in FIELDS.items()}
    rows=assortment_rows()
    lemmas="""namespace AssortScore
noncomputable def den {p : Parameter} (d : Input p) : ℝ := d.c + ∑ n, ∑ k, d.d n k
def flag (b : Bool) : ℝ := if b then 1 else 0
def scaled (w u : ℝ) (b : Bool) (v : ℝ) := w-u*(1-flag b) ≤ v ∧ v≤w ∧ 0≤v ∧ v≤u*flag b
theorem step {n : Nat} (j k : Fin n) : ((j.val:ℝ)=(k.val:ℝ)+1) ↔ j.val=k.val+1 := by
  rw [← Nat.cast_add_one, Nat.cast_inj]
theorem hasNext {n : Nat} (j : Fin n) : ((j.val:ℝ)+1 < (n:ℝ)) ↔ j.val+1<n := by
  rw [← Nat.cast_add_one, Nat.cast_lt]
end AssortScore
"""
    inputs="""  change (0 < d.c ∧ AssortScore.den d ≠ 0 ∧ 1/AssortScore.den d ≤ 1/d.c) ↔ _
  unfold gold0 gold1 gold2 AssortScore.den
  constructor
  · rintro ⟨hp,hn,hi⟩
    exact ⟨hp,hn,fun _ _ => hi⟩
  · rintro ⟨hp,hn,h⟩
    exact ⟨hp,hn,h hp hn⟩"""
    first="1/AssortScore.den d ≤ x.w ∧ x.w ≤ 1/d.c ∧ gold4 p d x ∧ gold5 p d x ∧ "
    adjacent=("(∀ n (k j : Piece n), j.val=k.val+1 → x.yt n j≤x.yt n k ∧ x.yt n k≤x.zt n k ∧ "
              "(j.val+1 < p.pieces n → x.zt n j≤x.yt n k))")
    inter=("(∀ i n k, x.st i n k ≤ x.xt i ∧ x.st i n k ≤ x.zt n k ∧ "
           "x.xt i+x.zt n k-x.w ≤ x.st i n k ∧ 0 ≤ x.st i n k ∧ x.st i n k ≤ x.w)")
    prod=("(∀ i, AssortScore.scaled x.w (1/d.c) (x.picked i) (x.xt i)) ∧ "
          "(∀ n k, AssortScore.scaled x.w (1/d.c) (x.level n k) (x.yt n k) ∧ 0≤x.zt n k ∧ x.zt n k≤x.w)")
    defs=", ".join(f"gold{i}" for i in [3,6,7,8,9,*range(11,21)])
    # Split source conjunctions under quantifiers before reordering their proof components.
    shared=f"AssortScore.den,AssortScore.scaled,AssortScore.flag,AssortScore.step,AssortScore.hasNext,{defs},forall_and"
    cover="  change ("+first+adjacent+" ∧ "+inter+" ∧ gold10 p d x ∧ "+prod+") ↔ _\n"
    common="lb,ub,norm,nest,stepY,stepZ,nextZ,ix,iz,ile"
    tail="selection,xlow,xw,xzero,xswitch,ylow,yw,yzero,yswitch,zmin,zmax"
    source_order="⟨"+common+",smin,smax,"+tail+"⟩"
    paper_order="⟨"+common+","+tail+",smin,smax⟩"
    cover+=f"  simp only [{shared}, and_assoc]\n  constructor\n  · rintro {source_order}\n    exact {paper_order}\n  · rintro {paper_order}\n    exact {source_order}"
    dims="(⟨1,1,1,fun _ => 1⟩ : Parameter)"
    def data(c):
        return (f"⟨fun _ _ => false,{c},fun _ _ => 1,fun _ _ _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,"
                "fun _ _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 1⟩")
    raw="(⟨fun _ => true,fun _ _ => false,1,fun _ => 1,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0⟩ : Raw ⟨1,1,1,fun _ => 1⟩)"
    # With one piece the adjacency implications are vacuous. Two pieces
    # exercise the final successor. Its contribution is observable in the
    # objective even though segment variables themselves are private.
    two = "(⟨1,1,1,fun _ => 2⟩ : Parameter)"
    terminal = ("⟨fun _ _ => false,1,fun _ _ => 0,fun _ _ k => (k.val : ℝ),fun _ _ => 0,"
                "fun _ => 1,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ _ => 1,fun _ _ => 0,fun _ => 1⟩")
    last = ("(⟨fun _ => true,fun _ _ => false,1,fun _ => 1,fun _ _ => 0,"
            "fun _ k => (k.val : ℝ),fun _ _ k => (k.val : ℝ)⟩ : Raw ⟨1,1,1,fun _ => 2⟩)")
    witnesses = ((dims,data("(-1)"),raw), (dims,data("1"),raw), (two,terminal,last))
    return profile(AXES,fields,rows,("WholeReference.model","AssortScore.den"),witnesses,
                   supporting_lemmas=lemmas,cover_proofs={"input":inputs,"constraint":cover},witness_simp=("div_one",))


def assortment_sample():
    return dict(version="formula-meaning-1",sense="max",axes={k:v[0][0] for k,v in AXES.items()},
                symbols=[dict(id=k,meaning=l,axes=axes.split(),kind="decision" if k in OUTPUTS else "input",sort=sort)
                         for k,(l,axes,sort) in FIELDS.items()],formulas=[
                   dict(id=f"a{i}",kind=kind,meaning=label[0],expr=deepcopy(term))
                   for i,(kind,label,term) in enumerate(assortment_rows().values())])
