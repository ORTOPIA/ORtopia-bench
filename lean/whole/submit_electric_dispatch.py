"""P0451 single-period electric car dispatch, paper (3)–(6)."""
AXES={"vehicle":(["空闲电动车辆"],"p.vehicles"), "customer":(["客户充电节点"],"p.customerNodes")}
FIELDS={
    "weight":(["调度成本惩罚系数"],[],"input","number","d.penalty"),
    "cost":(["全部车辆与客户节点配对的调度成本","车辆至客户节点的调度成本"],["vehicle","customer"],"input","number","d.cost"),
    "waiting":(["队首客户已等待的时段数"],["customer"],"input","nat","fun c => (d.waiting c : ℝ)"),
    "assignment":(["车辆是否服务该节点的队首客户"],["vehicle","customer"],"decision","bool","x"),
}
ROWS={
    "penalty":("input",["调度成本惩罚系数非负"],"0 ≤ d.penalty"),
    "duration":("input",["各车到每个客户节点的上报时长均非负"],"∀ v c, 0 ≤ d.cost v c"),
    "M4":("constraint",["每辆车最多服务一个客户"],"∀ v, (∑ c, WholeReference.bit (x v c)) ≤ 1"),
    "M5":("constraint",["每个客户节点至多分配一辆车"],"∀ c, WholeReference.served x c ≤ 1"),
    "objective":("objective",["最小化加权调度成本减去已服务客户的等待时间"],
                 "d.penalty*(∑ c, ∑ v, d.cost v c * WholeReference.bit (x v c)) - "
                 "∑ c, (d.waiting c : ℝ) * WholeReference.served x c"),
}


def electric_profile(profile):
    single=("(⟨1,1⟩ : Parameter)", "⟨1,fun _ _ => 3,fun _ => 2⟩", "(fun _ _ => true)")
    duplicate=("(⟨1,2⟩ : Parameter)", "⟨0,fun _ _ => 3,fun _ => 1⟩", "(fun _ _ => true)")
    negative=("(⟨1,1⟩ : Parameter)", "⟨1,fun _ _ => -1,fun _ => 2⟩", "(fun _ _ => true)")
    return profile(AXES,FIELDS,ROWS,("WholeReference.model","WholeReference.served","WholeReference.bit"),
                   (single,duplicate,negative),row_simp=("WholeReference.served","WholeReference.bit"))


def electric_sample():
    def bit(): return ["if",["eq",["at","assignment","v","c"],["bool",True]],1,0]
    served=["sum","v","vehicle",bit()]
    travel=["sum","c","customer",["sum","v","vehicle",["mul",["at","cost","v","c"],bit()]]]
    terms=[["le",0,["at","weight"]],
           ["all","v","vehicle",["all","c","customer",["le",0,["at","cost","v","c"]]]],
           ["all","v","vehicle",["le",["sum","c","customer",bit()],1]],
           ["all","c","customer",["le",served,1]],
           ["sub",["mul",["at","weight"],travel],["sum","c","customer",["mul",["at","waiting","c"],served]]]]
    return dict(version="formula-meaning-1",sense="min",axes={k:v[0][0] for k,v in AXES.items()},
                symbols=[dict(id=k,meaning=text[0],axes=ix,kind=kind,sort=sort) for k,(text,ix,kind,sort,_) in FIELDS.items()],
                formulas=[dict(id=f"r{i}",meaning=meaning[0],expr=t,kind=kind)
                          for i,((kind,meaning,_),t) in enumerate(zip(ROWS.values(),terms,strict=True))])
