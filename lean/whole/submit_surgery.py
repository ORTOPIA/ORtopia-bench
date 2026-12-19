"""P0012 operating-room and recovery-room scheduling with the original no-wait transfer."""
from copy import deepcopy

AXES={"patient":(["手术病人"],"p.patients"),"stage":(["治疗阶段，零为手术、一为术后恢复"],"2"),
      "room":(["该治疗阶段可用房间"],"WholeReference.rooms p","stage"),"time":(["工作日时段"],"p.slots")}
FIELDS={
    "duration":("各病人各阶段持续时段数","patient stage","nat","fun i s => (d.duration i s : ℝ)"),
    "normalEnd":("常规工作日结束时间","","number","d.normalEnd"),
    "overtimeCost":("各阶段单位加班成本","stage","number","d.overtimeCost"),
    "capacityCost":("各阶段固定房间容量成本","stage","number","d.capacityCost"),
    "start":("病人是否在该房间时段开始治疗","patient stage room time","bool","x.start"),
    "occupied":("病人是否在该时段占用该房间","patient stage room time","bool","x.occupied"),
    "closed":("该房间是否在本时段已关停","stage room time","bool","x.closed"),
    "stageLoad":("各阶段逐时段占房数","stage time","number","x.stageLoad"),
    "complete":("病人完成各阶段的时间","patient stage","number","x.complete"),
    "roomEnd":("房间工作结束时间","stage room","number","x.roomEnd"),
    "overtime":("房间加班时长","stage room","number","x.overtime"),
}
OUTPUTS={"start","occupied","closed","stageLoad","complete","roomEnd","overtime"}


def surgery_rows():
    def at(s,*i):return ["at",s,*i]
    def bit(s,*i):return ["if",["eq",at(s,*i),["bool",True]],1,0]
    def bind(op,indices,t,parent="s"):
        for i in reversed(indices):
            axis={"i":"patient","s":"stage","a":"stage","b":"stage","t":"time","q":"time","r":"room"}[i]
            t=[op+"In",i,axis,parent,t] if axis=="room" else [op,i,axis,t]
        return t
    def ev(ix,t): return bind("all",ix,t)
    def su(ix,t,parent="s"): return bind("sum",ix,t,parent)
    def clock(t): return ["indexValue",t]
    def atstage(t):return ev("iab",["implies",["eq",clock("a"),0],["implies",["eq",clock("b"),1],t]])
    dur=at("duration","i","s");t=clock("t");q=clock("q");end=["add",t,dur];K=["size","time"]
    start=bit("start","i","s","r","t");occ=bit("occupied","i","s","r","t");z=at("stageLoad","s","t")
    f=at("complete","i","s");g=at("roomEnd","s","r");h=at("overtime","s","r");closed=bit("closed","s","r","t")
    rows={}
    def put(id,meaning,node,kind="constraint"):rows[id]=(kind,[meaning],node)
    put("duration","各治疗时长是正整数个时段",ev("is",["lt",0,dur]),"input")
    put("late","超过时域的晚开始记录必须为零",ev("isrt",["implies",["lt",K,end],["eq",at("start","i","s","r","t"),["bool",False]]]))
    put("2","每名病人每个阶段恰好开始一次",ev("is",["eq",su("rt",start),1]))
    active=["and",["le",q,t],["lt",t,["add",q,dur]]]
    put("3","治疗期间房间不能同时服务多名病人",ev("srt",["le",su("iq",["ifProp",active,bit("start","i","s","r","q"),0]),1]))
    inside=["and",["le",t,q],["lt",q,end]]
    put("4","治疗开始后覆盖全部服务时段",ev("isrt",["implies",["le",end,K],["le",["mul",dur,start],
           su("q",["ifProp",inside,bit("occupied","i","s","r","q"),0])]]))
    put("5","逐阶段逐时段实际占房数",ev("st",["eq",su("ir",occ),z]))
    put("6","阶段总占房时间等于所需治疗时长",ev("s",["eq",su("t",z),su("i",dur)]))
    put("7","根据开始记录计算治疗完成时间",ev("is",["eq",su("rt",["mul",end,start]),f]))
    start_b=su("rt",["mul",t,bit("start","i","b","r","t")],"b")
    put("8","术后恢复开始不得早于手术完成",atstage(["le",at("complete","i","a"),start_b]))
    put("9","手术与术后恢复之间无等待",atstage(["le",["sub",at("complete","i","b"),
                                           ["add",at("complete","i","a"),at("duration","i","b")]],0]))
    put("10","房间结束时间与关停指示关系",ev("srt",["le",["sub",["add",t,1],g],["mul",K,closed]]))
    put("11","房间关停后不得继续接诊",ev("srt",["le",su("i",occ),["mul",K,["sub",1,closed]]]))
    put("12","结束时间超出常规工作日计入加班",ev("sr",["le",["sub",g,at("normalEnd")],h]))
    put("13","阶段占房数不超过阶段容量",ev("st",["le",z,["sizeIn","room","s"]]))
    for tag,label,ix,v in [("load","占房数","st",z),("completion","病人完成时间","is",f),
                           ("end","房间结束时间","sr",g),("overtime","加班时长","sr",h)]:
        put("15-"+tag,label+"非负",ev(ix,["le",0,v]))
    put("objective","房间加班成本及固定阶段容量成本",["add",su("sr",["mul",at("overtimeCost","s"),h]),
        su("s",["mul",at("capacityCost","s"),["sizeIn","room","s"]])],"objective")
    return rows


def surgery_profile(profile):
    rows=surgery_rows()
    fields={k:([m],axes.split(),"decision" if k in OUTPUTS else "input",sort,getter) for k,(m,axes,sort,getter) in FIELDS.items()}
    lemmas="""namespace SurgeryScore
def flag (b : Bool) : ℝ := if b then 1 else 0
theorem stagePair (P : Fin 2 → Fin 2 → Prop) :
    (∀ a b : Fin 2, (a.val : ℝ)=0 → (b.val : ℝ)=1 → P a b) ↔ P 0 1 := by
  constructor
  · intro h; exact h 0 1 (by norm_num) (by norm_num)
  · intro h a b ha hb
    have ea : a = 0 := Fin.ext (Nat.cast_eq_zero.mp ha)
    have eb : b = 1 := by
      apply Fin.ext
      change b.val = 1
      exact_mod_cast hb
    subst a; subst b; exact h
end SurgeryScore
"""
    # Source-time inequalities use Nat. Real casts in the public arithmetic
    # syntax are exact for the integer slot and duration coordinates.
    gold=lambda n:f"gold{n} p d x"
    prefix=("(∀ i s r t, p.slots < t.val + d.duration i s → x.start i s r t = false) ∧ "+gold(2)+" ∧ "
       "(∀ s r (t : T p), (∑ i, ∑ a : T p, if a.val ≤ t.val ∧ t.val<a.val+d.duration i s "
       "then SurgeryScore.flag (x.start i s r a) else 0) ≤ 1) ∧ "
       "(∀ i s r t, t.val+d.duration i s ≤ p.slots → (d.duration i s:ℝ)*SurgeryScore.flag (x.start i s r t) ≤ "
       "∑ a:T p, if t.val≤a.val ∧ a.val<t.val+d.duration i s then SurgeryScore.flag (x.occupied i s r a) else 0) ∧ ")
    pair=("(∀ i, x.complete i 0 ≤ (∑ r, ∑ t:T p, (t.val : ℝ)*SurgeryScore.flag (x.start i 1 r t)) ∧ "
          "x.complete i 1-(x.complete i 0+d.duration i 1) ≤ 0)")
    tail=("(∀ s r (t:T p), (t.val:ℝ)+1-x.roomEnd s r ≤ (p.slots : ℝ)*SurgeryScore.flag (x.closed s r t) ∧ "
          "(∑ i, SurgeryScore.flag (x.occupied i s r t)) ≤ (p.slots:ℝ)*(1-SurgeryScore.flag (x.closed s r t))) ∧ "
          "(∀ s r, x.roomEnd s r-d.normalEnd≤x.overtime s r ∧ 0≤x.overtime s r ∧ 0≤x.roomEnd s r) ∧ "
          "(∀ s t, 0≤x.stageLoad s t ∧ x.stageLoad s t≤(rooms p s:ℝ)) ∧ "+gold(15))
    form=prefix+" ∧ ".join(gold(i) for i in (5,6,7))+" ∧ "+pair+" ∧ "+tail
    ids=[1,3,4,8,9,10,11,12,13,14,16,17]
    defs=", ".join("gold"+str(i) for i in ids)
    source="⟨late,assign,one,cover,load,total,finish,delay,wait,closing,unused,extra,nonOver,nonEnd,nonLoad,capacity,nonF⟩"
    target="⟨late,assign,one,cover,load,total,finish,delay,wait,closing,unused,extra,capacity,nonLoad,nonF,nonEnd,nonOver⟩"
    proof=(f"  change ({form}) ↔ _\n  simp only [{defs},SurgeryScore.stagePair,SurgeryScore.flag,"
           "← Nat.cast_add,Nat.cast_le,Nat.cast_lt,forall_and,and_assoc]\n"
           f"  constructor\n  · rintro {source}\n    exact {target}\n  · rintro {target}\n    exact {source}")
    dims="(⟨1,1,1,3⟩ : Parameter)"
    data="⟨fun _ _ => 1,3,fun _ => 1,fun _ => 1⟩"
    # Operation in slot zero, recovery in slot two. Exactly one intervening
    # slot violates (9) while all other source restrictions are satisfied.
    active="fun _ s _ (t : Fin 3) => decide (t.val = (if s.val=0 then 0 else 2))"
    plan=(f"(⟨{active},{active},fun _ _ _ => false,fun s (t : Fin 3) => if t.val=(if s.val=0 then 0 else 2) then 1 else 0,"
          "fun _ s => if s.val=0 then 1 else 3,fun _ _ => 3,fun _ _ => 0⟩ : Plan ⟨1,1,1,3⟩)")
    return profile(AXES,fields,rows,("WholeReference.model","SurgeryScore.flag"),((dims,data,plan),),
                   supporting_lemmas=lemmas,cover_proofs={"constraint":proof,
                     "input":"  change (∀ i s, 0 < d.duration i s) ↔ _\n  simp only [gold0, Nat.cast_pos]",
                     "objective":"  rfl"},
                   cover_unfold=("WholeReference.model","Nat.cast_pos"),witness_simp=("WholeReference.rooms",))


def surgery_sample():
    return dict(version="formula-meaning-1",sense="min",axes={k:v[0][0] for k,v in AXES.items()},
                symbols=[dict(id=k,meaning=m,kind="decision" if k in OUTPUTS else "input",sort=sort,axes=axes.split())
                         for k,(m,axes,sort,_) in FIELDS.items()],formulas=[
                    dict(id=f"o{i}",meaning=m[0],kind=kind,expr=deepcopy(e)) for i,(kind,m,e) in enumerate(surgery_rows().values())])
