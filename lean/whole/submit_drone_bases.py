"""Two-drone response-base R-MILP P0018, including the linearization facets and cuts."""
from copy import deepcopy
from .submit_source_rows import Clause, ITE_LEMMA, coverage, expand

AXES={"request":(["急救需求地点"],"p.requests"),"base":(["无人机候选基地"],"p.bases"),
      "config":(["无人机配置，零为一架、一为两架"],"2")}
FIELDS={
 "eligible":("需求地点是否可分配给基地","request base","bool"),"pair":("基地使用的需求地点有序对","base request request","bool"),
 "arrivalRate":("需求地点到达率","request","number"),"expectedService":("基地对地点的期望服务时间","request base","number"),
 "service":("线性化使用的服务时间","request base","number"),"distance":("地点与基地之间的距离","request base","number"),
 "speed":("无人机速度","","number"),"margin":("容量稳定性余量","","number"),
 "droneTotal":("可部署无人机总数量","","nat"),"baseLimit":("最多可开设基地数","","nat"),
 "upperLoad":("不同配置下基地负载辅助变量上界","base config","number"),
 "upperShare":("基地和地点的一架机共享负载上界","request base","number"),
 "opened":("基地是否开设","base","bool"),"assigned":("需求地点是否分配给基地","request base","bool"),
 "config":("基地是否选择该无人机数量配置","base config","bool"),"load":("基地各配置的负载辅助变量","base config","number"),
 "share":("地点和基地的分配负载辅助变量","request base config","number"),
 "delay":("配置激活后的地点延误辅助变量","request base config","number"),
 "joint":("两地点同时分配给基地的乘积变量","base request request","number"),
 "jointLoad":("联合分配与双机负载的乘积变量","base request request","number"),
}
OUTPUTS={"opened","assigned","config","load","share","delay","joint","jointLoad"}


def drone_formulas():
    def at(s,*i):return ["at",s,*i]
    def yes(s,*i):return ["eq",at(s,*i),["bool",True]]
    def no(s,*i):return ["eq",at(s,*i),["bool",False]]
    def bit(s,*i):return ["if",yes(s,*i),1,0]
    def bind(op,ix,t):
        for i in reversed(ix):
            t=[op,i,{"j":"base","i":"request","l":"request","t":"request","m":"config","k":"config"}[i],t]
        return t
    def ev(ix,t):return bind("all",ix,t)
    def sum_(ix,t):return bind("sum",ix,t)
    def poly(*terms):
        a=terms[0]
        for t in terms[1:]:a=["mul",a,t]
        return a
    def sq(a):return poly(a,a)
    def le(a,b):return ["le",a,b]
    def eq(a,b):return ["eq",a,b]
    def pos(a):return ["lt",0,a]
    def facet(k,what,quantity,gate,load,upper):
        return ["and",Clause(k+"-zero",what+"非负",le(0,quantity)),
               Clause(k+"-lower",what+"的联立下界",le(["add",poly(upper,["sub",gate,1]),load],quantity)),
               Clause(k+"-gate",what+"受门控上界限制",le(quantity,poly(upper,gate))),
               Clause(k+"-load",what+"不超过所乘负载",le(quantity,load))]
    one=["indexConst","config",0];two=["indexConst","config",1];q2=["rat",2,1];a=bit("assigned","i","j")
    rate=at("arrivalRate","i");total=sum_("l",at("arrivalRate","l"));s=at("service","i","j")
    single=at("load","j",one);double=at("load","j",two)
    upper=at("upperLoad","j","m");share=at("share","i","j","m");load=at("load","j","m")
    opened=bit("opened","j");fleet=["add",bit("config","j",one),poly(q2,bit("config","j",two))]
    configs=sum_("m",bit("config","j","m"));eligible=yes("eligible","i","j");jl=at("joint","j","l","t");jt=at("jointLoad","j","l","t")
    first=sum_("i",["add",poly(rate,at("share","i","j",one),s),poly(rate,a,sq(s))])
    sd=at("service","l","j");td=at("service","t","j")
    second=["add",sum_("i",poly(sq(rate),s,["add",poly(at("share","i","j",two),s),poly(a,sq(s))])),
                poly(q2,sum_("lt",poly(at("arrivalRate","l"),at("arrivalRate","t"),td,["add",poly(jl,sq(sd)),poly(jt,sd)])))]
    inputs=["and",Clause("speed","无人机飞行速度为正",pos(at("speed"))),
            ev("i",Clause("rates","各地点到达率非负",le(0,rate))),Clause("total-rate","所有需求到达率之和为正",pos(total)),
            ev("jm",Clause("load-cap","各基地各配置的上界为正",pos(upper))),
            ev("ij",["implies",eligible,Clause("share-cap","可服务组合的共享负载上界非负",le(0,at("upperShare","i","j")))]),
            ev("jlt",["implies",yes("pair","j","l","t"),Clause("pair-members","有序对的两个地点都可由该基地服务",
               ["and",yes("eligible","l","j"),yes("eligible","t","j")])])]
    assignment=ev("ij",["and",["implies",no("eligible","i","j"),["and",
                  Clause("pad-assignment","不适用分配坐标补零",no("assigned","i","j")),
                  ev("m",["and",Clause("pad-share","不适用共享负载补零",eq(share,0)),
                          Clause("pad-delay","不适用延误量补零",eq(at("delay","i","j","m"),0))])]],
                  Clause("8d","需求仅能分配给开设基地",le(a,opened))])
    resources=ev("j",["and",Clause("9b","基地分配负载满足稳定性余量",le(sum_("i",poly(rate,a,at("expectedService","i","j"))),["sub",fleet,at("margin")])),
                  Clause("9c-low","开设基地至少部署一架",le(opened,fleet)),Clause("9c-high","每个开设基地至多部署两架",le(fleet,poly(q2,opened))),
                  Clause("9e","每个基地至多选一种配置",le(configs,1)),Clause("22","选一种配置当且仅当基地开设",eq(configs,opened))])
    both=ev("jlt",["ifProp",yes("pair","j","l","t"),["and",Clause("13e-zero","联合分配非负",le(0,jl)),
         Clause("13e-lower","联合分配受二元和下界限制",le(["sub",["add",bit("assigned","l","j"),bit("assigned","t","j")],1],jl)),
         Clause("13e-left","联合分配受左地点限制",le(jl,bit("assigned","l","j"))),
         Clause("13e-right","联合分配受右地点限制",le(jl,bit("assigned","t","j"))),
         facet("13g","联合分配负载",jt,jl,double,at("upperLoad","j",two))],
         ["and",Clause("pad-joint","不适用的联合分配补零",eq(jl,0)),Clause("pad-joint-load","不适用的联合负载补零",eq(jt,0))]])
    constraints=["and",assignment,resources,
       Clause("9d","部署无人机总数",eq(sum_("j",fleet),at("droneTotal"))),
       ev("i",Clause("8c","每个需求地点恰分配一次",eq(sum_("j",a),1))),
       Clause("8e","开设基地数量上限",le(sum_("j",opened),at("baseLimit"))),
       ev("j",["and",Clause("13c","单机负载关系",eq(single,first)),Clause("13d","双机负载与联合服务关系",eq(poly(["rat",4,1],double),second)),
               Clause("21","双机辅助负载不超过单机辅助负载",le(double,single))]),
       ev("ijm",["implies",eligible,facet("13f","分配负载",share,a,load,upper)]),both,
       ev("ij",["implies",eligible,["and",facet("13h","单机延误",at("delay","i","j",one),bit("config","j",one),
                  at("share","i","j",one),at("upperShare","i","j")),
               Clause("13i","双机延误等于双机共享负载",eq(at("delay","i","j",two),at("share","i","j",two)))]]),
       ev("jm",["and",Clause("load-domain","基地辅助负载非负",le(0,load)),Clause("20","未选配置时限制归一化负载",
                                    le(["div",load,upper],sum_("k",bit("config","j","k"))))])]
    response=["div",poly(a,at("distance","i","j"),rate),poly(at("speed"),total)]
    queued=["div",poly(["add",["div",at("delay","i","j",one),q2],["div",at("delay","i","j",two),q2]],rate),total]
    obj=sum_("ij",["add",response,queued])
    ii,si=expand("input",inputs);ff,sf=expand("constraint",constraints)
    return {**ii,**ff,"objective":("objective",["飞行和排队时间的到达率加权期望"],obj)},{"input":si,"constraint":sf}


def drone_profile(profile):
    rows,shapes=drone_formulas()
    fields={}
    for k,(meaning,axes,sort) in FIELDS.items():
        getter=("x." if k in OUTPUTS else "d.")+k
        if sort=="nat":getter=f"({getter} : ℝ)"
        fields[k]=([meaning],axes.split(),"decision" if k in OUTPUTS else "input",sort,getter)
    simp=("div_one","pow_two")
    covers={kind:coverage(kind,[i for i,r in enumerate(rows.values()) if r[0]==kind],simp) for kind in shapes}
    covers["objective"]=("  change _ = gold"+str(len(rows)-1)+" p d x\n"
                         f"  simp only [gradingModel,WholeReference.model,gold{len(rows)-1},div_one]\n  all_goals rfl")
    dims="(⟨1,2⟩ : Parameter)"
    data=("⟨fun _ _ => true,fun _ _ _ => false,fun _ => 1/4,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,1,1/4,2,2,"
          "fun _ _ => 1,fun _ _ => 1⟩")
    loads="fun (j : Fin 2) (m : Fin 2) => if j.val=0 then (if m.val=0 then (1/3 : ℝ) else 1/63) else 0"
    sol=("(⟨fun _ => true,fun _ (j : Fin 2) => decide (j.val=0),fun _ (m : Fin 2) => decide (m.val=0),"
         f"{loads},fun _ => {loads},fun _ => {loads},fun _ _ _ => 0,fun _ _ _ => 0⟩ : Plan ⟨1,2⟩)")
    return profile(AXES,fields,rows,("WholeReference.model",),( (dims,data,sol),),supporting_lemmas=ITE_LEMMA,
                   source_shapes=shapes,cover_proofs=covers,witness_simp=simp)


def drone_sample():
    rows,_=drone_formulas()
    return dict(version="formula-meaning-1",sense="min",axes={k:v[0][0] for k,v in AXES.items()},
                symbols=[dict(id=k,meaning=m,axes=axes.split(),kind="decision" if k in OUTPUTS else "input",sort=sort)
                         for k,(m,axes,sort) in FIELDS.items()],
                formulas=[dict(id=f"b{i}",kind=kind,meaning=words[0],expr=deepcopy(e))
                          for i,(kind,words,e) in enumerate(rows.values())])
