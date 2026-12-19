import json

def sample():
    labels=["第一台机组正常出力","第二台机组正常出力","第三台机组正常出力","第一台机组故障出力","第二台机组故障出力","第三台机组故障出力","故障缺供量","响应调整量"]
    ids="a b c e f g s u".split()
    symbols=[dict(id=local,meaning=label,kind="decision",axes=[],sort="number") for local,label in zip(ids,labels)]
    a,b,c,e,f,g,s,u=[["at", i] for i in ids]
    def add(a,b): return ["add",a,b]
    def mul(a,b): return ["mul",a,b]
    def eq(a,b): return ["eq",a,b]
    def bounds(a,b): return ["and",["le",0,a],["le",a,b]]
    k=["rat",1,4]
    conditions=[
        ("第一台机组正常出力上下限", bounds(a,1)),("第二台机组正常出力上下限",bounds(b,1)),("第三台机组正常出力上下限",bounds(c,k)),
        ("正常工况供需平衡",eq(add(add(a,b),c),1)),("故障时第一台机组停机",eq(e,0)),("第二台机组保持正常出力",eq(f,b)),
        ("第三台机组按调整量响应",eq(g,add(c,u))),("第三台机组故障出力上下限",bounds(g,k)),("缺供非负",["le",0,s]),
        ("故障工况供需平衡",eq(add(add(add(e,f),g),s),1))]
    rows=[dict(id="r"+str(i),kind="constraint",meaning=t,expr=v) for i,(t,v) in enumerate(conditions)]
    cost=add(mul(a,a),mul(b,b))
    for term in [mul(c,c),mul(["rat",2,1],c),mul(["rat",10,1],mul(s,s)),mul(["rat",3,1],s)]:
        cost=add(cost,term)
    rows.append(dict(id="obj",kind="objective",meaning="发电及缺供总费用",expr=cost))
    return dict(version="formula-meaning-1",sense="min",axes={},symbols=symbols,formulas=rows)
if __name__ == '__main__':
    print(json.dumps(sample(),ensure_ascii=False,indent=2))
