"""Public submission preflight. Does not load the problem, vocabulary or reference model."""


class Invalid(ValueError):
    pass


def text_id(value, path):
    if (
        not isinstance(value, str)
        or not value.strip()
        or len(value) > 1600
        or value != value.strip()
    ):
        raise Invalid(f"{path} 需要非空字符串，首尾不得有空格")
    return value


def shape(item, required, path, optional=()):
    if not isinstance(item, dict):
        raise Invalid(f"{path} 需要 JSON 对象")
    missing = set(required) - item.keys()
    extra = item.keys() - set(required) - set(optional)
    if missing or extra:
        raise Invalid(f"{path} 缺少字段 {sorted(missing)}，未知字段 {sorted(extra)}")


def preflight(doc, *, native=False):
    shape(doc, ("version", "sense", "axes", "symbols", "formulas"), "submission")
    if doc["version"] != "formula-meaning-1" or doc["sense"] not in ("min", "max"):
        raise Invalid("版本须为 formula-meaning-1，sense 须为 min 或 max")
    axes = doc["axes"]
    if (
        not isinstance(axes, dict)
        or not isinstance(doc["symbols"], list)
        or not isinstance(doc["formulas"], list)
    ):
        raise Invalid("axes 应为对象，symbols 和 formulas 应为列表")
    if len(axes) > 128 or len(doc["formulas"]) > 180 or len(doc["symbols"]) > 128:
        raise Invalid("声明或公式数量超出试点限额")
    for k, v in axes.items():
        text_id(k, "集合编号")
        text_id(v, f"axes[{k!r}]")
    syms = {}
    for i, s in enumerate(doc["symbols"]):
        p = f"symbols[{i}]"
        shape(s, ("id", "meaning"), p, ("axes", "kind", "sort", "quote", *(("target_axis","vector_axis","argument_axes") if native else ())))
        k = text_id(s["id"], p + ".id")
        text_id(s["meaning"], p + ".meaning")
        if "quote" in s:
            text_id(s["quote"], p + ".quote")
        if (
            k in syms
            or ("kind" in s and s["kind"] not in ("input", "decision"))
            or s.get("sort", "number") not in (("number", "bool", "prop", "nat", "optional-number", "index", "embedding", "real-set", "binary-vector-set", "real-vector-set", "vector-function") if native else ("number", "bool", "prop"))
        ):
            raise Invalid(f"{p} 符号重名、类别或值类型错误")
        if "axes" in s and (
            not isinstance(s["axes"], list)
            or any(not isinstance(a, str) or a not in axes for a in s["axes"])
        ):
            raise Invalid(f"{p}.axes 中的每个轴都须预先声明")
        if native:
            if s.get("sort") == "vector-function":
                domains = s.get("argument_axes")
                if (s.get("kind") != "input" or not isinstance(domains, list) or not 1 <= len(domains) <= 16
                    or any(not isinstance(a, str) or a not in axes for a in domains)):
                    raise Invalid(f"{p} 向量函数需要给出每个实向量实参的分量轴，并声明为实例输入")
            elif "argument_axes" in s:
                raise Invalid(f"{p} 仅向量函数可以声明 argument_axes")
            if s.get("sort") in ("index","embedding"):
                if not isinstance(s.get("target_axis"),str) or s["target_axis"] not in axes:
                    raise Invalid(f"{p} 的下标值必须声明 target_axis")
            elif "target_axis" in s:
                raise Invalid(f"{p} 仅下标值可以声明 target_axis")
            if s.get("sort") in ("binary-vector-set","real-vector-set"):
                if not isinstance(s.get("vector_axis"),str) or s["vector_axis"] not in axes or s.get("axes",[])!=[]:
                    raise Invalid(f"{p} 向量集合需要声明一个向量分量轴 vector_axis，自身没有下标")
            elif "vector_axis" in s:
                raise Invalid(f"{p} 仅向量集合可以声明 vector_axis")
        syms[k] = {"sort": "number", "kind": None, **s}

    def term(t, env, input_only, location, depth=0):
        def bad(msg):
            raise Invalid(f"{location} {msg}")

        if depth > 80:
            bad("表达式嵌套超限")
        if type(t) is int and t in (0, 1):
            return "number"
        if not isinstance(t, list) or not t or not isinstance(t[0], str):
            bad("需要运算数组或数值 0/1")
        op, *args = t

        def child(i, expect=None, ctx=None):
            typ = term(
                args[i], env if ctx is None else ctx, input_only, f"{location}[{i+1}]", depth + 1
            )
            if expect and typ != expect:
                bad(f"{op} 的第 {i+1} 项需要 {expect}，收到 {typ}")
            return typ

        def index_axis(arg):
            if isinstance(arg,str) and arg in env:
                return env[arg]
            if (native and isinstance(arg,list) and len(arg)==3 and arg[0]=="indexConst" and
                isinstance(arg[1],str) and arg[1] in axes and type(arg[2]) is int and 0<=arg[2]<=10**9):
                return arg[1]
            if native and isinstance(arg,list) and len(arg)>=2 and arg[0]=="at":
                result=term(arg,env,input_only,location+".index",depth+1)
                if isinstance(result,tuple) and result[0]=="index":
                    return result[1]
            bad("下标未绑定或不是索引字段")

        def parent_indices(value):
            names=value if isinstance(value,list) else [value]
            return bool(names) and all(isinstance(name,str) and name in env for name in names)

        if native:
            if op == "applyVectors" and args:
                typ = child(0)
                if not isinstance(typ,tuple) or typ[0] != "vector-function" or len(args)-1 != len(typ[1]):
                    bad("向量函数及实参数量不匹配")
                for i,(value,axis) in enumerate(zip(args[1:],typ[1],strict=True)):
                    if not isinstance(value,list) or len(value)!=3 or value[1]!=axis:
                        bad("向量函数的实参必须给出分量下标、轴和分量表达式")
                    index = text_id(value[0],location+" binder")
                    if term(value[2],{**env,index:axis},input_only,f"{location}.vector[{i}]",depth+1)!="number":
                        bad("向量分量必须是数值")
                return "number"
            if op=="inSet" and len(args)==2:
                child(0,"real-set")
                child(1,"number")
                return "prop"
            if op=="inVectorSet" and len(args)==4:
                key,var,axis,_=args
                if not isinstance(key,str) or key not in syms or syms[key]["sort"] not in ("binary-vector-set","real-vector-set"):
                    bad("成员关系需要已声明的向量集合")
                if axis!=syms[key]["vector_axis"] or (input_only and syms[key]["kind"]=="decision"):
                    bad("向量分量轴或集合类别不匹配")
                syms[key].setdefault("axes",[])
                var=text_id(var,location+" binder")
                child(3,"bool" if syms[key]["sort"]=="binary-vector-set" else "number",{**env,var:axis})
                return "prop"
            if op == "rat" and len(args) == 2 and all(type(a) is int for a in args):
                if abs(args[0]) <= 10**9 and 1 <= args[1] <= 10**9:
                    return "number"
                bad("有理数须提供整数分子和正整数分母（绝对值最多 10^9）")
            if op == "size" and len(args) == 1 and isinstance(args[0], str) and args[0] in axes:
                return "number"
            if op=="sizeIn" and len(args)==2 and isinstance(args[0],str) and args[0] in axes and parent_indices(args[1]):
                return "number"
            if op == "idxEq" and len(args) == 2:
                if index_axis(args[0]) != index_axis(args[1]):
                    bad("只能比较同一集合中的下标")
                return "prop"
            if op == "indexValue" and len(args) == 1:
                index_axis(args[0])
                return "number"
            if op == "hasValue" and len(args)==1:
                child(0,"optional-number")
                return "prop"
            if op == "valueOr" and len(args)==2:
                child(0,"optional-number")
                child(1,"number")
                return "number"
            if op == "ifProp" and len(args) == 3:
                child(0, "prop")
                output = child(1)
                child(2, output)
                return output
            if op == "not" and len(args) == 1:
                child(0, "prop")
                return "prop"
            if op == "or" and len(args) >= 2:
                for i in range(len(args)):
                    child(i, "prop")
                return "prop"
            if op in ("div", "min", "max") and len(args) == 2:
                child(0, "number")
                child(1, "number")
                return "number"
            if op == "pi" and not args:
                return "number"
            if op == "powNat" and len(args) == 2 and type(args[1]) is int and 0 <= args[1] <= 64:
                child(0, "number")
                return "number"
            if op in ("abs", "sqrt") and len(args) == 1:
                child(0,"number")
                return "number"
        if op == "at" and args and isinstance(args[0], str) and args[0] in syms:
            s = syms[args[0]]
            if input_only and s["kind"] == "decision":
                bad("输入条件引用了决策变量")
            order = [index_axis(a) for a in args[1:]]
            if order != s.setdefault("axes", order):
                bad(f"{args[0]} 的下标未绑定或与其声明的轴次序不一致")
            if native and s["sort"]=="vector-function":
                return ("vector-function",tuple(s["argument_axes"]))
            if native and s["sort"] in ("index","embedding"):
                return ("index",s["target_axis"])
            if native and s["sort"] in ("binary-vector-set","real-vector-set"):
                return (s["sort"],s["vector_axis"])
            return "number" if native and s["sort"] == "nat" else s["sort"]
        if native and op in ("sumIn", "allIn", "someIn") and len(args) == 4:
            v = text_id(args[0], location + " binder")
            if not isinstance(args[1], str) or args[1] not in axes:
                bad("子集合未声明")
            if not parent_indices(args[2]):
                bad("子集合的父下标未绑定")
            sort = "number" if op == "sumIn" else "prop"
            child(3, sort, {**env, v: args[1]})
            return sort
        if (op in ("sum", "all", "some") or native and op == "prod") and len(args) == 3:
            v = text_id(args[0], location + " binder")
            if not isinstance(args[1], str) or args[1] not in axes:
                bad("集合未声明")
            sort = "number" if op in ("sum", "prod") else "prop"
            child(2, sort, {**env, v: args[1]})
            return sort
        if op == "true" and not args:
            return "prop"
        if op == "bool" and len(args) == 1 and type(args[0]) is bool:
            return "bool"
        if op in ("binary", "nat") and len(args) == 1:
            child(0, "number")
            return "prop"
        if op == "and" and len(args) >= 2:
            for i in range(len(args)):
                child(i, "prop")
            return "prop"
        if op in ("add", "mul", "sub", "le", "lt", "ge", "gt", "implies", "eq") and len(args) == 2:
            s = child(0, None if op == "eq" else "prop" if op == "implies" else "number")
            child(1, s)
            return "number" if op in ("add", "mul", "sub") else "prop"
        if op == "if" and len(args) == 3:
            cond = args[0]
            if not isinstance(cond, list) or len(cond) != 3 or cond[0] != "eq":
                bad("if 的条件须为布尔量的相等比较")
            child(0, "prop")
            if term(cond[1], env, input_only, location + ".condition", depth + 1) != "bool":
                bad("if 只支持布尔量相等比较")
            result = child(1)
            child(2, result)
            return result
        bad(f"运算未定义、读取对象未声明或参数个数错误：{op!r}")

    ids = set()
    for i, r in enumerate(doc["formulas"]):
        p = f"formulas[{i}]"
        shape(r, ("id", "meaning", "kind", "expr"), p, ("quote",))
        k = text_id(r["id"], p + ".id")
        if k in ids or r["kind"] not in ("objective", "input", "constraint"):
            raise Invalid(f"{p} 行号重复或类别错误")
        ids.add(k)
        text_id(r["meaning"], p + ".meaning")
        if "quote" in r:
            text_id(r["quote"], p + ".quote")
        val = term(r["expr"], {}, r["kind"] == "input", p + ".expr")
        if val != ("number" if r["kind"] == "objective" else "prop"):
            raise Invalid(f"{p} 的表达式结果不符合行类别")
    if sum(r["kind"] == "objective" for r in doc["formulas"]) != 1:
        raise Invalid("必须恰有一项目标公式")
    for key, s in syms.items():
        if "axes" not in s:
            raise Invalid(f"{key} 未在公式中使用；请在声明中给出它的轴")
        if native and s["sort"]=="embedding" and len(s["axes"])!=1:
            raise Invalid(f"{key} 的 embedding 需要一个来源轴")
    return list(syms.values())
