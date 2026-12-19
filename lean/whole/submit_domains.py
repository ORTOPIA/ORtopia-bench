"""Kernel obligations for partial arithmetic in submitted ASTs.

A branch or implication guards only the expressions evaluated inside it.
Indices bound by sums, products, or either quantifier are arbitrary.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class ArithmeticGuard:
    row: int
    kind: str
    operation: str
    operand: str
    scope: tuple


class Incomplete(Exception):
    def __init__(self, indices):
        self.indices=indices


def collect(row,kind,tree,render,bind):
    found=[]
    def visit(node,env,depth,scope):
        if not isinstance(node,list):
            return
        op,*args=node
        if op=="applyVectors":
            visit(args[0],env,depth+1,scope)
            for vector in args[1:]:
                var,card,body,inner=bind(vector,env,depth)
                visit(body,inner,depth+1,(*scope,(var,"Fin ("+card+")",True)))
            return
        if op in ("size","sizeIn"):
            return  # Axis and owner names are metadata, including owner lists.
        if op in ("sum","prod","all","some","sumIn","allIn","someIn","inVectorSet"):
            var,cardinality,body,inner=bind(args[1:] if op=="inVectorSet" else args,env,depth)
            visit(body,inner,depth+1,(*scope,(var,"Fin ("+cardinality+")",True)))
            return
        if op in ("if","ifProp","implies"):
            visit(args[0],env,depth+1,scope)
            cond=render(args[0],env,depth+1)
            visit(args[1],env,depth+1,(*scope,(f"branch{depth}",cond,False)))
            if op!="implies":
                visit(args[2],env,depth+1,(*scope,(f"branch{depth}","¬ ("+cond+")",False)))
            return
        if op in ("div", "sqrt"):
            operand = args[1] if op == "div" else args[0]
            found.append(ArithmeticGuard(row,kind,op,render(operand,env,depth+1),scope))
        for arg in args:
            visit(arg,env,depth+1,scope)
    visit(tree,{},0,())
    return tuple(dict.fromkeys(found))


def obligation(n,guard,profile,doc):
    from . import submit_proofs as f
    binder,_=f.bindings(guard.kind)
    body=guard.operand+" ≠ 0" if guard.operation == "div" else "0 ≤ "+guard.operand
    for name,typ,isindex in reversed(guard.scope):
        body=f"∀ ({name} : {typ}), "+body if isindex else f"({typ}) → "+body
    # A predicate defining the input domain must itself have a value even on
    # a rejected instance. Constraint expressions may inspect any assignment
    # on an admitted instance. Objectives are evaluated at feasible assignments.
    if guard.kind!="input":
        body=valid_scope(guard.kind)+" → "+body
    src=[f"def domain{n} : Finding (∀ {binder}, {body}) := by","  classical","  first",
         "  | solve | apply Finding.equivalent; intros; first | solve | norm_num at * | solve_by_elim [ne_of_gt, ne_of_lt]",
         "  | apply Finding.equivalent"]
    names=["p","d"]+(["x"] if guard.kind!="input" else [])
    if guard.kind=="input":
        src.append("    intro "+" ".join(names))
    else:
        src.append("    intro "+" ".join(names+["valid"]))
        split="⟨hData,hPlan⟩" if guard.kind=="objective" else "hData"
        src.append(f"    rcases valid with {split} | {split}")
    if guard.scope:
        src.append("    all_goals intro "+" ".join(v for v,_,_ in guard.scope))
    if guard.kind!="input":
        tags=list(profile.rows.values())
        for prefix,rows in [("gold",tags),("sub",[(r["kind"],None,None) for r in doc["formulas"]])]:
            idx=[j for j,r in enumerate(rows) if r[0]=="input"]
            ds=[f"{prefix}{i}" for i in idx]
            hs=[f"data{i}" for i in range(len(ds))]
            src.append("    ·")
            if prefix=="gold": src.append("      rw [cover_input p d] at hData")
            src.append("      simp only ["+", ".join((["actual_input"] if prefix=="sub" else [])+ds+list(profile.unfold))+"] at hData")
            if len(ds)>1: src.append("      rcases hData with ⟨"+", ".join(hs)+"⟩")
            elif len(ds)==1: src.append("      have data0 := hData")
            steps=discharge(guard,hs)
            if guard.kind=="objective":
                plan_ids=[i for i,r in enumerate(rows) if r[0]=="constraint"]
                ds_plan=[f"{prefix}{i}" for i in plan_ids]
                hs_plan=[f"plan{i}" for i in range(len(ds_plan))]
                expanded = ["rw [cover_constraint p d x] at hPlan"] if prefix=="gold" else []
                expanded.append("simp only ["+", ".join((["actual_constraint"] if prefix=="sub" else [])+
                                ds_plan+list(profile.unfold))+"] at hPlan")
                if len(ds_plan)>1: expanded.append("rcases hPlan with ⟨"+", ".join(hs_plan)+"⟩")
                elif ds_plan: expanded.append("have plan0 := hPlan")
                steps=["first","  |",*("    "+t for t in steps),"  |",*("    "+t for t in expanded),
                       *("    "+t for t in discharge(guard,hs+hs_plan))]
            src.extend("      "+t for t in steps)
    else:
        src.extend("    "+t for t in discharge(guard,[]))
    src.append("  | exact .unknown")
    return "\n".join(src)


def valid_scope(kind):
    gold="(gradingModel p).accepts d"
    sub="actual_input p d"
    if kind=="objective":
        gold=f"({gold} ∧ (gradingModel p).feasible d x)"
        sub=f"({sub} ∧ actual_constraint p d x)"
    return f"({gold} ∨ {sub})"


def discharge(guard,hs):
    vs=[n for n,_,isindex in guard.scope if isindex]
    # Expose paired lower/upper bounds at in-scope indices, independently of
    # the names or order of the participant's input rows.
    facts=[]
    for i,h in enumerate(hs):
        for v in vs:
            facts += [f"try (have pair{i}_{v} : _ ∧ _ := {h} {v}; "
                      f"obtain ⟨boundL{i}_{v}, boundR{i}_{v}⟩ := pair{i}_{v})"]
    return ["first",
            "  | solve | norm_num at *",
            "  | solve | solve_by_elim [ne_of_gt, ne_of_lt, Ne.symm]",
            "  | solve | positivity",
            "  |", *["    "+t for t in facts],
            "    first",
            "      | solve | solve_by_elim [mul_ne_zero, ne_of_gt, ne_of_lt, Ne.symm, sub_ne_zero.mpr]",
            "      | solve | apply ne_of_gt; apply add_pos_of_pos_of_nonneg <;> first | solve_by_elim | "
            "(apply nativeSumNonnegative; intro k; split <;> first | exact le_refl _ | solve_by_elim)",
            "      | solve | linarith",
            "      | solve | positivity",
            # Never use an evar-backed success branch that leaves goals open.
            "      | solve | norm_num at *"]


def verify(compiler,work,profile,doc,guards):
    from . import submit_proofs as f
    if not guards: return
    bad=set()
    for start in range(0,len(guards),12):
        block=guards[start:start+12]
        name=f"Domains{start//12}"
        ns=[f"domain{i}" for i in range(start,start+len(block))]
        text=["import Predicates","open WholeReference Pilot ModelJudge","open scoped BigOperators",
              "set_option linter.unreachableTactic false","set_option linter.unusedVariables false","noncomputable section"]
        text.extend(obligation(i,g,profile,doc) for i,g in enumerate(block,start))
        f.module(compiler,work,name,"\n".join(text))
        statuses=f.findings(compiler,work,[name],ns)
        bad.update(g.row for n,g in zip(ns,block,strict=True) if statuses[n]!="equivalent")
    if bad: raise Incomplete(sorted(bad))
