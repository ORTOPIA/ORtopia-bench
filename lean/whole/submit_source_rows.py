"""Split reviewed universally quantified conjunctions, preserving their guards.

This operates on referee-authored source trees. A per-problem Lean coverage theorem
must still prove that the resulting rows reconstruct the pinned reference.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Clause:
    tag: str
    meaning: str
    expr: object


def expand(kind,tree):
    rows={}
    def visit(node,wrappers):
        if isinstance(node,Clause):
            expr=node.expr
            for prefix in reversed(wrappers):
                expr=[*prefix,expr]
            if node.tag in rows:
                raise ValueError(f"Duplicate source clause {node.tag}")
            rows[node.tag]=(kind,[node.meaning],expr)
            return node.expr
        op,*args=node
        if op=="and":
            return [op,*(visit(child,wrappers) for child in args)]
        if op in ("all","allIn","implies"):
            prefix=[op,*args[:-1]]
            return [*prefix,visit(args[-1],(*wrappers,prefix))]
        if op=="ifProp":
            cond,yes,no=args
            return [op,cond,visit(yes,(*wrappers,["implies",cond])),
                    visit(no,(*wrappers,["implies",["not",cond]]))]
        raise ValueError(f"Source expression outside a named clause: {op}")
    shape=visit(tree,())
    return rows,shape


ITE_LEMMA="""theorem sourceIteProp (c a b : Prop) [Decidable c] :
    (if c then a else b) ↔ ((c → a) ∧ (¬c → b)) := by by_cases h:c <;> simp [h]
"""


def coverage(kind,indices,normalize=()):
    args="p d" if kind=="input" else "p d x"
    pred="accepts d" if kind=="input" else "feasible d x"
    source_defs=", ".join(("gradingModel","WholeReference.model","shape_"+kind,*normalize))
    parts=", ".join(("shape_"+kind,*(f"gold{i}" for i in indices),"sourceIteProp","forall_and","and_assoc"))
    return (f"  have source : (gradingModel p).{pred} ↔ shape_{kind} {args} := by\n"
            f"    simp only [{source_defs}]\n    all_goals rfl\n  rw [source]\n  simp only [{parts}]")
