"""Verify an existing pilot contract's whole graph without arithmetic axioms.

The record wrapper may change between the contract and the submitted AST.
In particular the only decision field can itself be the observed plan.
No algebraic laws are assumed for the operations in Pilot.Numbers.
"""


def masked_transfer(contract, reference):
    """Try an existing contract law for interchanging masked sums.

    The signatures only identify a possible proof. Both transfers, including
    observations and objective values, are checked against the live models.
    """
    if "sum_mask_swap" not in contract or not all(
            name in contract + reference for name in ("uses", "flow", "shortage", "capacity")):
        return None
    return """
open Contract PlanGraph

/-- The common path mask does not depend on the order. The contract's
    additive laws permit interchanging the two sums, even for empty axes.
    The planning criterion uses only the reference's input predicate. -/
theorem maskTransfers (p : GParam) :
    Equivalent (asModel p (Reference.model p)) (submitted p) := by
  refine equivalentOfTransfers ?_ ?_ ?_
  · rfl
  · intro d _ x hx
    change Decision p at x
    refine ⟨(x.flow, x.shortage), ?_, rfl, rfl⟩
    rcases hx with ⟨hb,hc,hf,hs,_⟩
    refine ⟨hb,?_,hf,hs⟩
    intro l
    have equal := sum_mask_swap p p.order p.path (d.uses l) x.flow
    exact equal ▸ (show Pilot.sum p.order (fun i =>
      Pilot.sum p.path (fun j => if d.uses l j = true then x.flow i j else 0)) ≤
      d.capacity l from hc l)
  · intro d _ y hy
    change Plan p at y
    refine ⟨⟨y.1, y.2⟩, ?_, rfl, rfl⟩
    rcases hy with ⟨hb,hc,hf,hs⟩
    refine ⟨hb,?_,hf,hs,trivial⟩
    intro l
    have equal := sum_mask_swap p p.order p.path (d.uses l) y.1
    exact equal.symm ▸ (show Pilot.sum p.path (fun j =>
      if d.uses l j = true then Pilot.sum p.order (fun i => y.1 i j) else 0) ≤
      d.capacity l from hc l)

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent
    (Contract.asModel p (Reference.model p)) (submitted p)) :=
  .equivalent maskTransfers
end
#print axioms finding
#reduce finding.status
"""


def indicator_transfer(contract, reference):
    if not all(s in contract + reference for s in
               ("assigned", "opened", "marked")):
        return None
    return """
open Contract PlanGraph
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent
    (Contract.asModel p (Reference.model p)) (submitted p)) := by
  apply Pilot.Finding.equivalent
  intro p
  refine equivalentOfTransfers ?_ ?_ ?_
  · rfl
  · intro d _ x hx
    change Decision p at x
    rcases hx with ⟨ha,hb,hc,hr,⟨ho,hi,hm⟩,_⟩
    exact ⟨((x.opened,x.assigned),x.marked),⟨hb,ha,hc,hr,ho,hi,hm⟩,rfl,rfl⟩
  · intro d _ y hy
    rcases hy with ⟨hb,ha,hc,hr,ho,hi,hm⟩
    exact ⟨⟨y.1.1,y.1.2,y.2⟩,⟨ha,hb,hc,hr,⟨ho,hi,hm⟩,trivial⟩,rfl,rfl⟩
end
#print axioms finding
#reduce finding.status
"""


def source(prefix):
    return prefix + """
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  Contract.asModel p (Reference.model p)

private theorem everyColumn {I J : Type} {f : J → I → Bool} {P : I → Prop}
    (covered : ∀ i, ∃ j, f j i = true) :
    ∀ i, (∀ j, f j i = false) → P i := by
  intro i h
  obtain ⟨j,hj⟩ := covered i
  rw [h j] at hj
  contradiction

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 280000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d _ x hx
      refine ⟨(gold p).observe d x, ?_, rfl, rfl⟩
      dsimp only [submitted, gold, Contract.asModel, Reference.model] at hx ⊢
      repeat' apply And.intro
      all_goals ortopia_from hx
    · intro d _ x hx
      refine ⟨⟨x.1, x.2⟩, ?_, rfl, rfl⟩
      dsimp only [submitted, gold, Contract.asModel, Reference.model] at hx ⊢
      repeat' apply And.intro
      all_goals first | exact True.intro | ortopia_from hx
  | ortopia_try 400000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      first
      | refine ⟨x, ?_, rfl, rfl⟩
      | refine ⟨(gold p).observe d x, ?_, rfl, rfl⟩
      | refine ⟨⟨x⟩, ?_, rfl, rfl⟩
      | refine ⟨⟨x.1, x.2⟩, ?_, rfl, rfl⟩
      | refine ⟨⟨x.1, x.2.1, x.2.2⟩, ?_, rfl, rfl⟩
      | refine ⟨⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, ?_, rfl, rfl⟩
      | refine ⟨⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩, ?_, rfl, rfl⟩
      simp only [submitted, gold, Contract.asModel, Reference.model,
        Pilot.binary, true_and, and_true, forall_and] at hx ⊢
      all_goals
        first
        | simpa only [and_assoc, and_left_comm, and_comm] using hx
        | ortopia_from hx
        | simp only [gold, Contract.asModel, Reference.model] at hd
          repeat' apply And.intro
          all_goals first | ortopia_from hx | (apply everyColumn; ortopia_from hd)
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
