import Repair
set_option autoImplicit false
namespace Business0464
theorem rawMismatch :
    ¬ ∀ p : GParam, PlanGraph.Strict.AllFeasible (WholeReference.model p) (submitted p) :=
  fun pairs => checkedClaim (fun p => PlanGraph.Strict.allFeasible_iff.mp (pairs p))
end Business0464
#print axioms Business0464.rawMismatch
#print axioms R15.result

-- BUSINESS EXTENSION
noncomputable section
namespace Business0464
open Aid CompleteReliefEpigraph Finset
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {p : GParam}
theorem cost (p : GParam) (d : GInput p) (x : GPlan p) :
    (submitted p).value d x = (original p).value d x := by
  simp only [submitted,original,bit,mul_comm,add_assoc]

def bill (d : Input p) (x : Plan p) (q : IL p Bool) (a b : TIL p ℝ) (u : IL p ℝ)
    (r : EL p ℝ) (f g : TI p ℝ) (o z : E p → ℝ) :=
  (∑ t, ∑ i, (f t i * ((∑ l, bit (q i l) * (a t i l - u i l*x.stock t i)) -
       (1 - ∑ l, bit (q i l)) * x.stock t i) + g t i * ∑ l, bit (q i l) * b t i l)) +
  (∑ e, (o e * cap d q r e (d.source e) + z e * cap d q r e (d.target e))) -
  ((∑ t, ∑ i, ∑ l, (x.demandRate t i l*a t i l + x.supplyRate t i l*b t i l)) +
   (∑ i, ∑ l, (x.usageRate i l*u i l + x.occurrenceRate i l*bit (q i l))) +
   (∑ e, ∑ l, x.roadRate e l*r e l))

theorem billAt (d : Input p) (x : Plan p) (v : Scenario p) :
    bill d x v.hit (fun t i l => endpoint (d.demand t i l) (v.demandUpper t i l))
      (fun t i l => endpoint (d.supply t i l) (v.supplyUpper t i l))
      (fun i l => endpoint (d.usability i l) (v.useUpper i l))
      (fun e l => endpoint (d.available e l) (v.roadUpper e l))
      v.balance v.procurement v.origin v.destination = inner d x v := by
  simp only [bill,cap,inner,mul_add,mul_sub,add_mul,sub_mul,one_mul,mul_one,
    Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_assoc,mul_left_comm,mul_comm]
  have ti (f : T p → I p → ℝ) : (∑ t, ∑ i, f t i) = ∑ i, ∑ t, f t i := Finset.sum_comm
  have lt' (f : L p → T p → ℝ) : (∑ l, ∑ t, f l t) = ∑ t, ∑ l, f l t := Finset.sum_comm
  simp only [ti,lt']
  ring

def lower (d : Input p) (e : E p) (a : ℝ) := 0 ≤ a ∨
  ∃ t, 0 < d.volume t ∧ (d.transport t e - d.holding t - d.shortage t)/d.volume t ≤ a

lemma minChoice (l : List ℝ) (z : ℝ) :
    l.foldl min z = z ∨ l.foldl min z ∈ l := by
  induction l generalizing z with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases ih (min z a) with h|h
    · rw [h]
      rcases le_total z a with e|e
      · exact Or.inl (min_eq_left e)
      · exact Or.inr (by rw [min_eq_right e];simp)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem lowerEq (d : Input p) (e : E p) (a : ℝ) :
    lower d e a ↔ roadLower d e ≤ a := by
  constructor
  · rintro (h|⟨t,b,h⟩)
    · exact (limit (d:=d) e).1.trans h
    · exact ((limit (d:=d) e).2 t b).trans h
  · intro h
    unfold roadLower at h
    rcases minChoice ((List.finRange p.items).map fun t => if 0<d.volume t then
      (d.transport t e-d.holding t-d.shortage t)/d.volume t else 0) 0 with u|u
    · exact Or.inl (u ▸ h)
    · obtain ⟨t,_,ht⟩ := List.mem_map.mp u
      rw [← ht] at h
      split at h
      · exact Or.inr ⟨t,by assumption,h⟩
      · exact Or.inl h
def chooseEnd (s : Support) (a : ℝ) : Bool := if a = s.lower then false else true
lemma chosen (s : Support) (a : ℝ) (h : a = s.lower ∨ a = s.upper) :
    endpoint s (chooseEnd s a) = a := by
  unfold chooseEnd
  split
  · exact (by assumption : a = s.lower).symm
  · exact (h.resolve_left (by assumption)).symm

lemma disj (s : Support) (b : Bool) :
    endpoint s b = s.lower ∨ endpoint s b = s.upper := by cases b <;> simp [endpoint]

theorem direct (d : Input p) (hd : supportOK d) (hr : roadOK d) (x : Plan p) :
    (original p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨st,_,_,k⟩
    refine ⟨st,hr,?_,?_⟩
    · intro q a b u r H
      let D : TI p ℝ := fun t i => (∑ l, bit (q i l) * (a t i l - u i l*x.stock t i)) -
         (1 - ∑ l, bit (q i l)) * x.stock t i
      let U : TI p ℝ := fun t i => ∑ l, bit (q i l) * b t i l
      have pos : ∀ t i, 0 ≤ U t i := by
        intro t i
        apply Finset.sum_nonneg
        intro l _
        have z := ((hd.2.2.2.2.2.1 t i l).2.1).trans (H.1 t i l).2.1
        exact mul_nonneg (by unfold bit;split <;> norm_num) z
      obtain ⟨a1,a2,a3,a4,C,Y,V⟩ := recourse hr q r (fun e l => (H.2.2 e l).1) D U pos
      refine ⟨a1,a2,a3,a4,?_,Y,V⟩
      intro t i
      obtain ⟨c1,c2,c3,c4,c5⟩ := C t i
      exact ⟨c1,⟨c2,c3⟩,c4,c5⟩
    intro q a b u r f g o z H
    obtain ⟨⟨A,U,R⟩,F,O,Z⟩ := H
    let v : Scenario p := ⟨q,fun i l => chooseEnd (d.usability i l) (u i l),
      fun t i l => chooseEnd (d.demand t i l) (a t i l),
      fun t i l => chooseEnd (d.supply t i l) (b t i l),
      fun e l => chooseEnd (d.available e l) (r e l),f,g,o,z⟩
    have hv : bounded d v := by
      refine ⟨?_,?_,Z⟩
      · intro t i
        obtain ⟨⟨a1,a2⟩,⟨a3,a4⟩,a5⟩ := F t i
        exact ⟨a1,a2,a3,a4,a5⟩
      intro e
      obtain ⟨⟨u1,u2⟩,v1,v2⟩ := O e
      exact ⟨(lowerEq d e _).mp u2,u1,(lowerEq d e _).mp v2,v1⟩
    have m := k v hv
    rw [amountEq, ← billAt] at m
    have ea := fun t i l => chosen (d.demand t i l) _ (A t i l).1
    have eb := fun t i l => chosen (d.supply t i l) _ (A t i l).2
    have eu := fun i l => chosen (d.usability i l) _ (U i l)
    have er := fun e l => chosen (d.available e l) _ (R e l)
    simp only [v,ea,eb,eu,er] at m
    exact m
  · rintro ⟨st,_,_,k⟩
    refine ⟨st,hr,recourse hr,?_⟩
    intro v h
    rw [amountEq,← billAt]
    apply k
    refine ⟨⟨fun t i l => ⟨disj _ _,disj _ _⟩,fun i l => disj _ _,fun e l => disj _ _⟩,?_,?_,h.2.2⟩
    · intro t i
      obtain ⟨a,b,c,g,j⟩ := h.1 t i
      exact ⟨⟨a,b⟩,⟨c,g⟩,j⟩
    intro e
    obtain ⟨a,b,c,g⟩ := h.2.1 e
    exact ⟨⟨b,(lowerEq d e _).mpr a⟩,g,(lowerEq d e _).mpr c⟩

theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (publicRoads p) (submitted p) := by
  apply PlanGraph.Strict.allFeasible_iff.mpr
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    exact ⟨x,(direct d hd.1 hd.2 x).mp ((same hd.1 hd.2 x).mp hx),rfl,cost p d x⟩
  · intro d hd x hx
    exact ⟨x,(same hd.1 hd.2 x).mpr ((direct d hd.1 hd.2 x).mpr hx),rfl,(cost p d x).symm⟩
end Business0464
end
#print axioms Business0464.allPairs
