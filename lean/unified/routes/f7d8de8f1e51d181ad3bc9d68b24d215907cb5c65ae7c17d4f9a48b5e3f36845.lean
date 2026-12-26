import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
open Routes
set_option maxRecDepth 7000
set_option maxHeartbeats 7900000
-- The service graph, like the route graph, has no self arc. Only the final quantifier changes.
def arcTiming {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ r j, 0 ≤ x.robotArrival r j ∧ (j ≠ first p.shelves →
    d.firstRobotWalk r j * bit ((x.robotPath r).arc (first p.shelves) j) ≤ x.robotArrival r j)) ∧
  (∀ a j, 0 ≤ x.pickerArrival a j ∧ (j ≠ first p.shelves →
    d.firstPickerWalk a j * bit ((x.pickerPath a).arc (first p.shelves) j) ≤ x.pickerArrival a j)) ∧
  (∀ r s, 0 ≤ x.pickStart r s ∧ x.pickStart r s ≤ d.startM s * bit (x.robotVisits r s) ∧
    x.robotArrival r (actual s) ≤ d.startM s * bit (x.robotVisits r s)) ∧
  (∀ a s, x.pickerArrival a (actual s) ≤ d.startM s * bit (x.pickerVisits a s)) ∧
  (∀ r s j, j ≠ first p.shelves → j ≠ actual s →
    x.pickStart r s + duration d x r s + d.robotWalk s j -
      d.robotWalkM s j*(1-bit ((x.robotPath r).arc (actual s) j)) ≤ x.robotArrival r j ∧
    ∀ a, x.pickStart r s + duration d x r s + d.pickerWalk s j -
      d.pickerWalkM s j*(1-bit ((x.pickerPath a).arc (actual s) j)) ≤ x.pickerArrival a j) ∧
  (∀ r s a, max (x.robotArrival r (actual s)) (x.pickerArrival a (actual s)) -
    d.startM s*(2-bit (x.robotVisits r s)-bit (x.pickerVisits a s)) ≤ x.pickStart r s) ∧
  (∀ r q s, r ≠ q → x.pickStart r s + duration d x r s -
    d.serviceM*(1-bit ((x.queue s).arc (actual r) (actual q))) ≤ x.pickStart q s)


def arcRef (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p × ℝ
  accepts := fun d => 0 < p.robots ∧ 0 ≤ d.pathM ∧ 0 ≤ d.serviceOrderM
  feasible := fun d y => let x := y.1
                         assignmentOk d x ∧ arcTiming d x ∧
                           (∀ r, pathOk (x.robotPath r) (x.robotVisits r) d.pathM) ∧
                           (∀ a, pathOk (x.pickerPath a) (x.pickerVisits a) d.pathM) ∧
                           (∀ s, pathOk (x.queue s) (fun r => x.robotVisits r s) d.serviceOrderM) ∧
                           (∀ r, x.robotArrival r (last p.shelves) ≤ y.2) ∧
                           ∃ r, x.robotArrival r (last p.shelves) = y.2
  observe := fun _ y => repack y.1
  value := fun _ y => y.2
  sense := .min

variable {d : GInput p}
lemma toArc (hM : 0 ≤ d.pathM) (hs : 0 ≤ d.serviceOrderM)
    {y : (arcRef p).Raw d} (hy : (arcRef p).feasible d y) :
    (submitted p).feasible d (repack y.1) ∧
    (submitted p).value d (repack y.1) = (arcRef p).value d y := by
  let x := y.1
  obtain ⟨⟨ord,staff,q,demand,stock,loads,ps,rs⟩,⟨ra,pa,rt,pt,mov,meet,serial⟩,rp,pp,qp,upper,att⟩ := hy
  have rr := fun r => clip (rp r) hM
  have pr := fun a => clip (pp a) hM
  have qr := fun s => clip (qp s) hs
  constructor
  · refine ⟨?_,?_,fun r s => (staff s).2.2 r,?_,fun r s => (q r s).1,
      fun r u => (demand r u).symm,stock,loads,
      fun r => (rr r).1,fun r => (rr r).2.1,fun r => (rr r).2.2.1,fun r => (rr r).2.2.2,
      fun a => (pr a).1,fun a => (pr a).2.1,fun a => (pr a).2.2.1,fun a => (pr a).2.2.2,
      fun s => (qr s).1,fun s => (qr s).2.1,fun s => (qr s).2.2.1,fun s => (qr s).2.2.2,
      ?_,?_,?_,?_,?_,?_,?_,fun s r k hk => serial r k s hk,?_,?_⟩
    · intro r
      have h := Nat.cast_le (α := ℝ) |>.mpr (ord r)
      simpa [repack] using h
    · intro s
      exact le_min (staff s).1 (staff s).2.1
    · intro r s u
      have a := (q r s).2 u
      exact ⟨⟨a.1,a.2.1⟩,a.2.2⟩
    · intro r j
      split
      · rename_i e
        exact if_pos e
      · rename_i e
        dsimp only [repack,first]
        rw [if_neg e]
        exact ⟨(ra r j).1,(ra r j).2 e⟩
    · intro r s j e
      dsimp only [repack,first]
      rw [if_neg e.1]
      exact (mov r s j e.1 e.2).1
    · intro a j
      split
      · rename_i e
        exact if_pos e
      · rename_i e
        dsimp only [repack,first]
        rw [if_neg e]
        exact ⟨(pa a j).1,(pa a j).2 e⟩
    · intro r a s j e
      dsimp only [repack,first]
      rw [if_neg e.1]
      exact (mov r s j e.1 e.2).2 a
    · intro r s
      dsimp only [repack,first]
      have es := noninitial s
      unfold actual first at es
      rw [if_neg es]
      exact ⟨(rt r s).2.2, (rt r s).1,(rt r s).2.1⟩
    · intro a s
      dsimp only [repack,first]
      have es := noninitial s
      unfold actual first at es
      rw [if_neg es]
      exact pt a s
    · intro r a s
      dsimp only [repack,first]
      have es := noninitial s
      unfold actual first at es
      simp only [if_neg es]
      exact meet r s a
    · intro a b e
      have g := Nat.cast_le (α := ℝ) |>.mpr (rs a b e.1 e.2)
      simpa [repack] using g
    · intro a b e
      simpa only [repack,bit,mul_comm] using ps a b e.1 e.2
  · change sSup (Set.range (fun r => (repack x).robotArrival r (last p.shelves))) = y.2
    have e : (fun r => (repack x).robotArrival r (last p.shelves)) =
        (fun r => x.robotArrival r (last p.shelves)) := funext (fun _ => if_neg different)
    rw [e]
    exact IsGreatest.csSup_eq ⟨att,by rintro _ ⟨r,rfl⟩; exact upper r⟩


lemma fromArc (ad : (gold p).accepts d)
    {x : GPlan p} (hx : (submitted p).feasible d x) :
    (arcRef p).feasible d (x,(submitted p).value d x) := by
  obtain ⟨ord,staff,support,quant,prod,demand,stock,loads,
    rd,re,rl,rc,pd,pe,pl,pc,qd,qe,ql,qc,ra,rm,pa,pm,rt,pt,meet,serial,rs,ps⟩ := hx
  have rp := fun r => expand (r := x.robotPath r) (v := x.robotVisits r)
      (M := d.pathM) (rd r) (re r) (rl r) (rc r)
  have pp := fun a => expand (r := x.pickerPath a) (v := x.pickerVisits a)
      (M := d.pathM) (pd a) (pe a) (pl a) (pc a)
  have qp := fun s => expand (r := x.queue s) (v := fun r => x.robotVisits r s)
      (M := d.serviceOrderM) (qd s) (qe s) (ql s) (qc s)
  refine ⟨⟨?_,?_,?_,fun r u => (demand r u).symm,stock,loads,?_,?_⟩,
    ⟨?_,?_,?_,pt,?_,fun r s a => meet r a s,?_⟩,rp,pp,qp,?_⟩
  · intro r
    apply (Nat.cast_le (α := ℝ)).mp
    simpa using ord r
  · intro s
    exact ⟨(le_min_iff.mp (staff s)).1, (le_min_iff.mp (staff s)).2,fun r => support r s⟩
  · intro r s
    exact ⟨prod r s,fun u => ⟨(quant r s u).1.1,(quant r s u).1.2,(quant r s u).2⟩⟩
  · intro a b lt eq
    simpa only [bit,mul_comm] using ps a b ⟨lt,eq⟩
  · intro a b lt eq
    apply (Nat.cast_le (α := ℝ)).mp
    simpa using rs a b ⟨lt,eq⟩
  · intro r j
    have h := ra r j
    split at h
    · rename_i e
      exact ⟨le_of_eq h.symm, fun ne => (ne e).elim⟩
    · exact ⟨h.1,fun _ => h.2⟩
  · intro a j
    have h := pa a j
    split at h
    · rename_i e
      exact ⟨le_of_eq h.symm, fun ne => (ne e).elim⟩
    · exact ⟨h.1,fun _ => h.2⟩
  · intro r s
    exact ⟨(rt r s).2.1,(rt r s).2.2,(rt r s).1⟩
  · intro r s j e f
    exact ⟨rm r s j ⟨e,f⟩,fun a => pm r a s j ⟨e,f⟩⟩
  · intro r k s h; exact serial s r k h
  · let f := fun r => x.robotArrival r (last p.shelves)
    haveI : Nonempty (Robot p) := ⟨⟨0,ad⟩⟩
    obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have best : IsGreatest (Set.range f) (f r) :=
      ⟨⟨r,rfl⟩,by rintro _ ⟨a,rfl⟩; exact hr a (Finset.mem_univ _)⟩
    exact ⟨fun a => (hr a (Finset.mem_univ _)).trans_eq best.csSup_eq.symm,⟨r,best.csSup_eq.symm⟩⟩

lemma graph (p : GParam) : PlanGraph.Equivalent (arcRef p) (participant p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd y hy
    obtain ⟨h,e⟩ := toArc hd.2.1 hd.2.2 hy
    exact ⟨_,h,compressTwice _,e⟩
  · intro d hd x hx
    exact ⟨_,fromArc hd.1 hx,rfl,rfl⟩
-- The alternative reading keeps the unselected self-comparison.
-- On multiple robots the diagonal bound follows from the other service constraints.
-- On one robot a sufficient bound only counts stocked, demanded items.
theorem result (p : GParam) : PlanGraph.Equivalent (arcRef p) (participant p) ∧
    PlanGraph.Equivalent (checked p) (participant p) ∧
    ∀ d : GInput p, (checked p).accepts d → ∀ x v,
      PlanGraph.Reachable (checked p) d x v ↔ PlanGraph.Reachable (arcRef p) d x v := by
  refine ⟨graph p,wider p,?_⟩
  intro d hd x v
  have h : (arcRef p).accepts d := ⟨hd.1,hd.2.1,hd.2.2.1⟩
  exact ((wider p).2 d hd x v).trans ((graph p).2 d h x v).symm
end R15
end
#check R15.result
#print axioms R15.result
