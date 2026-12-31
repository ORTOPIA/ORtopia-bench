import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open WholeReference PlanGraph Classical
open scoped BigOperators
namespace R20Charge
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 6200

/- Hold the entire trajectory, pickup clock and passenger identities fixed.
   Isolate the omitted term even for a route with arbitrarily many stops. -/
variable {p : Parameter}
def account (missing : Bool) (d : Input p) (h : H p) (v : V p) (issued : Anchor p) :
    Nat → Point → Finset (Person p) → ℝ → List (Stop p) → ℝ
  | _, _, _, _, [] => 0
  | i, pos, board, elapsed, s::rest =>
    let dest := d.location h s.1 s.2
    let drive := d.travel h v issued i pos dest
    let delay := d.service h v issued i s
    let leave := elapsed + (drive + delay)
    (if missing then (board.card:ℝ)*delay else
      (board.card:ℝ)*drive + (if s.2 then leave else 0)) +
      account missing d h v issued (i+1) dest (afterStop board s) leave rest
theorem splitCost (d : Input p) (h : H p) (v : V p) (z : Anchor p)
    (i : Nat) (a : Point) (b : Finset (Person p)) (t : ℝ) (r : List (Stop p)) :
    charge d h v z i a b t r =
      account false d h v z i a b t r + account true d h v z i a b t r := by
  induction r generalizing i a b t with
  | nil => simp [account,charge]
  | cons s r ih =>
    simp only [account,charge,if_false,if_true, Bool.false_eq_true]
    rw [ih]
    ring

abbrev q : Parameter := ⟨0,1,1,0⟩
def empty : Anchor q := ⟨(0,0),∅,[]⟩
def drive (a b : Point) : ℝ := |a.1-b.1| + |a.2-b.2|
def datum : Input q where
  parent := fun _ => none
  depth := fun _ => 0
  issue := fun _ => 0
  probability := fun _ => 1
  request := fun _ => 0
  location := fun _ _ b => if b then (0,0) else (1,0)
  capacity := fun _ => 1
  initial := fun _ => empty
  oldStops := fun _ => []
  oldClock := fun _ _ => 0
  oldLoad := fun _ _ => 0
  travel := fun _ _ _ _ => drive
  service := fun _ _ _ _ s => if s.2 then 0 else 1
  motion := fun _ _ _ _ a b t =>
    (a.1+t/drive a b*(b.1-a.1),a.2+t/drive a b*(b.2-a.2))
def plan : Plan q := ⟨fun _ => 0,fun _ => 1,fun _ => 2⟩
def stops : List (Stop q) := [(0,true),(0,false)]
def rows : Nat → (Point × ℝ) × Finset (Person q) × ℝ
  | 0 => (((0,0),0),∅,0)
  | 1 => (((0,0),0),{0},0)
  | _ => (((1,0),2),∅,1)
def record : Option (H q) → List (Stop q) × (Nat → (Point × ℝ) × Finset (Person q) × ℝ)
  | none => ([], fun _ => (((0,0),0),∅,0))
  | some _ => (stops,rows)
def raw : (submitted q).Raw datum := ⟨plan,fun o _ => record o⟩
theorem good : (model q).accepts datum := by
  change domain datum
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [tree,datum,q,H,path,Fin.forall_fin_succ]
  · intro h v z i a b
    refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),?_,?_⟩
    · intro ne
      change 0 < |a.1-b.1| + |a.2-b.2|
      by_cases e : a.1=b.1
      · have e' : a.2≠b.2 := fun t => ne (Prod.ext e t)
        exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr e'))
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr e)) (abs_nonneg _)
    · simp [datum]
  · intro h v z i s
    cases e : s.2 <;> norm_num [datum,e]
  · simp [datum]
  · intro v
    exact ⟨rfl,fun _ => Nat.zero_le _,rfl,fun k => Fin.elim0 k,fun _ _ => Nat.zero_le _⟩
  · simp [datum,empty]
  · simp [datum,empty]
theorem candidate : (submitted q).feasible datum raw := by
  dsimp only [submitted,datum,raw,empty,plan,q,stops]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro _; exact ⟨rfl,rfl,rfl,rfl⟩
  · intro _ _; exact ⟨rfl,rfl⟩
  · intros; exact le_rfl
  · intros; exact ⟨rfl,rfl⟩
  · intro o _
    cases o <;> dsimp only [record,stops] <;> decide
  · intro o _
    cases o with
    | none => exact fun i => Fin.elim0 i
    | some h =>
      change ∀ i : Fin 2, _
      intro i
      fin_cases i
      · simp [show ((record (some h)).1.get (0 : Fin 2)) = (0,true) from rfl,record,rows,stops]
      · simp [show ((record (some h)).1.get (1 : Fin 2)) = (0,false) from rfl,record,rows,stops,Finset.ext_iff]
  · intro h _ b _
    cases b with
    | false => exact fun i => Fin.elim0 i
    | true =>
      intro i
      fin_cases i
      · change ((0,0) : Point) = (0,0) ∧ (0:ℝ) = 0 + drive (0,0) (0,0) + 0
        norm_num [drive]
      · change ((1,0) : Point) = (1,0) ∧ (2:ℝ) = 0 + drive (0,0) (1,0) + 1
        norm_num [drive]
  · intro h _ b _
    cases b with
    | false => exact fun i => Fin.elim0 i
    | true =>
      intro i
      fin_cases i
      · change (0:ℝ) = 0 + ((↑(∅ : Finset (Person q)).card:ℝ) * drive (0,0) (0,0) + (0-0))
        norm_num
      · change (1:ℝ) = 0 + ((↑({0} : Finset (Person q)).card:ℝ) * drive (0,0) (1,0) + 0)
        norm_num [drive]
  · intros
    exact (Fin.sum_univ_zero _).symm
  · intro h _
    refine ⟨0,le_rfl,fun k => ⟨fun _ => le_rfl,fun _ => Nat.le_of_lt_succ k.isLt⟩,rfl,?_⟩
    simp [record,rows]
  · intro _ _; exact Finset.not_mem_empty _
  · intro _ _ i; exact Fin.elim0 i
  · intro h v
    refine ⟨[],[],rfl,?_,?_⟩
    · intro i; exact ⟨fun _ => le_rfl,fun _ => Nat.le_of_lt_succ i.isLt⟩
    · have e : v = 0 := Subsingleton.elim _ _
      subst v
      simp only [ne_eq,not_true_eq_false,if_false]
      exact ⟨le_rfl,by decide,le_rfl,[],[],[],rfl,rfl,rfl,rfl⟩
theorem candCost : Reachable (submitted q) datum plan 1 := by
  refine ⟨raw,candidate,rfl,?_⟩
  dsimp only [submitted,datum,raw,stops,q]
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,record,stops,rows]
/-- Auxiliary route records cannot repair the missing delay or choose a
    different charge. The old prefix is empty and forces the only insertion. -/
theorem forcedCost (x : (submitted q).Raw datum) (hx : (submitted q).feasible datum x) :
    (submitted q).value datum x = 1 := by
  have old : (x.2 none 0).1 = [] := (hx.1 0).1
  have base := (hx.1 0).2
  have new : (x.2 (some 0) 0).1 = stops := by
    obtain ⟨a,b,e,_,r⟩ := hx.2.2.2.2.2.2.2.2.2.2.2.2 0 0
    change (x.2 none 0).1 = a ++ b at e
    rw [old] at e
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil.mp e.symm
    have he : (0 : V q) = x.1.vehicle 0 := Subsingleton.elim _ _
    rw [if_neg (not_not.mpr he)] at r
    obtain ⟨_,_,_,a,b,c,hh,_,_,z⟩ := r
    obtain ⟨rfl,u⟩ := List.append_eq_nil.mp hh.symm
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil.mp u
    exact z
  have start := hx.2.2.2.1 0 0
  obtain ⟨k,hk,_,onboard,loc⟩ := hx.2.2.2.2.2.2.2.2.2.1 0 0
  change k ≤ (x.2 none 0).1.length at hk
  rw [old] at hk
  have ke : k = 0 := Nat.eq_zero_of_le_zero hk
  subst k
  have home : ((x.2 (some 0) 0).2 0).1.1 = (0,0) := by
    simp only [datum,old,List.length_nil,if_pos rfl] at loc
    exact loc.trans base.1
  have nobody : ((x.2 (some 0) 0).2 0).2.1 = ∅ := onboard.trans base.2.1
  have enter := hx.2.2.2.2.2.1 (some 0) 0
  have travel := hx.2.2.2.2.2.2.1 0 0 true (Or.inl rfl)
  have bill := hx.2.2.2.2.2.2.2.1 0 0 true (Or.inl rfl)
  rw [if_pos (rfl : true = true)] at travel bill
  dsimp only at travel bill
  rw [new] at enter travel bill
  have z := enter (0 : Fin 2)
  have f := travel (0 : Fin 2)
  have g := travel (1 : Fin 2)
  have a := bill (0 : Fin 2)
  have b := bill (1 : Fin 2)
  norm_num [datum,stops,home,nobody,drive] at start z f g a b
  dsimp only [submitted,datum,q]
  have second : (stops.get (1 : Fin 2)).2 = false := rfl
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,new,old,stops,base.2.2,b,a,z,f.1,f.2,g.1,second,
    start.1,start.2,drive,nobody,home]
theorem exactCharge (v : ℝ) : Reachable (submitted q) datum plan v ↔ v=1 := by
  constructor
  · rintro ⟨x,h,_,e⟩
    exact e.symm.trans (forcedCost x h)
  · rintro rfl
    exact candCost
theorem baseZero : baseline datum = 0 := by
  unfold baseline
  apply Finset.sum_eq_zero
  intro v _
  exact Finset.sum_eq_zero (fun k _ => Fin.elim0 k)
theorem refCost (v : ℝ) : Reachable (model q) datum plan v ↔ v=2 := by
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    change x.toPlan = plan at hp
    have cs := hx.1 0 0
    have a : x.before 0 0 = empty := cs.1
    have b := cs.2.1
    simp only [hp,plan,if_pos rfl,a] at b
    have c : x.issued 0 0 = stops := b.2.2.2
    dsimp only [model,q] at hv
    simp only [datum,baseZero] at hv
    rw [← hv]
    norm_num [cost,baseline,datum,q,H,V,Fin.sum_univ_succ,Fin.sum_univ_zero,a,c,empty,initialCost,
      stops,charge,drive,afterStop]
  · rintro rfl
    refine ⟨⟨plan,fun _ _ => empty,fun _ _ => stops⟩,⟨?_,?_⟩,rfl,?_⟩
    · norm_num [states,datum,plan,empty,stops,inserted,legal,afterStop,H,V,q,Fin.forall_fin_succ]
    · simp [plan]
    · dsimp only [model,datum,q]
      norm_num [cost,baseline,datum,q,H,V,Fin.sum_univ_succ,Fin.sum_univ_zero,empty,initialCost,
        stops,charge,drive,afterStop]
/-- Even forgetting all visible decisions, the two sets of attainable
    costs are disjoint. Every valid pair of ranks is forced by the empty prefix. -/
theorem priceSets (v : ℝ) :
    ((∃ y, Reachable (model q) datum y v) ↔ v = 2) ∧
    ((∃ y, Reachable (submitted q) datum y v) ↔ v = 1) := by
  refine ⟨⟨?_,fun h => ⟨plan,(refCost v).mpr h⟩⟩,⟨?_,fun h => ⟨plan,(exactCharge v).mpr h⟩⟩⟩
  · rintro ⟨_,x,hx,_,hv⟩
    have a : x.before 0 0 = empty := (hx.1 0 0).1
    have b := (hx.1 0 0).2.1
    have he : (0 : V q) = x.vehicle 0 := Subsingleton.elim _ _
    rw [if_pos he] at b
    have hi := b.2.2.1
    rw [a] at hi
    change x.dropRank 0 ≤ 2 at hi
    have hp : x.toPlan = plan := by
      have p1 : x.vehicle = plan.vehicle := Subsingleton.elim _ _
      have p2 : x.pickRank = plan.pickRank := by
        funext t
        rw [show t = 0 from @Subsingleton.elim (Fin 1) _ t 0]
        change x.pickRank 0 = 1
        omega
      have p3 : x.dropRank = plan.dropRank := by
        funext t
        rw [show t = 0 from @Subsingleton.elim (Fin 1) _ t 0]
        change x.dropRank 0 = 2
        omega
      change Plan.mk x.vehicle x.pickRank x.dropRank = plan
      rw [p1,p2,p3]
    exact (refCost v).mp ⟨x,hx,hp,hv⟩
  · rintro ⟨_,x,hx,_,hv⟩
    exact hv.symm.trans (forcedCost x hx)
theorem manuscript :
    account false datum 0 0 {empty with pending := stops} 1 empty.position empty.aboard 0 stops = 1 ∧
    account true datum 0 0 {empty with pending := stops} 1 empty.position empty.aboard 0 stops = 1 := by
  norm_num [account,datum,empty,stops,drive,afterStop]
theorem separate : ¬ Equivalent (model q) (submitted q) := by
  intro e
  have h := (refCost 1).mp ((e.2 datum good plan 1).mpr candCost)
  norm_num at h
end
end R20Charge
#print axioms R20Charge.splitCost
#print axioms R20Charge.good
#print axioms R20Charge.candidate
#print axioms R20Charge.candCost
#print axioms R20Charge.forcedCost
#print axioms R20Charge.exactCharge
#print axioms R20Charge.baseZero
#print axioms R20Charge.refCost
#print axioms R20Charge.priceSets
#print axioms R20Charge.manuscript
#print axioms R20Charge.separate

theorem R20Charge.notEquivalent : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  fun h => R20Charge.separate (h _)
#print axioms R20Charge.notEquivalent
