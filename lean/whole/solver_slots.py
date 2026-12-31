"""Recover the padded start table and transfer two-stage room schedules.

The positive duration rule fixes the extra terminal start at zero.
A full window of occupied slots is equivalent to the per-slot lower
bounds because the room constraint already excludes competing starts.
Use the unique start to subtract duration from the completion time.
"""
from whole.solver_ramp import MASK_LEMMAS


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Algebra.Order.BigOperators.Group.Finset",
           "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Linarith")


def applicable(reference, compiled):
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(t in reference for t in ("private def bit ", "def rooms ", "0 < d.duration",
                                              "x.stageLoad", "x.occupied", "x.roomEnd"))
            and all(t in compiled.get("feasible", "") for t in (".duration", ".occupied", ".closed",
                    ".stageLoad", ".roomEnd", ".complete", ".overtime", ".start", "Prod.snd", "Fin.castSucc")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
open private bit from WholeReference
namespace SlotLift

""" + MASK_LEMMAS + """private def natBit (b : Bool) : Nat := if b then 1 else 0
private theorem nb (b : Bool) : (natBit b:ℝ) = bit b := by cases b <;> simp [bit,natBit]
private theorem bd (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> norm_num [bit]
private theorem ob (b : Bool) : bit b = 1 ↔ b = true := by cases b <;> norm_num [bit]

private theorem cover {n : Nat} (d : Nat) (start occ : Fin n → Bool)
    (cut : ∀ t : Fin n, n < t.val + d → start t = false)
    (lim : ∀ t : Fin n, (∑ a : Fin n, if a.val ≤ t.val ∧ t.val < a.val+d then bit (start a) else 0) ≤ 1) :
    (∀ t : Fin n, t.val+d ≤ n → (d:ℝ)*bit (start t) ≤
      ∑ a : Fin n, if t.val ≤ a.val ∧ a.val < t.val+d then bit (occ a) else 0) ↔
    (∀ t : Fin n, (∑ a : Fin n, if a.val ≤ t.val ∧ t.val < a.val+d then bit (start a) else 0) ≤ bit (occ t)) := by
  constructor
  · intro h t
    by_cases e : occ t = true
    · rw [(ob _).mpr e]
      exact lim t
    · have zero : ∀ a : Fin n, a.val ≤ t.val ∧ t.val < a.val+d → start a = false := by
        intro a ha
        by_cases q : a.val+d ≤ n
        · have z := (full _ (fun i => bit (occ i)) d (start a)
            (fun i => bd _) (card a d q)).mp (h a q) t ha
          cases s : start a
          · rfl
          · exact (e ((ob _).mp (z s))).elim
        · exact cut a (by omega)
      rw [Finset.sum_eq_zero]
      · exact (bd _).1
      · intro a _
        split
        · next h => simp [zero a h,bit]
        · rfl
  · intro h a ha
    apply (full _ (fun i => bit (occ i)) d (start a) (fun i => bd _) (card a d ha)).mpr
    intro t ht hs
    have l := Finset.single_le_sum (f:=fun i : Fin n =>
        if i.val ≤ t.val ∧ t.val < i.val+d then bit (start i) else 0)
      (by
        intro i _
        dsimp only
        split
        · exact (bd _).1
        · exact le_rfl) (Finset.mem_univ a)
    dsimp only at l
    rw [if_pos ht,(ob _).mpr hs] at l
    exact le_antisymm (bd _).2 (l.trans (h t))

private def pad {n : Nat} (b : Fin n → Bool) (t : Fin (n+1)) : Nat :=
  if h : t.val < n then natBit (b ⟨t.val,h⟩) else 0
private theorem ext0 {n : Nat} (b : Fin n → Bool) (t : Fin n) :
    pad b t.castSucc = natBit (b t) := by simp [pad]
private theorem end0 {n : Nat} (b : Fin n → Bool) : pad b (Fin.last n) = 0 := by simp [pad]
private theorem bound0 {n : Nat} (b : Fin n → Bool) (t : Fin (n+1)) :
    pad b t ≥ 0 ∧ pad b t ≤ 1 := by
  simp only [pad,natBit]
  split_ifs <;> simp
private theorem drop {n d : Nat} (b : Fin n → Bool)
    (cut : ∀ t : Fin n, n < t.val + d → b t = false)
    (t : Fin (n+1)) (h : (t.val:Int) > (n:Int) - d) :
    pad b t = 0 := by
  unfold pad
  split
  · next he => simp [cut ⟨t.val,he⟩ (by simp; omega),natBit]
  · rfl

private theorem win {n d : Nat} (b : Fin n → Bool) (t : Fin n) :
    ((∑ i : Fin (n+1), if i.val ≥ t.val.succ - d ∧ i.val ≤ t.val.succ - 1 then pad b i else 0 : Nat):ℝ) =
      ∑ i : Fin n, if i.val ≤ t.val ∧ t.val < i.val+d then bit (b i) else 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [end0,ite_self,add_zero,Nat.cast_sum,Nat.cast_ite,ext0,nb,Nat.cast_zero,Fin.coe_castSucc]
  exact Finset.sum_congr rfl fun i _ => if_congr (by omega) rfl rfl

private theorem weight {n : Nat} (d : Nat) (b : Fin n → Bool) :
    (∑ i : Fin (n+1), ((i.val+d:Nat):ℝ) * pad b i) =
      ∑ i : Fin n, ((i.val:ℝ)+d) * bit (b i) := by
  rw [Fin.sum_univ_castSucc]
  simp only [end0,Nat.cast_zero,mul_zero,add_zero,Nat.cast_add,ext0,nb,Fin.coe_castSucc]

private theorem total {n d : Nat} (b : Fin n → Bool)
    (cut : ∀ t : Fin n, n < t.val + d → b t = false) :
    ((∑ i : Fin (n+1), if (i.val:Int) ≤ (n:Int)-d then pad b i else 0 : Nat):ℝ) =
      ∑ i, bit (b i) := by
  rw [Fin.sum_univ_castSucc]
  simp only [end0,ite_self,add_zero,Nat.cast_sum,Nat.cast_ite,ext0,nb,Nat.cast_zero,Fin.coe_castSucc]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rfl
  · simp [cut i (by omega),bit]
variable {p : GParam} (d : GInput p) (x : GPlan p)
private abbrev Aux (p : GParam) := I p → (s : S) → R p s → Fin (p.slots+1) → Nat
private def lift : Aux p := fun i s r => pad (x.start i s r)
private def Cut : Prop := ∀ i s r t, p.slots < t.val+d.duration i s → x.start i s r t = false
private def Used (i : I p) (s : S) (r : R p s) (t : T p) : ℝ :=
  ∑ a : T p, if a.val ≤ t.val ∧ t.val < a.val + d.duration i s then bit (x.start i s r a) else 0
private def Limit : Prop := ∀ s r t, (∑ i, Used d x i s r t) ≤ 1
private def Busy : Prop := ∀ i s r t, Used d x i s r t ≤ bit (x.occupied i s r t)
private def Finish : Prop := ∀ i s, x.complete i s =
  ∑ r, ∑ t : T p, ((t.val:ℝ) + d.duration i s) * bit (x.start i s r t)
private def Once : Prop := ∀ i s, (∑ r, ∑ t, bit (x.start i s r t)) = 1
private def Stage : Prop := ∀ s t, x.stageLoad s t = ∑ i, ∑ r, bit (x.occupied i s r t)
private def Tail : Prop := ∀ s r t, (∑ i, bit (x.occupied i s r t)) ≤
  (p.slots : ℝ) * (1 - bit (x.closed s r t))

private theorem perPatient (cut : Cut d x) (lim : Limit d x) :
    (∀ i s r t, t.val + d.duration i s ≤ p.slots →
      (d.duration i s : ℝ) * bit (x.start i s r t) ≤
      ∑ a : T p, if t.val ≤ a.val ∧ a.val < t.val + d.duration i s then bit (x.occupied i s r a) else 0) ↔
      Busy d x := by
  have aux (i : I p) (s : S) (r : R p s) := cover (d.duration i s) (x.start i s r) (x.occupied i s r)
    (cut i s r) (fun t => le_trans (Finset.single_le_sum (f:=fun j => Used d x j s r t)
      (by intro j _; apply Finset.sum_nonneg; intro a _; split; exact (bd _).1; exact le_rfl)
      (Finset.mem_univ i)) (lim s r t))
  exact ⟨fun h i s r => (aux i s r).mp (h i s r),fun h i s r => (aux i s r).mpr (h i s r)⟩

private theorem startTime (once : Once x) (done : Finish d x) (i : I p) :
    x.complete i 1 - d.duration i 1 = ∑ r, ∑ t, (t.val:ℝ) * bit (x.start i 1 r t) := by
  rw [done]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, once i 1,mul_one,add_sub_cancel_right]

private theorem adjacent (s a : S) (h : a.val.succ = s.val.succ+1) : s = 0 ∧ a = 1 := by
  constructor <;> apply Fin.ext <;> simp <;> omega

private theorem castLe (a b : Nat) : a ≤ b ↔ (a:ℝ) ≤ (b:ℝ) := Nat.cast_le.symm
private theorem castEq (a b : Nat) : a = b ↔ (a:ℝ) = (b:ℝ) := Nat.cast_inj.symm
private theorem disabled (b : Bool) : ((1 - natBit b : Nat):ℝ) = 1 - bit b := by
  cases b <;> norm_num [bit,natBit]
private theorem roomCount (s : S) :
    (if s.val = 0 then p.operatingRooms else p.recoveryRooms) = rooms p s := by
  have h : s.val = 0 ↔ s = 0 := ⟨fun x => Fin.ext x,fun e => e ▸ rfl⟩
  simp only [h,rooms]

private theorem padded (hd : (gold p).accepts d) (z : Aux p)
    (link : ∀ i s r (t : T p), z i s r t.castSucc = natBit (x.start i s r t))
    (late : ∀ i s r (t : Fin (p.slots+1)), (t.val:Int) > (p.slots:Int) - d.duration i s → z i s r t = 0) :
    Cut d x ∧ z = lift x := by
  refine ⟨?_,?_⟩
  · intro i s r t h
    have e := late i s r t.castSucc (by simp; omega)
    rw [link] at e
    cases e' : x.start i s r t <;> simp [e',natBit] at e ⊢
  · funext i s r t
    refine Fin.lastCases ?_ (fun u => ?_) t
    · rw [late i s r _ (by have := hd i s; simp; omega)]
      exact (end0 _).symm
    · exact (link i s r u).trans (ext0 _ _).symm

private theorem counter (cut : Cut d x) (i : I p) (s : S) :
    (∑ r, ∑ t : Fin (p.slots+1), if (t.val:Int) ≤ (p.slots:Int)-d.duration i s
      then lift x i s r t else 0) = 1 ↔ (∑ r, ∑ t, bit (x.start i s r t)) = 1 := by
  rw [castEq,Nat.cast_sum,Nat.cast_one]
  apply iff_of_eq
  congr 1
  exact Finset.sum_congr rfl fun r _ => total _ (cut i s r)
private def recent (i : I p) (s : S) (r : R p s) (t : T p) : Nat :=
  ∑ a : Fin (p.slots+1), if a.val ≥ t.val.succ - d.duration i s ∧ a.val ≤ t.val.succ - 1
    then lift x i s r a else 0
private theorem oneRoom (s : S) (r : R p s) (t : T p) :
    (∑ i, recent d x i s r t) ≤ 1 ↔ (∑ i, Used d x i s r t) ≤ 1 := by
  rw [castLe,Nat.cast_sum,Nat.cast_one]
  apply iff_of_eq
  congr 1
  exact Finset.sum_congr rfl fun i _ => win (d:=d.duration i s) (x.start i s r) t
private theorem roomOccupancy (i : I p) (s : S) (r : R p s) (t : T p) :
    recent d x i s r t ≤ natBit (x.occupied i s r t) ↔ Used d x i s r t ≤ bit (x.occupied i s r t) := by
  rw [castLe,nb,recent,lift,win]
  rfl
private theorem lastRoom (s : S) (r : R p s) (t : T p) :
    (∑ i, natBit (x.occupied i s r t)) ≤ p.slots * (1 - natBit (x.closed s r t)) ↔
    (∑ i, bit (x.occupied i s r t)) ≤ (p.slots:ℝ) * (1 - bit (x.closed s r t)) := by
  rw [castLe,Nat.cast_sum,Nat.cast_mul,disabled]
  simp only [nb]
private theorem finished (i : I p) (s : S) :
    x.complete i s = (∑ r, ∑ t : Fin (p.slots+1), ((t.val+d.duration i s:Nat):ℝ) * lift x i s r t) ↔
    x.complete i s = (∑ r, ∑ t : T p, ((t.val:ℝ)+d.duration i s) * bit (x.start i s r t)) := by
  simp only [lift,weight]
private theorem integerStage (h : Stage x) (s : S) (t : T p) :
    ∃ n : Nat, x.stageLoad s t = (n:ℝ) := by
  refine ⟨∑ i, ∑ r, natBit (x.occupied i s r t),?_⟩
  simp only [h s t,Nat.cast_sum,nb]
private theorem natBound (b : Bool) : natBit b ≥ 0 ∧ natBit b ≤ 1 := by cases b <;> simp [natBit]
private theorem tick (t : T p) : ((Nat.succ t.val:Nat):ℝ) = (t.val:ℝ) + 1 := Nat.cast_succ _
end SlotLift
open SlotLift

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 3000000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (cost : ∀ d (x : GPlan p) (z : Aux p), (gold p).value d x = (submitted p).value d (x,z))
        (rows : ∀ d (x : GPlan p), Cut d x → ((gold p).feasible d x ↔ (submitted p).feasible d (x,lift x))) =>
        ?_) ?cost ?rows
    case cost =>
      intro d x z
      dsimp only [gold,WholeReference.model,submitted]
      simp only [roomCount,mul_comm]
    case rows =>
      intro d x cut
      dsimp only [gold,WholeReference.model,submitted]
      simp only [roomCount,Nat.cast_succ]
      constructor
      · rintro ⟨_,once,limit,oc,stage,total,fin,order,close,hrs,bounds,cpos⟩
        have finish : Finish d x := fun i s => (fin i s).symm
        have busy := (perPatient d x cut limit).mp oc
        refine ⟨fun i s r => bound0 _,fun i s r t => ext0 (x.start i s r) t,?_,?_,?_,cpos,
          fun s r => (hrs s r).2.2,fun s r => (hrs s r).2.1,?_,?_,?_,?_,fun s t => (stage s t).symm,
          fun s t => (bounds s t).2,total,?_,?_,?_,fun s r t => (close s r t).1,?_,
          fun s r => (hrs s r).1⟩
        · exact fun i s r t => natBound _
        · exact fun s r t => natBound _
        · exact fun s t => ⟨(bounds s t).1,integerStage x (fun u v => (stage u v).symm) s t⟩
        · exact fun i s r => drop _ (cut i s r)
        · exact fun i s => (counter d x cut i s).mpr (once i s)
        · exact fun s r t => (oneRoom d x s r t).mpr (limit s r t)
        · exact fun i s r t => (roomOccupancy d x i s r t).mpr (busy i s r t)
        · exact fun i s => (finished d x i s).mpr (finish i s)
        · intro i s a h
          obtain ⟨rfl,rfl⟩ := adjacent s a h
          exact (order i).1.trans_eq (startTime d x once finish i).symm
        · intro i s a h
          obtain ⟨rfl,rfl⟩ := adjacent s a h
          exact sub_nonpos.mp (order i).2
        · exact fun s r t => (lastRoom x s r t).mpr (close s r t).2
      · rintro ⟨_,_,_,_,st,cpos,rpos,opos,_,cnt,lim,oc,stage,bounds,total,fin,lo,hi,ct,co,hrs⟩
        have once : Once x := fun i s => (counter d x cut i s).mp (cnt i s)
        have limit : Limit d x := fun s r t => (oneRoom d x s r t).mp (lim s r t)
        have busy : Busy d x := fun i s r t => (roomOccupancy d x i s r t).mp (oc i s r t)
        have finish : Finish d x := fun i s => (finished d x i s).mp (fin i s)
        refine ⟨cut,once,limit,(perPatient d x cut limit).mpr busy,fun s t => (stage s t).symm,
          total,fun i s => (finish i s).symm,?_,fun s r t => ⟨ct s r t,(lastRoom x s r t).mp (co s r t)⟩,
          fun s r => ⟨hrs s r,opos s r,rpos s r⟩,fun s t => ⟨(st s t).1,bounds s t⟩,cpos⟩
        exact fun i => ⟨(lo i 0 1 rfl).trans_eq (startTime d x once finish i), sub_nonpos.mpr (hi i 0 1 rfl)⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x h
      exact ⟨(x,lift x),(rows d x h.1).mp h,rfl,(cost d x _).symm⟩
    · rintro d hd ⟨x,z⟩ h
      obtain ⟨cut,hz⟩ := padded d x hd z h.2.1 h.2.2.2.2.2.2.2.2.1
      subst z
      exact ⟨x,(rows d x cut).mpr h,rfl,cost d x _⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
end
"""
