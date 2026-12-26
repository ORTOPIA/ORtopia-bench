import Base
namespace Road31
noncomputable section
open WholeReference Road Finset Classical
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 3600000
attribute [local instance] Classical.propDecidable
variable {p : Parameter} {d : Input p}

def active (r : Option (Route p)) := r.elim False (fun _ => True)
def packed (x : Plan p) := ∀ i j, active (x i) ∧ j < i → active (x j)
def every (x : Plan p) (P : Route p → Prop) := ∀ k, (x k).elim True P
def count (d : Input p) (x : Plan p) (j : Req p) :=
  ∑ k, (x k).elim (0:ℕ) (fun r => if Site.pickup j ∈ labels d r then 1 else 0)

theorem decoded (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔
    ((∑ i, if active (x i) then 1 else 0) ≤ p.vehicles ∧ packed x) ∧
    (∀ j, count d x j ≤ 1) ∧
    every x (shape d) ∧ every x (ordered d) ∧ every x (windows d) ∧
    every x (fun _ => -d.service .source + d.service .source = 0) ∧
    every x (consecutive d) ∧ every x (capacity d) := by
  simp only [submitted]
  repeat' first | rfl | apply and_congr
  unfold every
  apply forall_congr'
  intro i
  cases x i with
  | none => rfl
  | some r =>
    simp only [Option.elim,capacity,stops,load,delta,and_assoc]

def revenue (d : Input p) (r : Route p) :=
  (∑ j, if Site.pickup j ∈ labels d r then d.profit j else 0) -
    d.timeRate * r.returnTime - d.fixedCost
theorem invoice (d : Input p) (x : Plan p) :
    (submitted p).value d x = ∑ i, (x i).elim 0 (revenue d) := by rfl

theorem hit (d : Input p) (r : Route p) (j : Req p) :
    Site.pickup j ∈ labels d r ↔ served r j = true := by
  simp [labels,stops,served]

theorem number (d : Input p) (x : Plan p) (j : Req p) :
    count d x j = countAt x j := by
  unfold count countAt
  apply sum_congr rfl
  intro k _
  cases x k <;> simp [Option.elim,hit]

theorem applies (x : Plan p) (P : Route p → Prop) :
    every x P ↔ ∀ k r, x k = some r → P r := by
  constructor
  · intro h k r e
    have hk := h k
    rw [e] at hk
    exact hk
  · intro h k
    cases e : x k with
    | none => exact True.intro
    | some r => exact h k r e

theorem price (d : Input p) (x : Plan p) :
    (submitted p).value d x = (gold p).value d x := by
  rw [invoice]
  have step (k) : (x k).elim 0 (revenue d) =
      (∑ j, d.profit j * ((match x k with
        | none => 0 | some r => if served r j then 1 else 0 : ℕ) : ℝ)) -
      (match x k with | none => 0 | some r => d.timeRate*r.returnTime + d.fixedCost) := by
    cases x k <;> simp [Option.elim,revenue,hit,sub_add_eq_sub_sub]
  simp_rw [step]
  rw [sum_sub_distrib,sum_comm]
  simp only [gold,WholeReference.model,countAt,Nat.cast_sum,mul_sum]
  congr 1

def insertAt (x : Plan p) (i : Fin p.vehicles) :=
  if h : i.val < (Road.encode x).m then some (Road.vehicle (Road.encode x) ⟨i.val,h⟩) else none
def reorder (x : Plan p) : Plan p := insertAt x

theorem leftJustified (x : Plan p) : packed (reorder x) := by
  rintro i j ⟨hi,hj⟩
  have e : i.val < (Road.encode x).m := by
    by_contra a
    simp [reorder,insertAt,a,active,Option.elim] at hi
  simp [active,reorder,insertAt,lt_trans (show j.val < i.val from hj) e,Option.elim]

theorem total {α : Type} [AddCommMonoid α] (x : Plan p) (f : Route p → α) :
    (∑ i, (reorder x i).elim 0 f) = ∑ i, (x i).elim 0 f := by
  let a := Road.encode x
  let emb : Fin a.m → Fin p.vehicles := Fin.castLE (Road.bound a)
  have h : Function.Injective emb := fun _ _ e => Fin.ext (congrArg (@Fin.val p.vehicles) e)
  have e : (∑ i, (x i).elim 0 f) = ∑ i, f (Road.vehicle a i) := by
    rw [Road.overFleet]
    apply sum_congr rfl
    intro i _
    change (x i).elim 0 f = match x i with | none => 0 | some r => f r
    cases x i <;> rfl
  rw [e]
  symm
  apply Fintype.sum_of_injective emb h
  · intro k hk
    have bad : ¬k.val < a.m := fun q => hk ⟨⟨k.val,q⟩,Fin.ext rfl⟩
    simp [reorder,insertAt,show ¬ k.val < (Road.encode x).m from bad,Option.elim]
  · intro i
    have lt : (emb i).val < (Road.encode x).m := i.isLt
    simp [reorder,insertAt,lt,Option.elim]
    rfl

theorem restore (x : Plan p) (h : (gold p).feasible d x) :
    (gold p).feasible d (reorder x) := by
  constructor
  · intro i r e
    unfold reorder insertAt at e
    split at e
    · next hi =>
        cases e
        exact h.1 _ _ (Road.getRoute _ _)
    · contradiction
  · intro j
    rw [← number d _]
    unfold count
    rw [total]
    exact (number d x j).le.trans (h.2 j)


theorem reduced (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔ packed x ∧
    (∀ j, countAt x j ≤ 1) ∧
    (∀ k r, x k = some r → shape d r ∧ ordered d r ∧
      windows d r ∧ consecutive d r ∧ capacity d r) := by
  rw [decoded]
  simp only [applies, number]
  constructor
  · rintro ⟨⟨_,hp⟩,hc,hs,ho,hw,_,ha,hb⟩
    exact ⟨hp,hc,fun k r e => ⟨hs k r e,ho k r e,hw k r e,ha k r e,hb k r e⟩⟩
  · rintro ⟨hp,hc,h⟩
    refine ⟨⟨?_,hp⟩,hc, fun k r e => (h k r e).1, fun k r e => (h k r e).2.1,
      fun k r e => (h k r e).2.2.1, fun _ _ _ => by simp,
      fun k r e => (h k r e).2.2.2.1, fun k r e => (h k r e).2.2.2.2⟩
    calc
      _ ≤ ∑ _ : Fin p.vehicles, 1 := sum_le_sum fun i _ => by split <;> decide
      _ = _ := by simp
end
end Road31
