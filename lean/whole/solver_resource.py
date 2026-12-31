"""Recover resource-specific order flags from a global precedence relation.

A flag holds when both assignments select the resource and the global
order holds. Conversely the lower bound on a shared pair forces one
of its flags. The linking row recovers the global direction. The second
resource argument is obtained from an assigned operation, so no extra
assumptions on nonempty index sets are needed.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Ring")


def applicable(reference, compiled):
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(t in reference for t in ("def bit ", "def feasible ", "x.precedes",
                    "x.assignedStaff", "x.assignedRoom", "p.extraSamples"))
            and all(t in compiled.get("feasible", "") for t in
                    ("Prod.snd", ".assignedRoom", ".assignedStaff", ".precedes", ".sequenceM")))


def source(reference, compiled):
    return _SOURCE


_SOURCE = """open WholeReference
namespace ResourceOrder
private theorem oneBit (a b : Bool) :
    bit a + bit b ≤ 1 ↔ (a = true → b = false) := by
  cases a <;> cases b <;> norm_num [bit]
private theorem twoBits (a b c : Bool) :
    bit a + bit b - 1 ≤ bit c ↔ (a = true → b = true → c = true) := by
  cases a <;> cases b <;> cases c <;> norm_num [bit]
private theorem available (a b : Bool) (P : Prop) [Decidable P] :
    (if P then (1:ℝ) else 0) ≤ bit a + bit b ↔ (P → a = true ∨ b = true) := by
  by_cases h : P <;> cases a <;> cases b <;> norm_num [h,bit]
private theorem negBit (P : Prop) [Decidable P] :
    1 - (if P then (1:ℝ) else 0) = if P then 0 else 1 := by
  by_cases h : P <;> simp [h]
private theorem single {n} (i : Fin n) :
    (∑ j : Fin n, if i = j then (1:ℝ) else 0) = 1 := by simp
private theorem shared (a b : Bool) (P Q : Prop) [Decidable P] [Decidable Q]
    (h : a = true → b = false) (g : P → Q → a = true ∨ b = true) :
    let x : ℝ := if P then 1 else 0
    let y : ℝ := if Q then 1 else 0
    let z := bit (decide (P ∧ Q ∧ a = true)) + bit (decide (Q ∧ P ∧ b = true))
    z ≥ x + y - 1 ∧ z ≤ x ∧ z ≤ y := by
  by_cases p : P <;> by_cases q : Q <;> simp [p,q,bit] at *
  cases a <;> cases b <;> norm_num at *
private theorem propagate (a : Bool) (P Q : Prop) [Decidable P] [Decidable Q] (b : Bool)
    (h : b = true → a = true) :
    bit (decide (P ∧ Q ∧ a = true)) ≥
      bit b + (if P then 1 else 0) + (if Q then 1 else 0) - 2 := by
  by_cases p : P <;> by_cases q : Q <;> cases a <;> cases b <;> norm_num [bit,p,q] at *
private theorem recover (a b : Bool) (h : bit a + bit b ≥ 1 + 1 - 1) :
    a = true ∨ b = true := by
  cases a <;> cases b <;> norm_num [bit] at *

private theorem rank {n : Nat} (f : Fin n → Fin n → Bool)
    (d : ∀ i, f i i = false)
    (r : ∀ i j, i < j → bit (f i j) + bit (f j i) ≤ 1) (i j : Fin n)
    (e : f i j = true) : f j i = false := by
  rcases lt_trichotomy i j with h|h|h
  · exact (oneBit _ _).mp (r i j h) e
  · subst i; exact d j
  · exact (oneBit _ _).mp (by rw [add_comm]; exact r j i h) e
end ResourceOrder
open ResourceOrder

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2200000 =>
    apply Pilot.Finding.equivalent
    intro p
    let flags {n : Nat} (a : Op p → Fin n) (f : Op p → Op p → Bool) (r : Fin n) (i j : Op p) :=
      decide (a i = r ∧ a j = r ∧ f i j = true)
    refine (fun (cost : ∀ d (x : GPlan p) u v, (submitted p).value d (x,u,v) = (gold p).value d x)
      => ?_) ?cost
    case cost =>
      intro d x u v
      simp only [gold,WholeReference.model,submitted,bit,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,one_mul]
      rw [mul_comm ((↑p.extraSamples + (1:ℝ))⁻¹)]
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d _ x h
      refine ⟨(x,flags x.assignedStaff x.precedes,flags x.assignedRoom x.precedes),?_,rfl,cost d x _ _⟩
      dsimp only [gold,WholeReference.model,submitted,feasible,flags] at h ⊢
      simp only [bit,negBit] at h ⊢
      obtain ⟨a,c,t,diag,anti,tr,co,seq,after,staff,room,ot,rt⟩ := h
      refine ⟨fun i => (a i).1,fun n i => le_trans (a i).1 (after n i),staff,room,?_,
        fun i => single _,fun i => single _,?_,?_,c,?_,?_,t,?_,?_,?_,?_,?_,?_,?_,
        fun i j n e => seq n i j e, fun i n => after n i,fun i s n => ot n i s,
        fun i r n => rt n i r⟩
      · intro i; simp [diag]
      · intro i r e; subst r; exact (a i).2.2.2.1
      · intro i s
        apply (available _ _ _).mpr
        intro e; subst s; exact (a i).2.2.2.2
      · intro i s e; subst s; exact (a i).2.1
      · intro i r e; subst r; exact (a i).2.2.1
      · intro i j _; exact (oneBit _ _).mpr (anti i j)
      · rintro i j k ⟨e,f,g⟩; exact (twoBits _ _ _).mpr (tr i j k e f g)
      · intro s i j h
        exact shared _ _ _ _ (anti i j) (fun e f => co i j h.ne (.inl (e.trans f.symm)))
      · intro r i j h
        exact shared _ _ _ _ (anti i j) (fun e f => co i j h.ne (.inr (e.trans f.symm)))
      · intro s r i j _
        exact ⟨fun e => (of_decide_eq_true e).2.2,fun e => (of_decide_eq_true e).2.2⟩
      · intro s r i j _
        exact propagate _ _ _ _ (fun e => (of_decide_eq_true e).2.2)
      · intro s r i j _
        exact propagate _ _ _ _ (fun e => (of_decide_eq_true e).2.2)
    · rintro d _ ⟨x,u,v⟩ h
      refine ⟨x,?_,rfl,(cost d x u v).symm⟩
      dsimp only [gold,WholeReference.model,submitted,feasible] at h ⊢
      simp only [bit,negBit] at h ⊢
      obtain ⟨s,_,a,b,diag,_,_,op,reg,call,st,ro,t,ranked,tr,us,vs,link,_,_,seq,after,ot,rt⟩ := h
      refine ⟨fun i => ⟨s i,st i _ rfl,ro i _ rfl,op i _ rfl,
         (available _ _ _).mp (reg i _ ) rfl⟩,call,t,fun i => (diag i).1,
         rank x.precedes (fun i => (diag i).1) ranked,?_,?_,
         fun n i j e => seq i j n e,fun n i => after i n,a,b,fun n i c => ot i c n,fun n i r => rt i r n⟩
      · intro i j k e f g
        exact (twoBits _ _ _).mp (tr i j k ⟨e,f,g⟩)
      · suffices go : ∀ i j, i < j →
            (x.assignedStaff i = x.assignedStaff j ∨ x.assignedRoom i = x.assignedRoom j) →
            x.precedes i j = true ∨ x.precedes j i = true by
          intro i j ne e
          rcases lt_or_gt_of_ne ne with h|h
          · exact go i j h e
          · exact (go j i h (e.imp Eq.symm Eq.symm)).symm
        intro i j h e
        rcases e with g|g
        · have m := (us (x.assignedStaff j) i j h).1
          rw [if_pos g,if_pos rfl] at m
          exact (recover _ _ m).imp (link _ (x.assignedRoom j) i j h.ne).1
            (link _ (x.assignedRoom j) j i h.ne.symm).1
        · have m := (vs (x.assignedRoom j) i j h).1
          rw [if_pos g,if_pos rfl] at m
          exact (recover _ _ m).imp (link (x.assignedStaff j) _ i j h.ne).2
            (link (x.assignedStaff j) _ j i h.ne.symm).2
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
