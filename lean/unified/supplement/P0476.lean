import Submission
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600

namespace Traffic
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4500000
variable {p : Parameter} (d : Input p) (u : Plan p)

def path (n : ℕ) : ℝ × ℝ :=
  Nat.rec (motive := fun _ => ℝ × ℝ) (d.speed,d.position)
    (fun j a => ((1-2/d.relaxation)*a.1 + (2/d.relaxation)*
      (∑ i : Period p, if i.val = j then u i else 0),2*a.1+a.2)) n

def lift : Decision p := ⟨u,fun t => (path d u t.val).1,fun t => (path d u t.val).2⟩

theorem evolve (t : Period p) :
    (lift d u).speed t.succ = (1-2/d.relaxation)*(lift d u).speed t.castSucc +
      (2/d.relaxation)*u t ∧
    (lift d u).position t.succ = (lift d u).position t.castSucc + 2*(lift d u).speed t.castSucc := by
  have s : (∑ i : Period p, if i.val = t.val then u i else 0) = u t := by
    simp [Fin.val_inj]
  change (1-2/d.relaxation)*(path d u t.val).1 +
    (2/d.relaxation)*(∑ i : Period p, if i.val = t.val then u i else 0) = _ ∧
    2*(path d u t.val).1+(path d u t.val).2 = _
  rw [s]
  exact ⟨rfl,add_comm _ _⟩

theorem zero_run (n : ℕ) :
    path d (fun _ => 0) n =
    (speedWithout d.speed d.relaxation n,posWithout d.speed d.position d.relaxation n) := by
  induction n with
  | zero => simp [path,speedWithout,posWithout]
  | succ n ih =>
    change ((1-2/d.relaxation)*(path d (fun _ => 0) n).1 +
      (2/d.relaxation)*(∑ i : Period p, if i.val = n then (0:ℝ) else 0),
      2*(path d (fun _ => 0) n).1+(path d (fun _ => 0) n).2) = _
    rw [ih]
    simp only [posWithout,Finset.sum_range_succ,speedWithout,ite_self,Finset.sum_const_zero,
      mul_zero,add_zero,pow_succ,mul_add,Prod.mk.injEq]
    constructor <;> ac_rfl

theorem uniqueness (x : Decision p) (hx : (model p).feasible d x) :
    x = lift d x.control := by
  have e (n : ℕ) (hn : n < p.extraSteps+6) :
      x.speed ⟨n,hn⟩ = (lift d x.control).speed ⟨n,hn⟩ ∧
      x.position ⟨n,hn⟩ = (lift d x.control).position ⟨n,hn⟩ := by
    induction n with
    | zero => exact ⟨hx.1,hx.2.1⟩
    | succ n ih =>
      let t : Period p := ⟨n, Nat.lt_of_succ_lt_succ hn⟩
      have h := hx.2.2.2.2.2.2 t
      have g := evolve d x.control t
      have prev : x.speed t.castSucc = (lift d x.control).speed t.castSucc ∧
          x.position t.castSucc = (lift d x.control).position t.castSucc :=
        ih (Nat.lt_of_succ_lt hn)
      exact ⟨h.1.trans (by rw [prev.1]; exact g.1.symm),
        h.2.1.trans (by rw [prev.1,prev.2]; exact g.2.symm)⟩
  have a : x.speed = (lift d x.control).speed := funext fun t => (e t.val t.isLt).1
  have b : x.position = (lift d x.control).position := funext fun t => (e t.val t.isLt).2
  exact congrArg₂ (Decision.mk x.control) a b

theorem piece (l : List (ℝ × ℝ)) (z v c : ℝ) :
    (inside z l → v = c) ↔ ∀ a ∈ l, z ≤ a.1 ∨ z ≥ a.2 ∨ v = c := by
  constructor
  · intro h a ha
    exact or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ =>
      h ⟨a,ha,lt_of_not_ge h₁,lt_of_not_ge h₂⟩
  · rintro h ⟨a,ha,h₁,h₂⟩
    exact ((h a ha).resolve_left (not_le.mpr h₁)).resolve_left (not_le.mpr h₂)

theorem admissible : (model p).feasible d (lift d u) ↔ (submitted p).feasible d u := by
  constructor
  · rintro ⟨_,_,ht,hv,h₁,h₂,hf⟩ t
    refine ⟨?_,?_,?_⟩
    · intro he
      have et : t = 0 := Fin.ext he
      subst t
      exact ⟨h₁,by rw [min_comm]; exact h₂⟩
    · intro he
      have et : t = Fin.last _ := Fin.ext (Nat.succ.inj he)
      subst t
      exact ⟨(abs_lt.mp ht).1,(abs_lt.mp ht).2,hv⟩
    · intro l b
      exact ⟨(piece _ _ _ _).mp ((hf t).2.2 l b).1,
        (piece _ _ _ _).mp ((hf t).2.2 l b).2⟩
  · intro h
    have init := (h 0).1 rfl
    have fin := (h (Fin.last _)).2.1 rfl
    refine ⟨rfl,rfl,abs_lt.mpr ⟨fin.1,fin.2.1⟩,fin.2.2,init.1,?_,?_⟩
    · rw [min_comm]
      exact init.2
    · intro t
      refine ⟨(evolve d u t).1,(evolve d u t).2,?_⟩
      intro l b
      exact ⟨(piece _ _ _ _).mpr ((h t).2.2 l b).1,
        (piece _ _ _ _).mpr ((h t).2.2 l b).2⟩

theorem value : (model p).value d (lift d u) = (submitted p).value d u := by
  apply congrArg (fun z : ℝ => z / 2)
  apply Finset.sum_congr rfl
  intro t _
  change d.inputWeight t * (u t)^2 + d.track t *
    ((d.reference t-(path d u t.val.succ).2)^2 -
     (d.reference t-posWithout d.speed d.position d.relaxation (t.val+1))^2) =
    d.track t * ((d.reference t-(path d u t.val.succ).2) *
      (d.reference t-(path d u t.val.succ).2) -
      (d.reference t-(path d (fun _ => 0) t.val.succ).2) *
      (d.reference t-(path d (fun _ => 0) t.val.succ).2)) +
    d.inputWeight t * (u t * u t)
  rw [zero_run,add_comm]
  simp only [sq]

end
end Traffic
open Traffic
theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d _ plan v
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    have eq := uniqueness d x hx
    refine ⟨x.control,(admissible d x.control).mp ?_,hp,(value d x.control).symm.trans ?_⟩
    · rw [← eq]
      exact hx
    · rw [← eq]
      exact hv
  · rintro ⟨u,hu,hp,hv⟩
    exact ⟨lift d u,(admissible d u).mpr hu,hp,(value d u).trans hv⟩
#print axioms verified
