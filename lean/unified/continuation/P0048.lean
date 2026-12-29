import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference P0048
open scoped BigOperators
noncomputable section

def P : Parameter := ⟨1,1⟩
def z : Fin P.clients := (0:Fin 1)
def D : Input P := ⟨fun _ => (0:Fin 1),fun _ => 1,1,1,fun i j => if i = j then 0 else 1,
    fun _ _ => 0⟩
def X : Plan P := fun _ => 2
def ce (q : ℝ) : ℝ := by
  classical
  exact if h : ∃ k : Int, (k : ℝ) - 1 < q ∧ q ≤ (k : ℝ) then ((Classical.choose h : Int) : ℝ) else 0

theorem valid : (WholeReference.model P).accepts D := by
  refine ⟨by norm_num [D],by norm_num [D],?_,?_,?_⟩
  · intro c
    have hc : c = (0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst c
    exact ⟨⟨z,rfl⟩,by change (1:ℝ) + 0 ≤ 1; simp⟩
  · intro i j h
    simp [D,h,h.symm]
  · intro i j h
    exact (h (Subsingleton.elim (α:=Fin 1) i j)).elim

theorem usable : (WholeReference.model P).feasible D X := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e he
    change e ∈ [(none,some z)] at he
    simp at he
    subst e
    change (2:ℝ) = 0 ∨ (2:ℝ) = 1 ∨ (2:ℝ) = 2
    exact Or.inr (Or.inr rfl)
  · intro i h he hn
    cases i with
    | none => exact (show False from Option.noConfusion he).elim
    | some i =>
      change some 0 = some h at he
      have hh := Option.some.inj he
      subst h
      exact (show False from Bool.noConfusion hn).elim
  · intro h he
    change h ∈ [0] at he
    simp at he
    subst h
    change (2:ℝ) + 0 = 2
    simp
  · change (2:ℝ) + 0 = 2 * (↑(1:Nat):ℝ)
    simp
  · rintro s ⟨h,hh,hs⟩
    change h ∈ [0] at hh
    simp at hh
    subst h
    have he : ce 1 ≤ 1 := by
      have hn : ∃ k : Int, (k:ℝ) - 1 < 1 ∧ (1:ℝ) ≤ k := ⟨1,by norm_num⟩
      unfold ce
      rw [dif_pos hn]
      have hb := (Classical.choose_spec hn).1
      have ha : ((Classical.choose hn : Int):ℝ) < 2 := by linarith
      have hi : Classical.choose hn < 2 := by exact_mod_cast ha
      have hh : Classical.choose hn ≤ 1 := by omega
      exact_mod_cast hh
    change (2:ℝ) * ce (total (fun c : Nat => total D.demand ([z].filter (fun i => (D.cluster i).val == c))) ([0].filter s) / 1) ≤
      total X ([(none,some z)].filter (fun e : Edge P =>
        inSet s (e.1.map (fun i => (D.cluster i).val)) != inSet s (e.2.map (fun i => (D.cluster i).val))))
    simp [List.filter,hs,total,X,inSet,D]
    linarith
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.refOnly (a := WholeReference.model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  have h1 := congrFun hx (none,some z)
  have h2 := congrFun hx (some z,none)
  change (↑(y.1 none (some z)) : ℝ) + y.2 none (some z) = 2 at h1
  change (↑(y.1 (some z) none) : ℝ) + y.2 (some z) none = 0 at h2
  rw [hy.1,hy.2.1] at h1
  exact (by norm_num : (2:ℝ) ≠ 0) (h1.symm.trans h2)

#print axioms verified
