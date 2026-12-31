import Base
open scoped BigOperators
open LearningQueues
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
namespace Exact468
lemma perturb {x : F} (h : vertex d d.epsilon x) (u v : ℝ)
    (ha : validFlow d d.epsilon (route (x 0 0+u) (x 1 0+v)))
    (hb : validFlow d d.epsilon (route (x 0 0-u) (x 1 0-v))) :
    u = 0 ∧ v = 0 := by
  have hv := shape h.1
  have he := h.2 _ _ ha hb (by
    intro i j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> norm_num [route,q468_route] <;> linarith)
  have h0 : x 0 0+u = x 0 0-u := congrFun (congrFun he (0:C)) (0:C)
  have h1 : x 1 0+v = x 1 0-v := congrFun (congrFun he (1:C)) (0:C)
  constructor <;> linarith

lemma firstBound {x : F} (h : vertex d d.epsilon x) :
    x 0 0 = 0 ∨ x 0 0 = 1 ∨ x 1 0 = 0 ∨ x 1 0 = 1 := by
  by_contra hh
  push_neg at hh
  have hv := shape h.1
  let t := min (min (x 0 0) (1-x 0 0)) (min (x 1 0) (1-x 1 0))
  have ht : 0 < t := by
    simp only [t,lt_min_iff]
    exact ⟨⟨lt_of_le_of_ne hv.1.1 hh.1.symm,by linarith [lt_of_le_of_ne (show x 0 0 ≤ 1 by linarith) hh.2.1]⟩,lt_of_le_of_ne hv.1.2.2.1 hh.2.2.1.symm,
       by linarith [lt_of_le_of_ne (show x 1 0 ≤ 1 by linarith) hh.2.2.2]⟩
  have hle : t ≤ x 0 0 ∧ t ≤ 1-x 0 0 ∧ t ≤ x 1 0 ∧ t ≤ 1-x 1 0 := by
    have hle := le_refl t
    dsimp only [t] at hle
    rw [le_min_iff,le_min_iff,le_min_iff] at hle
    exact ⟨hle.1.1,hle.1.2,hle.2⟩
  exact ht.ne' (perturb h t (-t) (by apply polygon <;> linarith)
    (by apply polygon <;> linarith)).1

lemma sumBound {x : F} (h : vertex d d.epsilon x)
    (hh : ¬(x 0 0 + x 1 0 = 1 / 2 ∨ x 0 0 + x 1 0 = 3 / 2)) :
    (x 0 0 = 0 ∨ x 0 0 = 1) ∧ (x 1 0 = 0 ∨ x 1 0 = 1) := by
  have hv := shape h.1
  push_neg at hh
  have hd : d.epsilon = 1/2 := rfl
  have h1 : 1/2 < x 0 0+x 1 0 := lt_of_le_of_ne (by linarith) hh.1.symm
  have h2 : x 0 0+x 1 0 < 3/2 := lt_of_le_of_ne (by linarith) hh.2
  have small (a : ℝ) (ha : 0 < a) (hb : a < 1) :
      ∃ t : ℝ, 0 < t ∧ t ≤ a ∧ t ≤ 1-a ∧ t ≤ x 0 0+x 1 0-1/2 ∧ t ≤ 3/2-(x 0 0+x 1 0) := by
    let t := min (min a (1-a)) (min (x 0 0+x 1 0-1/2) (3/2-(x 0 0+x 1 0)))
    have hle := le_refl t
    dsimp only [t] at hle
    rw [le_min_iff,le_min_iff,le_min_iff] at hle
    exact ⟨t,by simp only [t,lt_min_iff]; exact ⟨⟨ha,by linarith⟩,by linarith,by linarith⟩,
           hle.1.1,hle.1.2,hle.2⟩
  constructor
  · by_contra hz
    push_neg at hz
    obtain ⟨t,ht,hle⟩ := small _ (lt_of_le_of_ne hv.1.1 hz.1.symm)
      (lt_of_le_of_ne (by linarith) hz.2)
    exact ht.ne' (perturb h t 0 (by apply polygon <;> linarith)
      (by apply polygon <;> linarith)).1
  · by_contra hz
    push_neg at hz
    obtain ⟨t,ht,hle⟩ := small _ (lt_of_le_of_ne hv.1.2.2.1 hz.1.symm)
      (lt_of_le_of_ne (by linarith) hz.2)
    exact ht.ne' (perturb h 0 t (by apply polygon <;> linarith)
      (by apply polygon <;> linarith)).2

theorem listAll (x : F) : (∃ a : Fin 6, cat a = x) ↔ vertex d d.epsilon x := by
  constructor
  · rintro ⟨a,rfl⟩
    exact catalogueExtreme a
  intro h
  have hv := shape h.1
  have hd : d.epsilon = 1/2 := rfl
  by_cases hh : x 0 0 + x 1 0 = 1 / 2 ∨ x 0 0 + x 1 0 = 3 / 2
  · rcases hh with h1|h1 <;> rcases firstBound h with h2|h2|h2|h2
    · exact ⟨2,by apply fext <;> norm_num [cat,q468_catalogue,q468_route] <;> linarith⟩
    · exfalso; linarith
    · exact ⟨3,by apply fext <;> norm_num [cat,q468_catalogue,q468_route] <;> linarith⟩
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨4,by apply fext <;> norm_num [cat,q468_catalogue,q468_route] <;> linarith⟩
    · exfalso; linarith
    · exact ⟨5,by apply fext <;> norm_num [cat,q468_catalogue,q468_route] <;> linarith⟩
  · rcases sumBound h hh with ⟨h1|h1,h2|h2⟩
    · exfalso; linarith
    · exact ⟨1,by apply fext <;> norm_num [cat,q468_catalogue,q468_route] <;> linarith⟩
    · exact ⟨0,by apply fext <;> norm_num [cat,q468_catalogue,q468_route] <;> linarith⟩
    · exfalso; linarith
end Exact468
#print axioms Exact468.listAll
