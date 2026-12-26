import JointDef
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace H19
attribute [local instance] msT brT
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Slices
def steps : ∀ n : ℕ, (Fin (n+1) → ℝ) → (Fin n → ℕ) → List (ℝ × ℕ)
  | 0, _, _ => []
  | n+1, t, c => (t (Fin.succ 0) - t 0, c 0) ::
      steps n (fun i => t i.succ) (fun i => c i.succ)

def ev {n : ℕ} (t : Fin (n+1) → ℝ) (c : Fin n → ℕ) (v : T) : Prop :=
  ∀ k : Fin n, N v (t k.succ) = N v (t k.castSucc) + c k

lemma steps_nonneg {n : ℕ} (t : Fin (n+1) → ℝ) (c : Fin n → ℕ) (mt : Monotone t) :
    ∀ z ∈ steps n t c, (0:ℝ) ≤ z.1 := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    intro z hz
    rw [steps,List.mem_cons] at hz
    rcases hz with rfl | h
    · exact sub_nonneg.mpr (mt (Fin.zero_le _))
    · exact ih (fun i => t i.succ) (fun i => c i.succ)
        (fun _ _ h' => mt (Fin.succ_le_succ_iff.mpr h')) z h

lemma mass_cons (d : ℝ) (m : ℕ) (L : List (ℝ × ℕ)) :
    mass ((d,m)::L) = Real.exp (-d) * d^m / (Nat.factorial m : ℝ) * mass L := by
  simp only [mass,List.map_cons,List.prod_cons]

lemma steps_mass {n : ℕ} (t : Fin (n+1) → ℝ) (c : Fin n → ℕ) :
    mass (steps n t c) =
      ∏ k : Fin n, (Real.exp (-(t k.succ-t k.castSucc))*(t k.succ-t k.castSucc)^(c k)/(Nat.factorial (c k) : ℝ)) := by
  induction n with
  | zero => simp [steps,mass]
  | succ n ih =>
    rw [steps,mass_cons,Fin.prod_univ_succ,ih (fun i => t i.succ) (fun i => c i.succ)]
    rfl

lemma tracks_next {v : T} (hv : good v) (k : ℕ) :
    epoch v (k+1) = epoch v k + delay v k := by
  simp only [epoch,if_pos hv,Finset.sum_range_succ]
lemma tracks_block {v : T} (hv : good v) (k m : ℕ) :
    epoch v (k+m) = epoch v k + block v k m := by
  simp only [epoch,if_pos hv,block,Finset.sum_range_add]
lemma active {k : ℕ} {b : ℝ} {L : List (ℝ × ℕ)} {v : T}
    (h : joint k b L v) : b < delay v k := by
  cases L with
  | nil => exact h
  | cons x L => cases x; exact h.1

lemma joint_step {v : T} (hv : good v) {a u : ℝ} (hu : 0 ≤ u) (m : ℕ)
    (L : List (ℝ × ℕ)) :
    joint (N v a) (a - epoch v (N v a)) ((u - a,m)::L) v ↔
    N v u = N v a + m ∧ joint (N v u) (u - epoch v (N v u)) L v := by
  let k := N v a
  have k0 : a - epoch v k < delay v k := by
    have pr : a < epoch v (k+1) := lt_next v a
    rw [tracks_next hv] at pr; linarith
  have bk := tracks_block hv k m
  have off : a - epoch v k + (u - a) - block v k m = u - epoch v (k+m) := by linarith
  change joint k (a - epoch v k) ((u-a,m)::L) v ↔ N v u = k+m ∧ _
  rw [joint,off]
  constructor
  · rintro ⟨_,lo,rest⟩
    have hi := active rest
    have q : N v u = k+m := (iff_q v hu _).mpr
      ⟨by linarith,by rw [tracks_next hv]; linarith⟩
    exact ⟨q,by rwa [q]⟩
  · rintro ⟨q,rest⟩
    have lo := ((iff_q v hu _).mp q).1
    exact ⟨k0,by linarith,by rwa [q] at rest⟩

lemma tracks {v : T} (hv : good v) {n : ℕ} (t : Fin (n+1) → ℝ) (c : Fin n → ℕ)
    (ht : 0 ≤ t 0) (mt : Monotone t) :
    joint (N v (t 0)) (t 0 - epoch v (N v (t 0))) (steps n t c) v ↔ ev t c v := by
  induction n with
  | zero =>
    have g := lt_next v (t 0)
    rw [tracks_next hv] at g
    simp [steps,joint,ev]
    linarith
  | succ n ih =>
    have hs : 0 ≤ t (Fin.succ 0) := ht.trans (mt (Fin.zero_le _))
    rw [steps,joint_step hv hs,ih (fun i => t i.succ) (fun i => c i.succ) hs
      (fun _ _ h => mt (Fin.succ_le_succ_iff.mpr h))]
    unfold ev
    rw [Fin.forall_fin_succ]
    rfl

lemma prepend {v : T} (hv : good v) {n : ℕ} (t : Fin (n+1) → ℝ) (c : Fin n → ℕ)
    (ht : 0 ≤ t 0) (mt : Monotone t) (m : ℕ) :
    joint 0 0 ((t 0,m)::steps n t c) v ↔ N v (t 0) = m ∧ ev t c v := by
  have h := joint_step hv (a:=0) ht m (steps n t c)
  rw [tracks hv t c ht mt] at h
  simpa [(path_ok v).1] using h

lemma mTime (a : ℝ) : Measurable (fun v => N v a) :=
  (measurable_pi_apply a).comp mN
lemma mEv {n : ℕ} (t : Fin (n+1) → ℝ) (c : Fin n → ℕ) : MeasurableSet {v | ev t c v} := by
  simp only [ev,setOf_forall]
  apply MeasurableSet.iInter
  intro k
  exact measurableSet_eq_fun_of_countable (mTime _) ((mTime _).add measurable_const)

lemma split_count (a : ℝ) (E : Set T) (mE : MeasurableSet E) :
    (base E).toReal = ∑' m : ℕ, (base {v | N v a = m ∧ v ∈ E}).toReal := by
  let F : ℕ → Set T := fun m => {v | N v a = m ∧ v ∈ E}
  have he : (⋃ m, F m) = E := by ext v; simp [F]
  have hm (m) : MeasurableSet (F m) :=
    (measurableSet_eq_fun_of_countable (mTime a) measurable_const).inter mE
  have hd : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (hi.1.symm.trans hj.1))
  have h := measure_iUnion (μ:=base) hd hm
  rw [he] at h
  rw [h,ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
lemma piece (h : JointLaw) {n : ℕ} (t : Fin (n+1) → ℝ) (c : Fin n → ℕ)
    (ht : 0 ≤ t 0) (mt : Monotone t) (m : ℕ) :
    (base {v | N v (t 0) = m ∧ ev t c v}).toReal =
    (Real.exp (-(t 0)) * (t 0)^m / (Nat.factorial m : ℝ)) * mass (steps n t c) := by
  have law' := h ((t 0,m)::steps n t c)
    (by intro z hz; rcases List.mem_cons.mp hz with rfl|hz; exact ht; exact steps_nonneg t c mt z hz)
    0 0 le_rfl
  have e : {v | joint 0 0 ((t 0,m)::steps n t c) v} =ᵐ[base] {v | N v (t 0) = m ∧ ev t c v} := by
    filter_upwards [ag] with v hv
    exact propext (prepend hv t c ht mt m)
  rw [measure_congr e,neg_zero,Real.exp_zero,one_mul,mass_cons] at law'
  exact law'

end Slices
open Slices
theorem fromJoint (h : JointLaw) : PPS.increments base N := by
  intro n t c ht mt
  have pm (m : ℕ) : (base {v | N v (t 0) = m}).toReal =
      Real.exp (-(t 0)) * (t 0)^m / (Nat.factorial m : ℝ) := by
    simpa [ev,mass,steps] using piece h (n:=0) (fun _ => t 0) (fun _ => 0) ht monotone_const m
  have norm : (∑' m : ℕ, (base {v | N v (t 0) = m}).toReal) = 1 := by
    simpa using (split_count (t 0) univ MeasurableSet.univ).symm
  change (base {v | ev t c v}).toReal = _
  rw [split_count (t 0) _ (mEv t c),← steps_mass]
  calc
    _ = ∑' m : ℕ, (base {v | N v (t 0) = m}).toReal * mass (steps n t c) := by
      apply tsum_congr
      intro m
      rw [pm m]
      exact piece h t c ht mt m
    _ = _ := by rw [tsum_mul_right,norm,one_mul]
end H19
#check H19.fromJoint
#print axioms H19.fromJoint
end
