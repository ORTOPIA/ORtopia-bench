import Bound
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
noncomputable section
namespace Full452
open CompleteCareAction Care Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {p : GParam} {d : Input p} {x : Data p}

-- The manuscript defines beta on G only. Coordinates off G are not decisions.
def decode (x : Data p) : Data p :=
  ({x.1 with weights := fun z => if dom x z then x.1.weights z else 0},x.2)
theorem decodeWeight (x : Data p) (z : Pair p) (h : dom x z) :
    (decode x).1.weights z = x.1.weights z := if_pos h
theorem noChange (x : Data p) (f : Pair p → ℝ) :
    (∑' z, if dom x z then (decode x).1.weights z * f z else 0) =
    ∑' z, if dom x z then x.1.weights z * f z else 0 := by
  apply tsum_congr
  intro z
  by_cases h : dom x z
  · rw [decodeWeight x z h]
  · rw [if_neg h,if_neg h]

theorem sameCost (d : Input p) (x : Data p) :
    (submitted p).value d (decode x) = (submitted p).value d x := by
  rw [(verbatim d _).2.1,(verbatim d _).2.1]
  exact Prod.ext (noChange x (imm x)) rfl

theorem totalAndSupport (hx : rows True d x) :
    Summable (decode x).1.weights ∧
    (∀ z, 0 ≤ (decode x).1.weights z ∧ ((decode x).1.weights z ≠ 0 → member d z)) := by
  obtain ⟨_,he,_,_,_,_,⟨_,hp,hm⟩,_⟩ := hx
  have supp (z : Pair p) : (decode x).1.weights z ≠ 0 → dom x z := by
    exact fun h => by_contra fun h0 => h (if_neg h0)
  refine ⟨?_,?_⟩
  · by_contra h
    have e := tsum_eq_zero_of_not_summable h
    simp only [decode] at e
    simp only [mul_one,e,mul_zero] at hm
    exact zero_ne_one hm
  · rintro ⟨s,a⟩
    constructor
    · by_cases h : dom x (s,a)
      · rw [decodeWeight _ _ h]
        exact hp _ h
      · exact (show (decode x).1.weights (s,a) = 0 from if_neg h).ge
    · intro h
      have e := (he s a).mp (supp _ h)
      exact ⟨e.1,(agencyEq d s a).mp e.2⟩

theorem reconstruct (hd : (gold p).accepts d) (hx : rows True d x) :
    raw d (decode x) := by
  obtain ⟨hS,hP⟩ := totalAndSupport hx
  refine ⟨?_,?_,hS,(boundedCost hd).weighted hS hP,
    fun t k l j => (boundedColumn (.inl ⟨t,k,l,j⟩)).weighted hS hP,
    fun k l => (boundedColumn (.inr (k,l))).weighted hS hP⟩
  · obtain ⟨a,b,c,e,f,g,⟨h,i,j⟩,k,l,m,n,o,q⟩ := hx
    refine ⟨a,b,c,e,f,g,⟨h,?_,?_⟩,?_,?_,m,?_,o,q⟩
    · exact fun z _ => (hP z).1
    · exact (congrArg (fun s => (1-d.gamma)*s) (noChange x (fun _ => 1))).trans j
    · intro t u v w
      exact (k t u v w).trans (noChange x (fun z => md d x z t u v w)).ge
    · intro u v
      exact (l u v).trans (noChange x (fun z => dy d z u v)).ge
    · exact n.trans (noChange x (imm x)).symm
  · exact fun z h => by_contra fun h0 => h (if_neg h0)

def closed (d : Input p) : Prop :=
  (∀ k l n, d.referralMass k l n > 0 → n ≤ d.ybound k l) ∧
  ∀ s a (t : T p) k l (j : J p k), member d (s,a) →
    (if j.val ≥ 1 ∧ t.val+1 = d.gap k then
      (if tail d k (j.val+1)/tail d k j.val > 0 then trials s a k l j else 0)
      else shiftDay d s a t k l j) ≤ (d.xbound t k l j:ℝ)
theorem sameFlag (hx : rows True d x) : closure d x ↔ closed d := by
  have e : dom x = member d := by
    funext z
    rcases z with ⟨s,a⟩
    exact propext ((hx.2.1 s a).trans (and_congr Iff.rfl (agencyEq d s a)))
  unfold Care.closure closed
  rw [e]
theorem original (b : Result p) (h : (gold p).feasible d b) :
    (decode (encode d b)).1 = b := by
  have h1 : (decode (encode d b)).1.weights = b.weights := by
    funext z
    by_cases hz : b.weights z = 0
    · simp only [decode,encode,hz,ite_self]
    · exact if_pos ((h.1.1 z).2 hz)
  change {b with weights := (decode (encode d b)).1.weights} = b
  rw [h1]

-- Applies on every input accepted by the reference. In particular the
-- calibration graph is unrestricted by support closure.
theorem whole (hd : (gold p).accepts d) (live : Bool) (b : Result p) (v : ℝ × ℝ) :
    (∃ x : Data p, rows True d x ∧ (live = true → closure d x) ∧
      (decode x).1 = b ∧ (submitted p).value d x = v) ↔
    ((gold p).feasible d b ∧ (gold p).value d b = v ∧ (live = true → closed d)) := by
  constructor
  · rintro ⟨x,h,k,rfl,rfl⟩
    obtain ⟨a,e⟩ := Care.accepted (reconstruct hd h)
    exact ⟨a,e.symm.trans (sameCost d x),fun l => (sameFlag h).mp (k l)⟩
  · rintro ⟨h,rfl,k⟩
    have a := Care.complete hd h
    exact ⟨encode d b,a.1,fun l => (sameFlag a.1).mpr (k l),original b h,
      (Care.accepted a).2⟩

theorem liveActual (hd : (gold p).accepts d) (b : Result p) (v : ℝ × ℝ) :
    (∃ x : Data p, (submitted p).feasible d x ∧ (decode x).1 = b ∧ (submitted p).value d x = v) ↔
    ((gold p).feasible d b ∧ (gold p).value d b = v ∧ closed d) := by
  have e (x : Data p) : (submitted p).feasible d x ↔ rows True d x ∧ (true = true → closure d x) := by
    rw [(verbatim d x).1]
    unfold rows
    simp only [true_and]
    tauto
  have t := whole hd true b v
  simp only [e,and_assoc,true_implies] at t ⊢
  exact t
-- In particular the old witness is feasible for both calibration problems.
-- It is rejected by both operational domains because the support is too large.
open CareSeparation in
theorem witnessRecovered :
    (∃ x : Data par, rows True dX x ∧ (decode x).1 = result ∧
      (submitted par).value dX x = (gold par).value dX result) ∧
    ¬ closed dX ∧ ¬ (∃ x, (submitted par).feasible dX x) := by
  have hh := (whole CareSeparation.accepted false result ((gold par).value dX result)).mpr
    ⟨CareSeparation.yes,rfl,by simp⟩
  obtain ⟨x,hx,_,h1,h2⟩ := hh
  refine ⟨⟨x,hx,h1,h2⟩,?_,CareSeparation.mismatchseparation.2.2⟩
  intro hc
  have u := hc.1 0 0 2 (by norm_num [dX,mass])
  norm_num [dX] at u

end Full452
end
#print axioms Full452.reconstruct
#print axioms Full452.original
#print axioms Full452.sameCost
#print axioms Full452.sameFlag
#print axioms Full452.whole
#print axioms Full452.liveActual
#print axioms Full452.witnessRecovered
