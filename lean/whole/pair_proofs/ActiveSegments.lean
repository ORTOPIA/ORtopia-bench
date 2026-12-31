import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

open WholeReference PlanGraph Classical
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ActiveSegments
noncomputable section
variable {p : Parameter} {d : Input p}

theorem oneHot (x : Raw p) (i : Job p) (one : ∑ s, flag x i s = 1) :
    ∃ u, flag x i u = 1 ∧ ∀ s, s ≠ u → flag x i s = 0 := by
  obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (one ▸ one_ne_zero :
    ∑ s, flag x i s ≠ 0)
  have chosenOne : flag x i u = 1 := by
    unfold flag at *
    cases e : x.chosen i u <;> simp [e] at hu ⊢
  refine ⟨u,chosenOne,?_⟩
  have zz : ∑ s ∈ Finset.univ.erase u, flag x i s = 0 := by
    have eq := Finset.sum_erase_add Finset.univ (flag x i) (Finset.mem_univ u)
    rw [one, chosenOne] at eq
    linarith
  exact fun s h => (Finset.sum_eq_zero_iff_of_nonneg
    (fun a (_ : a ∈ Finset.univ.erase u) => show 0 ≤ flag x i a by unfold flag; split <;> norm_num)).mp
      zz s (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)

-- On a normalized adjacent convex combination the separately stated
-- bounds on a square variable's level follow even for repeated breakpoints.
theorem bounds (ok : accepts p d) (x : Raw p) (i : Job p) (ha : active d i)
    (one : ∑ s, flag x i s = 1) (w : Point p → ℝ) (hw : ∀ t, 0 ≤ w t)
    (norm : ∑ t, w t = 1) (val : x.level i = ∑ t, w t * d.breakpoint i t)
    (adj : ∀ t, w t ≤ adjacent x i t) :
    (∑ s : Segment p, flag x i s * d.breakpoint i s.castSucc) ≤ x.level i ∧
    x.level i ≤ (∑ s : Segment p, flag x i s * d.breakpoint i s.succ) := by
  obtain ⟨u,chosenOne,off⟩ := oneHot x i one
  have mono := (ok.2.2.2.2.2.2 i ha).2.2
  have onSum (f : Segment p → ℝ) : (∑ s, flag x i s * f s) = f u := by
    rw [Finset.sum_eq_single u, chosenOne, one_mul]
    · intro s _ h
      rw [off s h, zero_mul]
    · simp
  have ends (t : Point p) (nz : w t ≠ 0) : u.castSucc ≤ t ∧ t ≤ u.succ := by
    have h := adj t
    unfold adjacent at h
    rw [Finset.sum_eq_single u] at h
    · split at h
      · change u.val ≤ t.val ∧ t.val ≤ u.val+1
        omega
      · exact (nz (le_antisymm h (hw t))).elim
    · intro s _ ne
      rw [off s ne]
      simp
    · simp
  rw [onSum (fun s => d.breakpoint i s.castSucc), onSum (fun s => d.breakpoint i s.succ), val]
  constructor
  · calc
      _ = ∑ t, w t * d.breakpoint i u.castSucc := by rw [← Finset.sum_mul,norm,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ => by
        by_cases z : w t = 0
        · simp [z]
        · exact mul_le_mul_of_nonneg_left (mono _ _ (ends t z).1) (hw t)
  · calc
      _ ≤ ∑ t, w t * d.breakpoint i u.succ := Finset.sum_le_sum fun t _ => by
        by_cases z : w t = 0
        · simp [z]
        · exact mul_le_mul_of_nonneg_left (mono _ _ (ends t z).2) (hw t)
      _ = _ := by rw [← Finset.sum_mul,norm,one_mul]
def clear (d : Input p) (y : Plan p) : Plan p :=
  { y with chosen := fun i s => if active d i then y.chosen i s else false }

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { submitted p with observe := fun d x => clear d ((submitted p).observe d x) }

theorem retains (d : Input p) (y : Plan p) :
    (clear d y).level = y.level ∧ (clear d y).lifted = y.lifted ∧
    ∀ i, active d i → (clear d y).chosen i = y.chosen i :=
  ⟨rfl,rfl,fun i h => by simp [clear,h]⟩

def near (y : Plan p) (i : Job p) (t : Point p) : ℝ :=
  ∑ s : Segment p, if t.val = s.val ∨ t.val = s.val+1 then
    (if y.chosen i s then 1 else 0) else 0

theorem nearEq (x : Raw p) (i : Job p) (t : Point p) :
    near x.toPlan i t = adjacent x i t := by
  simp only [near,adjacent,flag,eq_comm]

theorem toCandidate (x : Raw p) (hx : feasible d x) :
    (submitted p).feasible d x.toPlan ∧ clear d x.toPlan = x.toPlan := by
  rcases hx with ⟨l,m,c,b,q,h,z⟩
  refine ⟨⟨l,m,?_,?_,?_,c⟩,?_⟩
  · intro i a
    apply h i
    rcases a with hi | ⟨j,_,hj⟩
    · exact Or.inl hi
    · exact Or.inr ⟨j,hj⟩
  · rintro i j ⟨_,e⟩
    rcases b i j e with ⟨nn,li,lj,v,norm,hi,hj⟩
    refine ⟨x.pairWeight i j,⟨⟨⟨⟨⟨norm,li⟩,lj⟩,v⟩,fun t => ?_⟩,fun t => ?_⟩,nn⟩
    · exact (hi t).trans_eq (nearEq x i t).symm
    · exact (hj t).trans_eq (nearEq x j t).symm
  · intro i e
    rcases q i e with ⟨nn,norm,li,lo,up,_,_,hi⟩
    simp only [pow_two] at lo up
    exact ⟨x.singleWeight i,⟨⟨⟨⟨norm,li⟩,lo⟩,up⟩,fun t => (hi t).trans_eq (nearEq x i t).symm⟩,nn⟩
  · have same : (clear d x.toPlan).chosen = x.chosen := by
      funext i s
      by_cases hi : active d i
      · simp [clear,hi]
      · simp [clear,hi,z i hi s]
    exact congrArg (fun a => Plan.mk x.level x.lifted a) same

theorem liftPlan (ok : accepts p d) (y : Plan p) (hy : (submitted p).feasible d y) :
    ∃ x : Raw p, feasible d x ∧ x.toPlan = clear d y := by
  rcases hy with ⟨l,m,h,b,q,c⟩
  choose! w bw using b
  choose! v qv using q
  let x : Raw p := ⟨clear d y,w,v⟩
  have key : ∀ i, active d i → (∑ s, flag x i s) = 1 := by
    intro i hi
    have hc : (∑ s, if y.chosen i s then (1:ℝ) else 0) = 1 := by
      apply h i
      rcases hi with e|⟨j,e⟩
      · exact Or.inl e
      · refine Or.inr ⟨j,?_,e⟩
        rcases e with a|a
        · exact ne_of_lt (ok.2.2.2.1 i j a)
        · exact ne_of_gt (ok.2.2.2.1 j i a)
    simpa only [flag,x,clear,if_pos hi] using hc
  have agree (i : Job p) (hi : active d i) (t : Point p) : near y i t = adjacent x i t := by
    rw [← nearEq]
    simp [near,x,clear,hi]
  refine ⟨x,⟨l,m,c,?_,?_,key,?_⟩,rfl⟩
  · intro i j e
    rcases bw i j ⟨ok.2.2.2.1 i j e,e⟩ with ⟨⟨⟨⟨⟨⟨norm,li⟩,lj⟩,vl⟩,bi⟩,bj⟩,nn⟩
    exact ⟨nn,li,lj,vl,norm,
      fun t => (bi t).trans_eq (agree i (.inr ⟨j,.inl e⟩) t),
      fun t => (bj t).trans_eq (agree j (.inr ⟨i,.inr e⟩) t)⟩
  · intro i e
    rcases qv i e with ⟨⟨⟨⟨⟨norm,li⟩,lo⟩,up⟩,ai⟩,nn⟩
    have ad : ∀ t, v i t ≤ adjacent x i t :=
      fun t => (ai t).trans_eq (agree i (.inl e) t)
    have bb := bounds ok x i (.inl e) (key i (.inl e)) (v i) nn norm li ad
    refine ⟨nn,norm,li,?_,?_,bb.1,bb.2,ad⟩
    · rw [pow_two]; exact lo
    · simp only [pow_two]; exact up
  · intro i hi s
    simp [x,clear,hi]

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d _ x hx
    have h := toCandidate x hx
    exact ⟨x.toPlan,h.1,h.2,rfl⟩
  · intro d hd y hy
    obtain ⟨x,hx,eq⟩ := liftPlan hd y hy
    refine ⟨x,hx,eq,?_⟩
    dsimp only [refGraph,model,charge,candGraph,submitted]
    rw [eq]
    rfl

-- An unused flag is visible in the raw coordinates.
abbrev tiny : Parameter := ⟨1,1,1⟩
def instance0 : Input tiny :=
  ⟨fun _ _ => false,fun _ => false,fun _ _ => 0,fun _ => 0,
   fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,fun _ => 0⟩
def unused : Plan tiny := ⟨fun _ => 0,fun _ _ => 0,fun _ _ => true⟩

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a := model tiny) (b := submitted tiny) instance0 unused ?_ ?_ ?_ (h tiny)
  · norm_num [model,accepts,instance0,active,tiny]
  · dsimp only [submitted,instance0,unused]
    norm_num
  · rintro ⟨x,hx,obs,_⟩
    change x.toPlan = unused at obs
    have bit := hx.2.2.2.2.2.2 0 (by simp [active,instance0]) 0
    rw [obs] at bit
    contradiction
end
end ActiveSegments
#print axioms ActiveSegments.retains
#print axioms ActiveSegments.bounds
#print axioms ActiveSegments.toCandidate
#print axioms ActiveSegments.liftPlan
#print axioms ActiveSegments.operational
#print axioms ActiveSegments.separation
