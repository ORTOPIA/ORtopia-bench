import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Submission
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BoxStudy
open WholeReference Classical
open scoped BigOperators
noncomputable section
abbrev p : Parameter := ⟨1,1,1,8⟩
-- A product of two independent one-generator intervals.
def image : Set (State p) :=
  {y | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ∀ i, y i = (2+a)*(2+b)}
def exactBox : Envelope p := ⟨fun _ => 5, 1, fun _ _ => 4⟩
-- 4+2a+2b+ab ; separating the monomial ab from a,b gives 4+2a+2b+c.
def looseBox : Envelope p := ⟨fun _ => 4, 3,
  fun j _ => if j.val=2 then 1 else 2⟩
theorem limits {y : State p} (h : y ∈ image) (i : Coord p) : 1 ≤ y i ∧ y i ≤ 9 := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  rw [h i]
  obtain ⟨a1,a2⟩ := abs_le.mp ha
  obtain ⟨b1,b2⟩ := abs_le.mp hb
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1+a by linarith) (show 0 ≤ 1+b by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 2+b by linarith)]
theorem bothCover : covers exactBox image ∧ covers looseBox image := by
  constructor
  · rintro y he
    have hu := limits he (0 : Coord p)
    refine ⟨fun _ => (y 0-5)/4,fun _ => abs_le.mpr ⟨by dsimp; linarith [hu.1],by dsimp; linarith [hu.2]⟩,?_⟩
    intro i
    obtain ⟨a,b,ha,hb,h⟩ := he
    change y i = 5 + ∑ _j : Fin 1, (y 0-5)/4*4
    rw [Fin.sum_univ_one,h i,h 0]
    ring
  · rintro y ⟨a,b,ha,hb,h⟩
    let u : Fin 3 → ℝ := fun j => if j.val=0 then a else if j.val=1 then b else a*b
    refine ⟨u,?_,?_⟩
    · intro j
      change |u j| ≤ 1
      dsimp [u]
      split
      · exact ha
      split
      · exact hb
      rw [abs_mul]
      exact mul_le_one (by assumption) (abs_nonneg _) hb
    · intro i
      change y i = 4 + ∑ j : Fin 3, u j * (if j.val=2 then 1 else 2)
      rw [h i]
      norm_num [u,Fin.sum_univ_succ]
      ring

def online (d : Input p) : Input p := {d with reference := (fun _ => 0), gapTolerance := 10, speedTolerance := 10, inputWeight := 1, speedWeight := 1, gapWeight := 1, decay := 1}
def action (v : ℝ) : Plan p := ⟨fun _ => 0,fun _ _ => v⟩
def boxPlan (d : Input p) (z : Envelope p) (x : Plan p) :=
  ∀ i : Coord p, checkBox (online d) x 0 i (z.center i - radius z i) (z.center i + radius z i)
def direct (d : Input p) (x : Plan p) :=
  ∀ i : Coord p, ∃ a ∈ image, ∃ b ∈ image,
    (∀ y ∈ image, a i ≤ y i ∧ y i ≤ b i) ∧ checkBox (online d) x 0 i (a i) (b i)

theorem directIff (d : Input p) (x : Plan p) :
    direct d x ↔ ∀ i, 1 ≤ x.state 0 i ∧ x.state 0 i ≤ 9 := by
  constructor
  · intro h i
    obtain ⟨a,ha,b,hb,_,hx⟩ := h i
    exact ⟨le_trans (limits ha i).1 hx.2.2.1, le_trans hx.2.2.2 (limits hb i).2⟩
  · intro h i
    refine ⟨fun _ => 1, ⟨-1,-1,by norm_num,by norm_num,fun _ => by norm_num⟩,
      fun _ => 9, ⟨1,1,by norm_num,by norm_num,fun _ => by norm_num⟩,fun _ hy => limits hy i,?_,?_,h i⟩
    · norm_num [online,tolerance]
    · norm_num [online,tolerance]
theorem tight (d : Input p) (x : Plan p) :
    boxPlan d exactBox x ↔ direct d x := by
  rw [directIff]
  have hr (i : Coord p) : radius exactBox i = 4 := by
    change (∑ _ : Fin 1, |(4:ℝ)|) = 4
    norm_num
  simp only [boxPlan,hr]
  norm_num [exactBox,checkBox,online,tolerance]
theorem looseBoundary (d : Input p) :
    boxPlan d looseBox (action 0) ∧ ¬ direct d (action 0) ∧ direct d (action 1) ∧
    objective (online d) (action 0) = 0 ∧ objective (online d) (action 1) = 4 ∧
    (∀ x, direct d x → 4 ≤ objective (online d) x) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hr (i : Coord p) : radius looseBox i = 5 := by
      change (∑ j : Fin 3, |if j.val=2 then (1:ℝ) else 2|) = 5
      norm_num [Fin.sum_univ_succ]
    simp only [boxPlan,hr]
    norm_num [looseBox,action,checkBox,online,tolerance]
  · rw [directIff]
    intro he
    have h := he (0 : Fin 4)
    norm_num [action] at h
  · rw [directIff]
    norm_num [action]
  · norm_num [objective,weight,online,action]
  · norm_num [objective,weight,online,action,Coord,p,Step]
  · intro x hx
    rw [directIff] at hx
    have h (i : Coord p) : 1 ≤ (x.state 0 i)^2 := by nlinarith [(hx i).1]
    have sum (g : Step p → ℝ) : (∑ t, g t) = g 0 := Fin.sum_univ_one _
    have hs : (∑ _i : Coord p, (1:ℝ)) ≤ ∑ i, (x.state 0 i)^2 :=
       Finset.sum_le_sum (fun i _ => h i)
    norm_num [Coord,p] at hs
    simp [objective,sum,weight,online]
    exact le_trans hs (le_add_of_nonneg_right (sq_nonneg _))
#print axioms bothCover
#print axioms tight
#print axioms looseBoundary
end
end BoxStudy

-- Start of r23 mathematical audit
namespace R23Projection
noncomputable section
open WholeReference
open scoped BigOperators
variable {p : Parameter}

theorem inBox (B : Envelope p) (Y : Set (State p)) (h : covers B Y) (i : Coord p)
    {y : State p} (hy : y ∈ Y) :
    B.center i - radius B i ≤ y i ∧ y i ≤ B.center i + radius B i := by
  obtain ⟨a,ha,he⟩ := h y hy
  have hb : |∑ k, a k * B.generator k i| ≤ radius B i := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha k)
  have hh := he i
  obtain ⟨h1,h2⟩ := abs_le.mp hb
  constructor <;> linarith

-- Realize the 2*dim sign choices. This can hold without the entire
-- zonotope being reachable, including correlated multi-dimensional images.
def signs (B : Envelope p) (i : Coord p) (k : Fin B.count) : ℝ :=
  if 0 ≤ B.generator k i then 1 else -1
def corners (B : Envelope p) (Y : Set (State p)) :=
  ∀ i : Coord p,
    (fun r => B.center r - ∑ k, signs B i k * B.generator k r) ∈ Y ∧
    (fun r => B.center r + ∑ k, signs B i k * B.generator k r) ∈ Y

theorem endpoints (B : Envelope p) (Y : Set (State p)) (hs : corners B Y) (i : Coord p) :
    (∃ a ∈ Y, a i = B.center i - radius B i) ∧
    ∃ b ∈ Y, b i = B.center i + radius B i := by
  have h : ∑ k, signs B i k * B.generator k i = radius B i := by
    apply Finset.sum_congr rfl
    intro k _
    unfold signs
    split
    · rename_i hk
      rw [abs_of_nonneg hk,one_mul]
    · rename_i hk
      rw [abs_of_neg (lt_of_not_ge hk),neg_one_mul]
  exact ⟨⟨_,(hs i).1,congrArg (fun u => B.center i-u) h⟩,
    ⟨_,(hs i).2,congrArg (fun u => B.center i+u) h⟩⟩

theorem allStages (d : Input p) (x : Plan p)
    (cover : ∀ t, covers (d.enclose (projected d x t)) (projected d x t))
    (real : ∀ t, corners (d.enclose (projected d x t)) (projected d x t)) :
    ((model p).feasible d x ↔ (submitted p).feasible d x) ∧
      (model p).value d x = (submitted p).value d x := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro h t
    refine ⟨(h t).1.1,(h t).1.2,?_⟩
    intro i
    obtain ⟨⟨a,ha,h₁⟩,b,hb,h₂⟩ := endpoints _ _ (real t) i
    refine ⟨a,ha,b,hb,?_,?_⟩
    · rw [h₁,h₂]
      exact fun _ hy => inBox _ _ (cover t) i hy
    · rw [h₁,h₂]
      exact (h t).2.2 i
  · intro h t
    refine ⟨⟨(h t).1,(h t).2.1⟩,cover t,?_⟩
    intro i
    obtain ⟨a,ha,b,hb,hm,hcheck⟩ := (h t).2.2 i
    obtain ⟨⟨l,hl,he⟩,u,hu,hf⟩ := endpoints _ _ (real t) i
    have lo := le_antisymm ((hm l hl).1.trans he.le) (inBox _ _ (cover t) i ha).1
    have hi := le_antisymm (inBox _ _ (cover t) i hb).2 (hf.ge.trans (hm u hu).2)
    rw [lo,hi] at hcheck
    exact hcheck

-- Independently generated coefficients fill all sign choices automatically.
theorem generated (B : Envelope p) (Y : Set (State p))
    (im : ∀ a : Fin B.count → ℝ, (∀ k, |a k| ≤ 1) →
      (fun i => B.center i + ∑ k, a k * B.generator k i) ∈ Y) : corners B Y := by
  intro i
  have h (k) : |signs B i k| ≤ 1 := by unfold signs; split <;> norm_num
  refine ⟨?_,im (signs B i) h⟩
  simpa only [neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg] using
    im (fun k => -signs B i k) (fun k => by simpa using h k)
#print axioms inBox
#print axioms endpoints
#print axioms allStages
#print axioms generated
end
end R23Projection

-- Start R24
namespace Envelope24
noncomputable section
open WholeReference Classical
open scoped BigOperators
variable {p : Parameter}
def box (l u : State p) : Envelope p :=
  ⟨fun i => (l i+u i)/2,2*(p.followers+1),
    fun j i => if j=i then (u i-l i)/2 else 0⟩

theorem boxBounds (l u : State p) (h : ∀ i, l i ≤ u i) (i : Coord p) :
    (box l u).center i - radius (box l u) i = l i ∧
    (box l u).center i + radius (box l u) i = u i := by
  have hr : radius (box l u) i = (u i-l i)/2 := by
    unfold radius box
    dsimp only
    rw [Finset.sum_eq_single i]
    · simp [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (h i)) (by norm_num : (0:ℝ) ≤ 2))]
    · intro j _ hj; simp [hj]
    · simp
  rw [hr]
  simp only [box]
  constructor <;> ring

theorem encloses (l u : State p) (Y : Set (State p))
    (h : ∀ y ∈ Y, ∀ i, l i ≤ y i ∧ y i ≤ u i) : covers (box l u) Y := by
  intro y hy
  let a := fun i => (2*y i-l i-u i)/(u i-l i)
  refine ⟨a,?_,?_⟩
  · intro i
    obtain ⟨hl,hu⟩ := h y hy i
    by_cases e : l i = u i
    · simp [a,e]
    have pos := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) e)
    exact abs_le.mpr ⟨(le_div_iff pos).mpr (by linarith),(div_le_iff pos).mpr (by linarith)⟩
  · intro i
    change y i = (l i+u i)/2 + ∑ j : Coord p, a j * (if j=i then (u i-l i)/2 else 0)
    rw [Finset.sum_eq_single i]
    · obtain ⟨hl,hu⟩ := h y hy i
      rw [if_pos rfl]
      by_cases e : l i = u i
      · rw [e,sub_self,zero_div,mul_zero]; linarith
      · have hn : u i-l i ≠ 0 := sub_ne_zero.mpr (Ne.symm e)
        dsimp [a]; field_simp
    · intro j _ hj; simp [hj]
    · simp

-- Universal over the actual data-driven propagation, not a postulated toy image.
def sharp (B : Envelope p) (Y : Set (State p)) :=
  covers B Y ∧ ∀ i, (∃ a ∈ Y, B.center i-radius B i = a i) ∧
                    (∃ b ∈ Y, B.center i+radius B i = b i)
def tightControl (d : Input p) (x : Plan p) :=
  ∀ t, allowed d.commandLimit (x.command t) ∧
    ∃ B : Envelope p, sharp B (projected d x t) ∧
      ∀ i, checkBox d x t i (B.center i-radius B i) (B.center i+radius B i)

theorem objective_preserving (d : Input p) (x : Plan p) :
    ((submitted p).feasible d x ↔ tightControl d x) ∧
    (submitted p).value d x = objective d x := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro hx t
    have h := (hx t).2.2
    choose a ha b hb hm hc using h
    let l := fun i => a i i
    let u := fun i => b i i
    have bounds (i) := boxBounds l u (fun j => (hm j _ (ha j)).2) i
    refine ⟨⟨(hx t).1,(hx t).2.1⟩,box l u,⟨encloses l u _ (fun y hy i => hm i y hy),?_⟩,?_⟩
    · exact fun i => ⟨⟨_,ha i,(bounds i).1⟩,⟨_,hb i,(bounds i).2⟩⟩
    · intro i; rw [(bounds i).1,(bounds i).2]; exact hc i
  · intro hx t
    obtain ⟨hh,B,⟨cov,h⟩,hc⟩ := hx t
    refine ⟨hh.1,hh.2,?_⟩
    intro i
    obtain ⟨⟨a,ha,hl⟩,b,hb,hu⟩ := h i
    refine ⟨a,ha,b,hb,?_,?_⟩
    · rw [←hl,←hu]; exact fun y hy => R23Projection.inBox _ _ cov i hy
    · rw [←hl,←hu]; exact hc i
#print axioms boxBounds
#print axioms encloses
#print axioms objective_preserving
end
end Envelope24

-- R25. Separate the two printed physical initial rows from any rule
-- assigning the initial lifted set. No extra online noise is added at k.
namespace Initial480
open WholeReference
noncomputable section
variable {p : Parameter}

-- (50g,h). The zonotope with zero generators is the singleton.
def physicalRows (d : Input p) (x : State p) (Y : Set (State p)) : Prop :=
  x = d.measured ∧ Y = {d.measured}

-- original.json, initial.  The extra equality enters the recursion at step 0.
def initial (d : Input p) (x : State p) (Y : Set (State p)) (Z : Set (Lift p)) : Prop :=
  physicalRows d x Y ∧ Z = {d.encode d.measured}

theorem recursionBase (d : Input p) (a : Plan p) (x : State p) (Y : Set (State p)) :
    initial d x Y (reachable d a 0) ↔ physicalRows d x Y :=
  ⟨fun h => h.1, fun h => ⟨h,rfl⟩⟩

-- Exact image of the physical set under the fixed functions in (19), (26).
-- The equality with this image is an explicit hypothesis about initialization.
theorem exactImage (d : Input p) (x : State p) (Y : Set (State p)) (Z : Set (Lift p))
    (h : physicalRows d x Y) :
    initial d x Y Z ↔ Z = d.encode '' Y := by
  rw [h.2, Set.image_singleton]
  exact ⟨fun e => e.2,fun e => ⟨⟨h.1,rfl⟩,e⟩⟩

-- First 2n coordinates of (26).  No positivity of tracking weights is needed.
def readState (z : Lift p) : State p :=
  fun j => z ⟨j.val,lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
def retains (d : Input p) := ∀ x, readState (d.encode x) = x

theorem retainedCoordinates (d : Input p) (hd : domain d) : retains d :=
  fun x => funext (hd.2.2.2.1 x)

-- Every point must carry the features of its own physical coordinates.
def consistent (d : Input p) (Y : Set (State p)) (Z : Set (Lift p)) : Prop :=
  readState '' Z = Y ∧ ∀ z ∈ Z, z = d.encode (readState z)

theorem consistentIff (d : Input p) (hr : retains d) (Y : Set (State p)) (Z : Set (Lift p)) :
    consistent d Y Z ↔ Z = d.encode '' Y := by
  constructor
  · rintro ⟨hp,hg⟩
    apply Set.ext
    intro z
    constructor
    · intro hz
      refine ⟨readState z,?_,(hg z hz).symm⟩
      rw [← hp]
      exact ⟨z,hz,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      rw [← hp] at hx
      obtain ⟨z,hz,rfl⟩ := hx
      rw [← hg z hz]
      exact hz
  · rintro rfl
    constructor
    · apply Set.ext
      intro x
      constructor
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        rw [hr y]
        exact hy
      · intro hx
        exact ⟨d.encode x,⟨x,hx,rfl⟩,hr x⟩
    · rintro _ ⟨y,_,rfl⟩
      rw [hr y]

theorem uniqueConsistent (d : Input p) (x : State p) (Y : Set (State p))
    (hr : retains d) (h : physicalRows d x Y) :
    (∃! Z, consistent d Y Z) ∧
      ∀ Z, consistent d Y Z ↔ initial d x Y Z := by
  constructor
  · exact ⟨d.encode '' Y,(consistentIff d hr Y _).mpr rfl,
      fun Z hz => (consistentIff d hr Y Z).mp hz⟩
  · intro Z
    exact (consistentIff d hr Y Z).trans (exactImage d x Y Z h).symm

-- An outer segment along a learned coordinate, tested only against (50g,h),
-- physical projection, and coverage. It violates the exact feature relation.
-- This is no assertion that (50b) prescribes this segment.
def vary (d : Input p) (a : ℝ) : Lift p :=
  fun i => d.encode d.measured i + if i.val = 2*(p.followers+1) then a else 0

theorem physicalRowsAlone (d : Input p) (hr : retains d) (hf : 0 < p.features)
    (x : State p) (Y : Set (State p)) (h : physicalRows d x Y) :
    ∃ Z : Set (Lift p), readState '' Z = Y ∧ d.encode '' Y ⊆ Z ∧
      ¬ initial d x Y Z ∧ ¬ consistent d Y Z := by
  let Z : Set (Lift p) := {z | ∃ a : ℝ, |a| ≤ 1 ∧ z = vary d a}
  have hv (a : ℝ) : readState (vary d a) = d.measured := by
    rw [← hr d.measured] -- compare the retained coordinates
    change readState (vary d a) = readState (d.encode d.measured)
    funext i
    simp [readState,vary,ne_of_lt i.isLt]
  have zero : d.encode d.measured ∈ Z := by
    refine ⟨0,by norm_num,?_⟩
    funext i
    simp [vary]
  have hp : readState '' Z = Y := by
    rw [h.2]
    apply Set.ext
    intro y
    constructor
    · rintro ⟨_,⟨a,_,rfl⟩,rfl⟩
      exact hv a
    · intro hy
      change y = d.measured at hy
      exact ⟨d.encode d.measured,zero,(hr _).trans hy.symm⟩
  have hc : d.encode '' Y ⊆ Z := by
    rw [h.2,Set.image_singleton]
    exact Set.singleton_subset_iff.mpr zero
  have hn : ¬ initial d x Y Z := by
    intro hi
    have hw : vary d 1 ∈ Z := ⟨1,by norm_num,rfl⟩
    rw [hi.2] at hw
    change vary d 1 = d.encode d.measured at hw
    let j : Feature p := ⟨2*(p.followers+1),Nat.lt_add_of_pos_right hf⟩
    have e := congrFun hw j
    simp [vary,j] at e
  exact ⟨Z,hp,hc,hn,fun he => hn ((exactImage d x Y Z h).mpr
    ((consistentIff d hr Y Z).mp he))⟩

#print axioms recursionBase
#print axioms exactImage
#print axioms retainedCoordinates
#print axioms consistentIff
#print axioms uniqueConsistent
#print axioms physicalRowsAlone
end
end Initial480

