import WholeReference
import NativeTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Image

open scoped BigOperators
open WholeReference
namespace NativePolicies
noncomputable section
open Classical

def num (b : Bool) : ℝ := if b then 1 else 0
abbrev Bit := {r : ℝ // r = 0 ∨ r = 1}

def bitValue : Bool ≃ Bit where
  toFun b := ⟨num b, by cases b <;> simp [num]⟩
  invFun r := decide (r.val = 1)
  left_inv b := by cases b <;> simp [num]
  right_inv r := by
    apply Subtype.ext
    obtain ⟨r, hr | hr⟩ := r <;> subst r <;> norm_num [num]

-- A row with a nonbinary entry cannot match a binary action. Multiple table
-- indices may store identical rows; existence preserves their set semantics.
abbrev Table (ι : Type) := Finset (ι → ℝ)
def member {ι} (tab : Table ι) (v : ι → Bool) := ∃ row ∈ tab, ∀ j, num (v j) = row j
def enumerate {ι} [Fintype ι] (P : (ι → Bool) → Prop) : Table ι := by
  classical
  exact (Finset.univ.filter P).image (fun f j => num (f j))

theorem enum_iff {ι} [Fintype ι] (P : (ι → Bool) → Prop) (f : ι → Bool) :
    member (enumerate P) f ↔ P f := by
  classical
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hr
    have e : f = g := by
      funext j
      have eq := h j
      by_cases hf : f j = true <;> by_cases hg' : g j = true <;> simp_all [num]
    simpa [e] using (Finset.mem_filter.mp hg).2
  · intro h
    exact ⟨_, Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩,fun _ => rfl⟩


def indexedRows {ι κ : Type} [Fintype κ] (row : κ → ι → ℝ) : Table ι := by
  classical
  exact Finset.univ.image row

theorem indexedMembership {ι κ : Type} [Fintype κ] (row : κ → ι → ℝ) (v : ι → Bool) :
    member (indexedRows row) v ↔ ∃ k, ∀ i, num (v i) = row k i := by
  classical
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨j,h⟩
  · rintro ⟨j,h⟩
    exact ⟨row j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,h⟩

theorem allTablesHaveIndices {ι : Type} (s : Table ι) :
    indexedRows (fun j : {f // f ∈ s} => j.val) = s := by
  classical
  ext f
  simp [indexedRows]

theorem auxiliaryInputs {p : Parameter} (nx ny nu nr : Nat) (e : U p → ℝ) :
    (nx=p.actions ∧ ny=p.recourse ∧ nu=p.signals ∧ nr=p.uncertaintyRows ∧ ∀ i, e i=1) ↔
    (nx=p.actions ∧ ny=p.recourse ∧ nu=p.signals ∧ nr=p.uncertaintyRows ∧ e=fun _ => 1) := by
  constructor
  · rintro ⟨a,b,c,d,h⟩; exact ⟨a,b,c,d,funext h⟩
  · rintro ⟨a,b,c,d,rfl⟩; exact ⟨a,b,c,d,fun _ => rfl⟩

structure Tables (p : Parameter) where
  first : Table (X p)
  acquire : Table (U p)
  recourse : Table (Y p)

def canonicalTables {p} (d : Input p) : Tables p :=
  ⟨enumerate d.allowedX, enumerate d.allowedW, enumerate d.allowedY⟩

def fromTables {p} (d : Input p) (s : Tables p) : Input p :=
  {d with allowedX := member s.first, allowedW := member s.acquire, allowedY := member s.recourse}

theorem tableRoundTrip {p} (d : Input p) : fromTables d (canonicalTables d) = d := by
  have same {ι : Type} [Fintype ι] (s : (ι → Bool) → Prop) : member (enumerate s) = s :=
    funext fun f => propext (enum_iff s f)
  cases d; simp [fromTables,canonicalTables,same]

def weighted (v a b : ℝ) : Prop := 0 ≤ v ∧ v ≤ b ∧ v ≤ a ∧ b+a-1 ≤ v
def switched (m z g v : ℝ) : Prop :=
  v ≤ g + m*(1-z) ∧ v ≤ m*z ∧ 0-m*z ≤ v ∧ g-m*(1-z) ≤ v

theorem redundantBounds (m : ℝ) (b : Bool) (g v : ℝ) (h : switched m (num b) g v) :
    0-m*1 ≤ g ∧ g ≤ m*1 := by
  obtain ⟨a,c,d,e⟩ := h
  cases b <;> simp [num] at * <;> constructor <;> linarith

def nativeRows {p} (d : Input p) (s : Tables p) (x : Plan p) : Prop :=
  member s.first x.first ∧ member s.acquire x.acquire ∧ (∀ k, member s.recourse (x.recourse k)) ∧
  (∀ k, 0 ≤ x.alpha k) ∧ (∀ r, 0 ≤ x.beta r) ∧ (∀ k r, 0 ≤ x.policyBeta k r) ∧
  (∑ k, x.alpha k) = 1 ∧
  (∀ i, (∑ r, d.a r i * x.beta r) = ∑ k, x.activeGamma k i) ∧
  (∀ k i, (∑ r, d.a r i * x.policyBeta k r) + x.activeGamma k i =
      ((∑ j, d.firstCost i j * x.weightedFirst k j) + (∑ j, d.signalCost i j * x.weightedAcquire k j)) +
      ∑ j, d.recourseCost i j * x.weightedRecourse k j) ∧
  (∀ k h, ((∑ j, d.firstUse h j * num (x.first j)) + (∑ j, d.signalUse h j * num (x.acquire j))) +
      (∑ j, d.recourseUse h j * num (x.recourse k j)) ≤ d.capacity h) ∧
  (∀ k j, weighted (x.weightedFirst k j) (x.alpha k) (num (x.first j))) ∧
  (∀ k j, weighted (x.weightedAcquire k j) (x.alpha k) (num (x.acquire j))) ∧
  (∀ k j, weighted (x.weightedRecourse k j) (x.alpha k) (num (x.recourse k j))) ∧
  (∀ k i, switched d.bigM (num (x.acquire i)) (x.gamma k i) (x.activeGamma k i)) ∧
  (∀ k i, 0 - d.bigM*1 ≤ x.gamma k i ∧ x.gamma k i ≤ d.bigM*1)

theorem feasibleIff {p} (d : Input p) (s : Tables p) (x : Plan p) :
    nativeRows d s x ↔ (model p).feasible (fromTables d s) x := by
  have eq (v a : ℝ) (b : Bool) : weighted v a (num b) ↔
      0 ≤ v ∧ v ≤ num b ∧ v ≤ a ∧ a-1+num b ≤ v := by
    unfold weighted
    have h : num b + a - 1 = a-1+num b := by ring
    rw [h]
  unfold nativeRows
  simp only [eq, switched, zero_sub]
  constructor
  · rintro ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o,_⟩
    exact ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o⟩
  · rintro ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o⟩
    refine ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o,?_⟩
    intro k i
    have hs : switched d.bigM (num (x.acquire i)) (x.gamma k i) (x.activeGamma k i) := by
      unfold switched; rw [zero_sub]; exact o k i
    simpa using redundantBounds _ _ _ _ hs

def value {p} (d : Input p) (x : Plan p) : ℝ :=
  (∑ r, d.b r * x.beta r) + ∑ k, ∑ r, d.b r * x.policyBeta k r

def candidate (p : Parameter) (tabs : Input p → Tables p) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.bigM
  feasible := fun d x => nativeRows d (tabs d) x
  observe := fun _ x => x
  value := value
  sense := .min

def referenceVia (p : Parameter) (tabs : Input p → Tables p) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => (model p).accepts (fromTables d (tabs d))
  feasible := fun d x => (model p).feasible (fromTables d (tabs d)) x
  observe := fun _ x => x
  value := fun d x => (model p).value (fromTables d (tabs d)) x
  sense := .min

theorem anyTables (p) (tabs : Input p → Tables p) :
    ModelJudge.Equivalent (referenceVia p tabs) (candidate p tabs) := by
  apply NativeTransfer.ofPlanPredicates (referenceVia p tabs) (candidate p tabs) (fun _ x => x) (fun _ x => x) rfl
  · intro d; rfl
  · intro d _ x hx; exact ⟨(feasibleIff d _ x).mpr hx,rfl,rfl⟩
  · intro d _ x hx; exact ⟨(feasibleIff d _ x).mp hx,rfl,rfl⟩

theorem wholeCertificate (p : Parameter) :
    ModelJudge.Equivalent (model p) (candidate p canonicalTables) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p canonicalTables) (fun _ x => x) (fun _ x => x) rfl
  · intro d; rfl
  · intro d _ x hx
    exact ⟨(feasibleIff d _ x).mpr (by
      have e := congrArg (fun u : Input p => (model p).feasible u x) (tableRoundTrip d)
      exact e.mpr hx),rfl,rfl⟩
  · intro d _ x hx
    have h := (feasibleIff d (canonicalTables d) x).mp hx
    have e := congrArg (fun u : Input p => (model p).feasible u x) (tableRoundTrip d)
    exact ⟨e.mp h,rfl,rfl⟩

#print axioms wholeCertificate
#print axioms anyTables
#print axioms redundantBounds
#print axioms tableRoundTrip
#print axioms bitValue
#print axioms indexedMembership
#print axioms allTablesHaveIndices
#print axioms auxiliaryInputs
end
end NativePolicies
