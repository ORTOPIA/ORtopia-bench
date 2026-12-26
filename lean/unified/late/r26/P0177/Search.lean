
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
-- Standalone copy of r19's typed translation and shortcut construction.
-- operations, visits, truck, robot, sync, binaryPlan, cover, balance, depot, connect, duration


namespace ModelJudge
set_option autoImplicit false

inductive Sense where
  | min | max
  deriving DecidableEq, Repr

/-- I is the common space of possible inputs, P the business decisions with
    their identities and units, and V the exact reported objective value.
    Each model owns its raw decision type, which may include private auxiliaries. -/
structure Model (I P V : Type) where
  Raw : I → Type
  accepts : I → Prop
  feasible : (i : I) → Raw i → Prop
  observe : (i : I) → Raw i → P
  value : (i : I) → Raw i → V
  sense : Sense

end ModelJudge


namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

abbrev Parameter := Nat
abbrev Node (p : Parameter) := Option (Fin p)

structure Input (p : Parameter) where
  coordX : Node p → ℝ
  coordY : Node p → ℝ
  distance : Node p → Node p → ℝ
  truckSpeed : ℝ
  robotSpeed : ℝ
  service : ℝ
  loadTime : ℝ
  unloadTime : ℝ
  robotCapacity : Nat

def legal {p : Parameter} (d : Input p) : Prop :=
  0 < d.truckSpeed ∧ 0 < d.robotSpeed ∧ 0 ≤ d.service ∧ 0 ≤ d.loadTime ∧
  0 ≤ d.unloadTime ∧ ∀ a b, 0 ≤ d.distance a b ∧ (d.distance a b)^2 =
    (d.coordX a - d.coordX b)^2 + (d.coordY a - d.coordY b)^2

structure Operation (p : Parameter) where
  departure : Node p
  truck : List (Fin p)
  robot : List (Fin p)
  reunion : Node p
  deriving DecidableEq

def allowed {p : Parameter} (d : Input p) (o : Operation p) : Prop :=
  (o.truck ++ o.robot).Nodup ∧ o.robot.length ≤ d.robotCapacity

def distanceAlong {p : Parameter} (d : Input p) (last : Node p) :
    Node p → List (Fin p) → ℝ
  | a, [] => d.distance a last
  | a, i :: rest => d.distance a (some i) + distanceAlong d last (some i) rest

def operationCost {p : Parameter} (d : Input p) (o : Operation p) : ℝ :=
  let truck := 3600 * distanceAlong d o.reunion o.departure o.truck / d.truckSpeed +
    d.service * ((o.truck.length : ℝ) + if o.reunion.isSome then 1 else 0)
  let robot := if o.robot.isEmpty then 0 else
    3600 * distanceAlong d o.reunion o.departure o.robot / d.robotSpeed +
    (o.robot.length : ℝ) * d.service + d.loadTime + d.unloadTime
  max truck robot

structure Plan (p : Parameter) where
  selected : Finset (Operation p)
  boundary : Node p → Bool

abbrev Value (_ : Parameter) := ℝ
def visits {p : Parameter} (o : Operation p) (v : Node p) : Prop :=
  o.departure = v ∨ o.reunion = v ∨ ∃ i ∈ o.truck ++ o.robot, some i = v

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ o ∈ x.selected, allowed d o) ∧ (∀ v, ∃ o ∈ x.selected, visits o v) ∧
  (∀ v, (x.selected.filter fun o => o.departure = v).card ≤ (if x.boundary v then 1 else 0)) ∧
  (∀ v, (x.selected.filter fun o => o.departure = v).card =
    (x.selected.filter fun o => o.reunion = v).card) ∧
  (∀ S : Finset (Node p), none ∉ S → ∀ v ∈ S, x.boundary v = true →
    ∃ o ∈ x.selected, o.departure ∉ S ∧ o.reunion ∈ S) ∧
  (∃ o ∈ x.selected, o.reunion = none) ∧ x.boundary none = true

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ o ∈ x.selected, operationCost d o
  sense := .min

end
end WholeReference

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (p : GParam) := WholeReference.Value p
end

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => (GPlan p)
  accepts := fun _ => True
  feasible := fun d x => ((∀ v62 : (WholeReference.Operation p), ((v62 ∈ (WholeReference.Plan.selected x)) → (((List.Nodup ((WholeReference.Operation.truck v62) ++ (WholeReference.Operation.robot v62))) ∧ (∀ v78 : (Fin p), ((v78 ∈ ((WholeReference.Operation.truck v62) ++ (WholeReference.Operation.robot v62))) → (((WholeReference.Operation.departure v62) ≠ (Option.some v78)) ∧ ((WholeReference.Operation.reunion v62) ≠ (Option.some v78)))))) ∧ ((List.length (WholeReference.Operation.truck v62)) ≤ p) ∧ ((List.length (WholeReference.Operation.robot v62)) ≤ (min (WholeReference.Input.robotCapacity d) p))))) ∧ (∀ v113 : (Option (Fin p)), ((∑ v118 in ((WholeReference.Plan.selected x) : Finset (WholeReference.Operation p)), (if (((WholeReference.Operation.departure v118) = v113) ∨ ((WholeReference.Operation.reunion v118) = v113) ∨ (∃ v131 : (Fin p), ((v131 ∈ ((WholeReference.Operation.truck v118) ++ (WholeReference.Operation.robot v118))) ∧ (v113 = (Option.some v131))))) then ((1) : (Nat)) else ((0) : (Nat)))) ≥ (1))) ∧ (∀ v155 : (Option (Fin p)), (((∑ v161 in ((WholeReference.Plan.selected x) : Finset (WholeReference.Operation p)), (if ((WholeReference.Operation.reunion v161) = v155) then ((1) : (Nat)) else ((0) : (Nat)))) = (∑ v177 in ((WholeReference.Plan.selected x) : Finset (WholeReference.Operation p)), (if ((WholeReference.Operation.departure v177) = v155) then ((1) : (Nat)) else ((0) : (Nat))))) ∧ ((∑ v194 in ((WholeReference.Plan.selected x) : Finset (WholeReference.Operation p)), (if ((WholeReference.Operation.departure v194) = v155) then ((1) : (Nat)) else ((0) : (Nat)))) ≤ (if (((WholeReference.Plan.boundary x) v155) = (true)) then ((1) : (Nat)) else ((0) : (Nat)))))) ∧ ((((WholeReference.Plan.boundary x) ((Option.none) : (Option (Fin p)))) = (true)) ∧ ((∑ v235 in ((WholeReference.Plan.selected x) : Finset (WholeReference.Operation p)), (if ((WholeReference.Operation.reunion v235) = ((Option.none) : (Option (Fin p)))) then ((1) : (Nat)) else ((0) : (Nat)))) ≥ (1))) ∧ (∀ v256 : ((Option (Fin p)) → (Bool)), (((v256 ((Option.none) : (Option (Fin p)))) = (false)) → (∀ v272 : (Option (Fin p)), (((v256 v272) = (true)) → ((∑ v283 in ((WholeReference.Plan.selected x) : Finset (WholeReference.Operation p)), (if (((v256 (WholeReference.Operation.departure v283)) = (false)) ∧ ((v256 (WholeReference.Operation.reunion v283)) = (true))) then ((1) : (Nat)) else ((0) : (Nat)))) ≥ (if (((WholeReference.Plan.boundary x) v272) = (true)) then ((1) : (Nat)) else ((0) : (Nat)))))))))
  observe := fun d x => x
  value := fun d x => (∑ v322 in ((WholeReference.Plan.selected x) : Finset (WholeReference.Operation p)), (max ((((3600) * (let v330 : ((Option (Fin p)) × (ℝ)) := (List.foldr (fun v337 : (Fin p) => (fun v340 : ((Option (Fin p)) × (ℝ)) => (Prod.mk (Option.some v337) (((WholeReference.Input.distance d) (Option.some v337) (Prod.fst v340)) + (Prod.snd v340))))) (Prod.mk (WholeReference.Operation.reunion v322) ((0) : (ℝ))) (WholeReference.Operation.truck v322)); (((WholeReference.Input.distance d) (WholeReference.Operation.departure v322) (Prod.fst v330)) + (Prod.snd v330)))) / (WholeReference.Input.truckSpeed d)) + ((WholeReference.Input.service d) * (↑(((List.length (WholeReference.Operation.truck v322)) + (if ((WholeReference.Operation.reunion v322) ≠ ((Option.none) : (Option (Fin p)))) then ((1) : (Nat)) else ((0) : (Nat))))) : (ℝ)))) (if ((List.length (WholeReference.Operation.robot v322)) = (0)) then ((0) : (ℝ)) else ((((((3600) * (let v418 : ((Option (Fin p)) × (ℝ)) := (List.foldr (fun v425 : (Fin p) => (fun v428 : ((Option (Fin p)) × (ℝ)) => (Prod.mk (Option.some v425) (((WholeReference.Input.distance d) (Option.some v425) (Prod.fst v428)) + (Prod.snd v428))))) (Prod.mk (WholeReference.Operation.reunion v322) ((0) : (ℝ))) (WholeReference.Operation.robot v322)); (((WholeReference.Input.distance d) (WholeReference.Operation.departure v322) (Prod.fst v418)) + (Prod.snd v418)))) / (WholeReference.Input.robotSpeed d)) + ((WholeReference.Input.service d) * (↑((List.length (WholeReference.Operation.robot v322))) : (ℝ)))) + (WholeReference.Input.loadTime d)) + (WholeReference.Input.unloadTime d)))))
  sense := ModelJudge.Sense.min
end

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Data.List.Nodup
open WholeReference
private theorem lengths177 {p : GParam} (d : GInput p) (a b : Node p) (l : List (Fin p)) :
    (let v := l.foldr (fun j (t : Node p × ℝ) => (some j,d.distance (some j) t.1+t.2)) (b,0)
     d.distance a v.1 + v.2) = distanceAlong d b a l := by
  induction l generalizing a with
  | nil => simp [distanceAlong]
  | cons j rest ih => exact congrArg (fun t => d.distance a (some j) + t) (ih (some j))

theorem cost177 (p : GParam) (d : GInput p) (x : GPlan p) :
    (∀ o ∈ x.selected, (submitted p).feasible d x → allowed d o) ∧
    (gold p).value d x = (submitted p).value d x := by
  constructor
  · intro o ho h
    have a := h.1 o ho
    exact ⟨a.1.1, le_trans a.2.2 (min_le_left _ _)⟩
  · dsimp only [gold,model,submitted]
    apply Finset.sum_congr rfl
    intro o _
    have a := lengths177 d o.departure o.reunion o.truck
    have b := lengths177 d o.departure o.reunion o.robot
    dsimp only at a b
    rw [a,b]
    unfold operationCost
    cases e : o.reunion <;> cases h : o.robot <;> simp [e,h,mul_comm]
theorem forward177 (p : GParam) (d : GInput p) (x : GPlan p) (hx : (submitted p).feasible d x) :
    (gold p).feasible d x ∧
    (gold p).observe d x = (submitted p).observe d x ∧
    (gold p).value d x = (submitted p).value d x := by
  have prev := cost177 p d x
  refine ⟨?_,rfl,prev.2⟩
  obtain ⟨a,b,c,e,f⟩ := hx
  change feasible d x
  refine ⟨?_,?_,?_,?_,?_,?_,e.1⟩
  · intro o ho
    exact ⟨(a o ho).1.1,le_trans (a o ho).2.2 (min_le_left _ _)⟩
  · intro v
    have hit := b v
    simp only [Finset.sum_boole] at hit
    obtain ⟨o,ho⟩ := Finset.card_pos.mp hit
    obtain ⟨hm,g⟩ := Finset.mem_filter.mp ho
    refine ⟨o,hm,?_⟩
    rcases g with h|h|⟨i,hi,eq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i,hi,eq.symm⟩)
  · intro v
    simpa using (c v).2
  · intro v
    simpa using (c v).1.symm
  · intro s hn v hv hu
    have g := f (fun j => decide (j ∈ s)) (by simp [hn]) v (by simp [hv])
    simp [hu] at g
    obtain ⟨o,ho⟩ := Finset.card_pos.mp g
    exact ⟨o,Finset.mem_filter.mp ho⟩
  · have g := e.2
    simp only [Finset.sum_boole] at g
    obtain ⟨o,ho⟩ := Finset.card_pos.mp g
    exact ⟨o,Finset.mem_filter.mp ho⟩

namespace RemovingEndpoints
variable {p : GParam} {d : GInput p}
def internal (o : Operation p) (i : Fin p) : Bool :=
  decide (o.departure ≠ some i ∧ o.reunion ≠ some i)
def norm (o : Operation p) : Operation p :=
  { o with truck := o.truck.filter (internal o), robot := o.robot.filter (internal o) }
def shortcut (x : GPlan p) : GPlan p :=
  {x with selected := x.selected.image norm}

private theorem le_of_sq_le_sq {a b : ℝ} (h : a^2 ≤ b^2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra! bad
  have ht := (mul_le_mul_of_nonneg_left bad.le hb).trans_lt (mul_lt_mul_of_pos_right bad (lt_of_le_of_lt hb bad))
  rw [sq,sq] at h
  exact (not_lt.mpr h) ht

theorem pyth (u v w x y z t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u^2=x^2+y^2) (hv' : v^2=z^2+t^2) (hw : w^2=(x+z)^2+(y+t)^2) :
    w ≤ u+v := by
  have q : (u*v)^2 = (x*z + y*t)^2 + (x*t - y*z)^2 := by
    rw [mul_pow,hu',hv']
    ring
  have h : x*z+y*t ≤ u*v :=
    le_of_sq_le_sq (by rw [q]; exact le_add_of_nonneg_right (sq_nonneg _)) (mul_nonneg hu hv)
  apply le_of_sq_le_sq _ (add_nonneg hu hv)
  rw [hw,add_sq u v,hu',hv']
  linarith only [h]

theorem tri (hd : legal d) (a b c : Node p) : d.distance a c ≤ d.distance a b + d.distance b c := by
  have ok := hd.2.2.2.2.2
  exact pyth _ _ _ _ _ _ _ (ok a b).1 (ok b c).1 (ok a b).2 (ok b c).2
    (by rw [(ok a c).2]; ring)

theorem distNN (hd : legal d) (a b : Node p) (cs : List (Fin p)) : 0 ≤ distanceAlong d b a cs := by
  induction cs generalizing a with
  | nil => exact (hd.2.2.2.2.2 a b).1
  | cons i cs ih => exact add_nonneg (hd.2.2.2.2.2 a (some i)).1 (ih (some i))

theorem omit (hd : legal d) (a b c : Node p) (cs : List (Fin p)) :
    distanceAlong d c a cs ≤ d.distance a b + distanceAlong d c b cs := by
  cases cs with
  | nil => exact tri hd a b c
  | cons j cs =>
    simp only [distanceAlong]
    linarith [tri hd a b (some j)]

theorem shorter (hd : legal d) (a b : Node p) (pred : Fin p → Bool) (cs : List (Fin p)) :
    distanceAlong d b a (cs.filter pred) ≤ distanceAlong d b a cs := by
  induction cs generalizing a with
  | nil => exact le_rfl
  | cons i cs ih =>
    cases h : pred i with
    | false =>
      simp only [List.filter_cons,h,Bool.false_eq_true,if_false,distanceAlong]
      exact le_trans (ih a) (omit hd a (some i) b cs)
    | true =>
      simp only [List.filter_cons,h,if_true,distanceAlong]
      exact add_le_add_left (ih (some i)) _

theorem costLe (hd : legal d) (o : Operation p) :
    operationCost d (norm o) ≤ operationCost d o := by
  have len (l : List (Fin p)) : ((l.filter (internal o)).length : ℝ) ≤ (l.length : ℝ) :=
    Nat.cast_le.mpr (List.length_filter_le _ _)
  have dist (l : List (Fin p)) (v : ℝ) (hv : 0 < v) :
      3600*distanceAlong d o.reunion o.departure (l.filter (internal o)) / v ≤
      3600*distanceAlong d o.reunion o.departure l / v :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (shorter hd _ _ _ _) (by norm_num)) hv.le
  dsimp only [operationCost,norm]
  apply max_le_max
  · exact add_le_add (dist o.truck _ hd.1)
      (mul_le_mul_of_nonneg_left (add_le_add_right (len _) _) hd.2.2.1)
  · by_cases he : o.robot.isEmpty = true
    · have hnil : o.robot = [] := by cases e : o.robot <;> simp_all
      simp [hnil]
    rw [if_neg he]
    split
    · exact add_nonneg (add_nonneg (add_nonneg
        (div_nonneg (mul_nonneg (by norm_num) (distNN hd _ _ _)) hd.2.1.le)
        (mul_nonneg (Nat.cast_nonneg _) hd.2.2.1)) hd.2.2.2.1) hd.2.2.2.2.1
    · exact add_le_add_right (add_le_add_right (add_le_add (dist o.robot _ hd.2.1)
        (mul_le_mul_of_nonneg_right (len _) hd.2.2.1)) _) _




variable {x : GPlan p}
theorem distinct (hx : feasible d x) : Set.InjOn norm (x.selected : Set (Operation p)) := by
  intro o ho q hq eq
  have e := congrArg Operation.departure eq
  change o.departure = q.departure at e
  have l := hx.2.2.1 o.departure
  have l' : (x.selected.filter (fun r => r.departure = o.departure)).card ≤ 1 :=
    le_trans l (by split <;> omega)
  exact Finset.card_le_one_iff.mp l' (Finset.mem_filter.mpr ⟨ho,rfl⟩)
    (Finset.mem_filter.mpr ⟨hq,e.symm⟩)

theorem keep (o : Operation p) (v : Node p) (h : visits o v) : visits (norm o) v := by
  rcases h with h|h|⟨i,hi,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  by_cases a : o.departure = some i
  · exact Or.inl a
  by_cases b : o.reunion = some i
  · exact Or.inr (Or.inl b)
  refine Or.inr (Or.inr ⟨i,?_,rfl⟩)
  dsimp only [norm]
  rw [← List.filter_append]
  exact List.mem_filter.mpr ⟨hi,by simp [internal,a,b]⟩

theorem backward (hx : feasible d x) : (submitted p).feasible d (shortcut x) := by
  have inj := distinct hx
  obtain ⟨al,cov,dep,bal,cut,ret,bd⟩ := hx
  dsimp only [submitted,shortcut]
  refine ⟨?_,?_,?_,⟨bd,?_⟩,?_⟩
  · intro o h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    have orig := al r hr
    have nd := orig.1.filter (internal r)
    rw [List.filter_append] at nd
    have len := nd.length_le_card
    rw [Fintype.card_fin,List.length_append] at len
    refine ⟨⟨nd,?_⟩,Nat.le_trans (Nat.le_add_right _ _) len,
      le_min ((List.length_filter_le _ _).trans orig.2) (Nat.le_trans (Nat.le_add_left _ _) len)⟩
    intro i hi
    dsimp only [norm] at hi
    rw [← List.filter_append] at hi
    simpa only [internal,decide_eq_true_eq,norm] using (List.mem_filter.mp hi).2
  · intro v
    obtain ⟨o,ho,hv⟩ := cov v
    rw [Finset.sum_boole]
    refine Finset.card_pos.mpr ⟨norm o,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ho,?_⟩⟩
    rcases keep o v hv with a | b | ⟨i,hi,e⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr ⟨i,hi,e.symm⟩)
  · intro v
    simp only [Finset.sum_image inj,norm,Finset.sum_boole]
    exact ⟨(bal v).symm,dep v⟩
  · rw [Finset.sum_image inj,Finset.sum_boole]
    obtain ⟨o,ho,h⟩ := ret
    exact Finset.card_pos.mpr ⟨o,Finset.mem_filter.mpr ⟨ho,h⟩⟩
  · intro s hn v hv
    rw [Finset.sum_image inj,Finset.sum_boole]
    split
    · rename_i hb
      let S := Finset.univ.filter (fun i : Node p => s i = true)
      obtain ⟨o,ho,h₁,h₂⟩ := cut S (by simp [S,hn]) v (by simp [S,hv]) hb
      refine Finset.card_pos.mpr ⟨o,Finset.mem_filter.mpr ⟨ho,?_,?_⟩⟩
      · simpa [S,norm] using h₁
      · simpa [S,norm] using h₂
    · exact Nat.zero_le _

theorem dominates (hd : legal d) (hx : feasible d x) :
    (submitted p).value d (shortcut x) ≤ (gold p).value d x := by
  rw [← (cost177 p d (shortcut x)).2]
  dsimp only [gold,model,shortcut]
  rw [Finset.sum_image (distinct hx)]
  exact Finset.sum_le_sum (fun o _ => costLe hd o)
end RemovingEndpoints

/-- Equivalence of the minimization problems. For every cost ceiling,
    a feasible plan under it exists in either model iff it exists in both. -/
theorem effective (p : GParam) (d : GInput p) (hd : (gold p).accepts d) (bound : ℝ) :
    (∃ x, (gold p).feasible d x ∧ (gold p).value d x ≤ bound) ↔
      ∃ x, (submitted p).feasible d x ∧ (submitted p).value d x ≤ bound := by
  constructor
  · rintro ⟨x,h,b⟩
    exact ⟨_,RemovingEndpoints.backward h,(RemovingEndpoints.dominates hd h).trans b⟩
  · rintro ⟨x,h,b⟩
    exact ⟨x,(forward177 p d x h).1,((cost177 p d x).2).trans_le b⟩
end

-- A possibly deleted tour is safely replaceable even at the exact optimum.
noncomputable section
def refMin (p : GParam) (d : GInput p) (x : GPlan p) :=
  (gold p).feasible d x ∧ ∀ z, (gold p).feasible d z → (gold p).value d x ≤ (gold p).value d z
def draftMin (p : GParam) (d : GInput p) (x : GPlan p) :=
  (submitted p).feasible d x ∧ ∀ z, (submitted p).feasible d z →
    (submitted p).value d x ≤ (submitted p).value d z
theorem optimumMap (p : GParam) (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (refMin p d x → draftMin p d (RemovingEndpoints.shortcut x) ∧
      (submitted p).value d (RemovingEndpoints.shortcut x) = (gold p).value d x) ∧
    (draftMin p d x → refMin p d x ∧ (gold p).value d x = (submitted p).value d x) := by
  constructor
  · intro h
    have hs := RemovingEndpoints.backward h.1
    have he := le_antisymm (RemovingEndpoints.dominates hd h.1)
      ((h.2 _ (forward177 p d _ hs).1).trans_eq (cost177 p d _).2)
    refine ⟨⟨hs,?_⟩, he⟩
    intro z hz
    rw [he,←(cost177 p d z).2]
    exact h.2 z (forward177 p d z hz).1
  · intro h
    refine ⟨⟨(forward177 p d x h.1).1,?_⟩,(cost177 p d x).2⟩
    intro z hz
    rw [(cost177 p d x).2]
    exact (h.2 _ (RemovingEndpoints.backward hz)).trans (RemovingEndpoints.dominates hd hz)
#print axioms optimumMap
#print axioms effective
end

namespace ArbitraryCoordinates
open WholeReference RemovingEndpoints
open scoped BigOperators
noncomputable section
variable {p : GParam} {d : GInput p}
def euclid {n : ℕ} (q : Node p → Fin n → ℝ) (s : Finset (Fin n)) (a b : Node p) :=
  Real.sqrt (∑ i ∈ s, (q a i-q b i)^2)
theorem coords {n : ℕ} (q : Node p → Fin n → ℝ) (s : Finset (Fin n)) (a b c : Node p) :
    euclid q s a c ≤ euclid q s a b + euclid q s b c := by
  have step (u v : Node p) (i : Fin n) (S : Finset (Fin n)) (h : i ∉ S) :
      (euclid q (insert i S) u v)^2=(euclid q S u v)^2+(q u i-q v i)^2 := by
    unfold euclid
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_insert h,add_comm]
  induction s using Finset.induction_on with
  | empty => simp [euclid]
  | @insert i s hi ih =>
    have h := pyth (euclid q (insert i s) a b) (euclid q (insert i s) b c)
      (Real.sqrt ((euclid q s a b+euclid q s b c)^2+(q a i-q b i+(q b i-q c i))^2))
      (euclid q s a b) (q a i-q b i) (euclid q s b c) (q b i-q c i)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (step a b i s hi) (step b c i s hi)
      (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    apply le_trans _ h
    apply Real.le_sqrt_of_sq_le
    rw [step a c i s hi,show q a i-q b i+(q b i-q c i)=q a i-q c i by ring]
    have h0 : 0 ≤ euclid q s a c := Real.sqrt_nonneg _
    rw [sq,sq (euclid q s a b + euclid q s b c)]
    exact add_le_add_right (mul_self_le_mul_self h0 ih) _
def geometric (D : GInput p) := 0<D.truckSpeed ∧ 0<D.robotSpeed ∧ 0≤D.service ∧
  0≤D.loadTime ∧ 0≤D.unloadTime ∧ ∀ a b, 0≤D.distance a b ∧
    ∀ c, D.distance a c ≤ D.distance a b + D.distance b c
theorem tri (hd : geometric d) (a b c : Node p) : d.distance a c ≤ d.distance a b + d.distance b c :=
  (hd.2.2.2.2.2 a b).2 c
theorem distNN (hd : geometric d) (a b : Node p) (cs : List (Fin p)) : 0 ≤ distanceAlong d b a cs := by
  induction cs generalizing a with
  | nil => exact (hd.2.2.2.2.2 a b).1
  | cons i cs ih => exact add_nonneg (hd.2.2.2.2.2 a (some i)).1 (ih (some i))

theorem omit (hd : geometric d) (a b c : Node p) (cs : List (Fin p)) :
    distanceAlong d c a cs ≤ d.distance a b + distanceAlong d c b cs := by
  cases cs with
  | nil => exact tri hd a b c
  | cons j cs =>
    simp only [distanceAlong]
    linarith [tri hd a b (some j)]

theorem shorter (hd : geometric d) (a b : Node p) (pred : Fin p → Bool) (cs : List (Fin p)) :
    distanceAlong d b a (cs.filter pred) ≤ distanceAlong d b a cs := by
  induction cs generalizing a with
  | nil => exact le_rfl
  | cons i cs ih =>
    cases h : pred i with
    | false =>
      simp only [List.filter_cons,h,Bool.false_eq_true,if_false,distanceAlong]
      exact le_trans (ih a) (omit hd a (some i) b cs)
    | true =>
      simp only [List.filter_cons,h,if_true,distanceAlong]
      exact add_le_add_left (ih (some i)) _

theorem costLe (hd : geometric d) (o : Operation p) :
    operationCost d (RemovingEndpoints.norm o) ≤ operationCost d o := by
  have len (l : List (Fin p)) : ((l.filter (internal o)).length : ℝ) ≤ (l.length : ℝ) :=
    Nat.cast_le.mpr (List.length_filter_le _ _)
  have dist (l : List (Fin p)) (v : ℝ) (hv : 0 < v) :
      3600*distanceAlong d o.reunion o.departure (l.filter (internal o)) / v ≤
      3600*distanceAlong d o.reunion o.departure l / v :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (shorter hd _ _ _ _) (by norm_num)) hv.le
  dsimp only [operationCost,RemovingEndpoints.norm]
  apply max_le_max
  · exact add_le_add (dist o.truck _ hd.1)
      (mul_le_mul_of_nonneg_left (add_le_add_right (len _) _) hd.2.2.1)
  · by_cases he : o.robot.isEmpty = true
    · have hnil : o.robot = [] := by cases e : o.robot <;> simp_all
      simp [hnil]
    rw [if_neg he]
    split
    · exact add_nonneg (add_nonneg (add_nonneg
        (div_nonneg (mul_nonneg (by norm_num) (distNN hd _ _ _)) hd.2.1.le)
        (mul_nonneg (Nat.cast_nonneg _) hd.2.2.1)) hd.2.2.2.1) hd.2.2.2.2.1
    · exact add_le_add_right (add_le_add_right (add_le_add (dist o.robot _ hd.2.1)
        (mul_le_mul_of_nonneg_right (len _) hd.2.2.1)) _) _




variable {x : GPlan p}
theorem dominates (hd : geometric d) (hx : feasible d x) :
    (submitted p).value d (shortcut x) ≤ (gold p).value d x := by
  rw [← (cost177 p d (shortcut x)).2]
  dsimp only [gold,model,shortcut]
  rw [Finset.sum_image (distinct hx)]
  exact Finset.sum_le_sum (fun o _ => costLe hd o)

theorem allDimensions {n : ℕ} (q : Node p → Fin n → ℝ) (h : ∀ i j, d.distance i j=euclid q Finset.univ i j)
    (ht : 0<d.truckSpeed) (hr : 0<d.robotSpeed) (hs : 0≤d.service) (hl : 0≤d.loadTime)
    (hu : 0≤d.unloadTime) (B : ℝ) :
    (∃ x, (gold p).feasible d x ∧ (gold p).value d x ≤ B) ↔
      ∃ x, (submitted p).feasible d x ∧ (submitted p).value d x ≤ B := by
  have hd : geometric d := by
    refine ⟨ht,hr,hs,hl,hu,fun a b => ?_⟩
    simp only [h]
    exact ⟨Real.sqrt_nonneg _,coords q _ a b⟩
  constructor
  · rintro ⟨x,f,hx⟩
    exact ⟨_,RemovingEndpoints.backward f,(dominates hd f).trans hx⟩
  · rintro ⟨x,f,hx⟩
    exact ⟨x,(forward177 p d x f).1,((cost177 p d x).2).trans_le hx⟩
#print axioms allDimensions
end
end ArbitraryCoordinates

namespace ArbitraryCoordinates
open WholeReference RemovingEndpoints
open scoped BigOperators
noncomputable section
variable {p : GParam} {d : GInput p}

-- Exact optimal plans in arbitrary ambient dimension. The old optimumMap
-- used a two-dimensional input validator; no such restriction is needed.
theorem carryOptimal {n : ℕ} (q : Node p → Fin n → ℝ)
    (h : ∀ i j, d.distance i j=euclid q Finset.univ i j)
    (ht : 0<d.truckSpeed) (hr : 0<d.robotSpeed) (hs : 0≤d.service) (hl : 0≤d.loadTime)
    (hu : 0≤d.unloadTime) (x : GPlan p) :
    (refMin p d x → draftMin p d (shortcut x) ∧
      (submitted p).value d (shortcut x) = (gold p).value d x) ∧
    (draftMin p d x → refMin p d x ∧ (gold p).value d x = (submitted p).value d x) := by
  have hd : geometric d := by
    refine ⟨ht,hr,hs,hl,hu,fun a b => ?_⟩
    simp only [h]
    exact ⟨Real.sqrt_nonneg _,coords q _ a b⟩
  constructor
  · intro hx
    have H := backward hx.1
    have he := le_antisymm (ArbitraryCoordinates.dominates hd hx.1)
      ((hx.2 _ (forward177 p d _ H).1).trans_eq (cost177 p d _).2)
    refine ⟨⟨H,?_⟩, he⟩
    intro z hz
    rw [he,←(cost177 p d z).2]
    exact hx.2 z (forward177 p d z hz).1
  · intro hx
    refine ⟨⟨(forward177 p d x hx.1).1,?_⟩,(cost177 p d x).2⟩
    intro z hz
    rw [(cost177 p d x).2]
    exact (hx.2 _ (backward hz)).trans (ArbitraryCoordinates.dominates hd hz)

theorem optimumGraph {n : ℕ} (q : Node p → Fin n → ℝ)
    (h : ∀ i j, d.distance i j=euclid q Finset.univ i j)
    (ht : 0<d.truckSpeed) (hr : 0<d.robotSpeed) (hs : 0≤d.service) (hl : 0≤d.loadTime)
    (hu : 0≤d.unloadTime) (v : ℝ) :
    (∃ x, refMin p d x ∧ (gold p).value d x = v) ↔
    (∃ x, draftMin p d x ∧ (submitted p).value d x = v) := by
  constructor
  · rintro ⟨x,hx,ev⟩
    obtain ⟨hz,hv⟩ := (carryOptimal q h ht hr hs hl hu x).1 hx
    exact ⟨_,hz,hv.trans ev⟩
  · rintro ⟨x,hx,ev⟩
    obtain ⟨hz,hv⟩ := (carryOptimal q h ht hr hs hl hu x).2 hx
    exact ⟨_,hz,hv.trans ev⟩

#print axioms carryOptimal
#print axioms optimumGraph
end
end ArbitraryCoordinates
