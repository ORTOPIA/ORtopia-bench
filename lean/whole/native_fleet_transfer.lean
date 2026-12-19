import WholeReference
import NativeTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open scoped BigOperators Classical
open WholeReference
namespace NativeFleet
noncomputable section
variable {n : Nat}

-- A depot has a departure column and a return column. The depot-depot cell
-- is absent in the native arrays and has value zero on every legal route.
structure Columns (n : Nat) (a : Type) where
  out : Fin n → a
  back : Fin n → a
  arc : Fin n → Fin n → a

def join {a : Type} (zero : a) (c : Columns n a) : Arcs n a
  | none, none => zero
  | none, some i => c.out i
  | some i, none => c.back i
  | some i, some j => c.arc i j

def columns {a : Type} (f : Arcs n a) : Columns n a :=
  ⟨fun i=>f none (some i),fun i=>f (some i) none,fun i j=>f (some i) (some j)⟩

theorem joinColumns {a} (f : Arcs n a) (zero : a) (h : f none none = zero) :
    join zero (columns f) = f := by
  funext i j; cases i <;> cases j <;> first | rfl | exact h.symm

theorem columnsJoin {a} (c : Columns n a) (zero : a) : columns (join zero c) = c := by
  cases c; rfl

theorem sumNodes (g : Node n → ℝ) : (∑ j, g j) = g none + ∑ j, g (some j) := by
  exact Fintype.sum_option g

def bound (cap : ℝ) (b : Bool) (v : ℝ) := 0 ≤ v ∧ v ≤ cap * bit b

def splitRules (f : Fleet n) (cap : ℝ) (drop : Fin n → ℝ) : Prop :=
  f.used none none = false ∧ f.load none none = 0 ∧
  (∀ i, f.used (some i) (some i)=false ∧ f.load (some i) (some i)=0) ∧
  (∀ i, bit (f.used (some i) none) + ∑ j, bit (f.used (some i) (some j)) = bit (f.visit i)) ∧
  (∀ i, bit (f.used none (some i)) + ∑ j, bit (f.used (some j) (some i)) = bit (f.visit i)) ∧
  (∑ i, bit (f.used none (some i))) = (∑ i, bit (f.used (some i) none)) ∧
  (∀ i, (f.load none (some i) + ∑ j, f.load (some j) (some i)) -
       (f.load (some i) none + ∑ j, f.load (some i) (some j)) = drop i) ∧
  (∑ i, f.load (some i) none) - (∑ i, f.load none (some i)) = 0 - (∑ i, drop i) ∧
  (∀ i, bound cap (f.used none (some i)) (f.load none (some i)) ∧
        bound cap (f.used (some i) none) (f.load (some i) none) ∧
        ∀ j, bound cap (f.used (some i) (some j)) (f.load (some i) (some j))) ∧
  (∀ i, f.load (some i) none = 0)

theorem fleetIff (f : Fleet n) (cap : ℝ) (drop : Fin n → ℝ) :
    splitRules f cap drop ↔ fleetOk f cap drop := by
  constructor
  · rintro ⟨home,homeLoad,diag,outs,ins,atDepot,node,origin,bounds,ret⟩
    refine ⟨?_,?_,atDepot,?_,?_,?_,ret⟩
    · intro i; cases i with
      | none => exact ⟨home,homeLoad⟩
      | some a => exact diag a
    · intro i; rw [sumNodes,sumNodes]; exact ⟨outs i,ins i⟩
    · intro i; rw [Finset.sum_sub_distrib,sumNodes,sumNodes]; exact node i
    · simpa only [Finset.sum_sub_distrib,zero_sub] using origin
    · intro i j h; cases i with
      | none => cases j with
        | none => exact False.elim (h rfl)
        | some j => exact (bounds j).1
      | some i => cases j with
        | none => exact (bounds i).2.1
        | some j => exact (bounds i).2.2 j
  · rintro ⟨diag,degree,depot,node,origin,bounds,ret⟩
    refine ⟨(diag none).1,(diag none).2,fun i=>diag (some i),?_,?_,depot,?_,?_,?_,ret⟩
    · intro i; have h := (degree i).1; rwa [sumNodes] at h
    · intro i; have h := (degree i).2; rwa [sumNodes] at h
    · intro i; have h := node i; rwa [Finset.sum_sub_distrib,sumNodes,sumNodes] at h
    · simpa only [Finset.sum_sub_distrib,zero_sub] using origin
    · intro i
      refine ⟨bounds none (some i) (by simp),bounds (some i) none (by simp),?_⟩
      intro j
      by_cases h : i=j
      · subst j; simp [bound,(diag (some i)).1,(diag (some i)).2,bit]
      · exact bounds (some i) (some j) (by simpa using h)

def edgeCost (f : Fleet n) (c : Arcs n ℝ) :=
  ∑ i, ((c none (some i)*bit (f.used none (some i)) +
         c (some i) none*bit (f.used (some i) none)) +
         ∑ j, if i=j then 0 else c (some i) (some j)*bit (f.used (some i) (some j)))

theorem costIff (f : Fleet n) (c : Arcs n ℝ) (diag : ∀ i, f.used i i = false) :
    fleetCost f c = edgeCost f c := by
  classical
  have clean (i j : Fin n) :
      (if i=j then 0 else c (some i) (some j)*bit (f.used (some i) (some j))) =
      c (some i) (some j)*bit (f.used (some i) (some j)) := by
    by_cases h : i=j
    · subst j; simp [diag,bit]
    · simp [h]
  have bf : bit false = 0 := rfl
  unfold fleetCost edgeCost
  simp only [clean]
  rw [sumNodes,sumNodes]
  simp only [diag,bf, mul_zero,zero_add,Finset.sum_add_distrib]
  simp_rw [sumNodes (fun _ => _)]
  simp only [Finset.sum_add_distrib,add_assoc]

theorem flagDomain (v : ℝ) : (v=0 ∨ v=1) ↔ ∃! b : Bool, bit b=v := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false,rfl,by intro b h; cases b <;> norm_num [bit] at *⟩
    · exact ⟨true,rfl,by intro b h; cases b <;> norm_num [bit] at *⟩
  · rintro ⟨b,eq,_⟩; cases b <;> simp [bit] at eq <;> simp [←eq]

theorem pickupColumns (flag : Node n → Bool) :
    ((if flag none then 1 else 0) + ∑ i : Fin n, (if flag (some i) then 1 else 0) = (1:Nat)) ↔
    ∃! pick : Node n, flag pick = true := by
  classical
  let s := Finset.univ.filter (fun k : Node n => flag k = true)
  have count : s.card = (if flag none then 1 else 0) + ∑ i : Fin n, (if flag (some i) then 1 else 0) := by
    change (Finset.univ.filter _).card = _
    rw [Finset.card_filter]
    exact Fintype.sum_option _
  rw [←count,Finset.card_eq_one]
  constructor
  · rintro ⟨j,eq⟩
    have mem (i : Node n) : flag i = true ↔ i=j := by
      change _ ↔ _
      have h : i ∈ s ↔ i ∈ ({j}:Finset (Node n)) := by rw [eq]
      simpa [s] using h
    exact ⟨j,(mem j).mpr rfl,fun i hi => (mem i).mp hi⟩
  · rintro ⟨j,h,only⟩
    refine ⟨j,?_⟩
    ext i
    simpa [s] using (show flag i=true ↔ i=j from ⟨fun v=>only i v,fun e=>e ▸ h⟩)

def physical {p : Parameter} (d : Input p) : Prop :=
  0 ≤ d.professionalCapacity ∧ 0 ≤ d.supplyCapacity ∧
  (∀ l, 0 ≤ d.localCapacity l) ∧ ∀ l, 0 ≤ d.storage l

structure Numeric (p : Parameter) where
  plan : Plan p
  replenishment : Fin p.lockers → ℝ

def rawRows {p} (d : Input p) (y : Numeric p) : Prop :=
  let x := y.plan
  (∀ c k, x.occasional c k = true → d.willing c k = true) ∧
  (∀ c, bit (x.professional.visit c) + (∑ k, bit (x.occasional c k)) +
    (∑ l, bit ((x.localFleet l).visit c)) = 1) ∧
  (∀ k, (∑ c, bit (x.occasional c k)) ≤ 1) ∧
  (∀ l, y.replenishment l = loadDemand d x l) ∧
  (∀ l, y.replenishment l ≤ d.storage l * bit (x.supply.visit l)) ∧
  splitRules x.professional d.professionalCapacity (fun c=>d.homeDemand c*bit (x.professional.visit c)) ∧
  splitRules x.supply d.supplyCapacity y.replenishment ∧
  ∀ l, splitRules (x.localFleet l) (d.localCapacity l) (fun c=>d.homeDemand c*bit ((x.localFleet l).visit c))

def withDemand {p} (d : Input p) (x : Plan p) : Numeric p := ⟨x,loadDemand d x⟩
theorem rowsIff {p} (d : Input p) (y : Numeric p) :
    rawRows d y ↔ feasible d y.plan ∧ y.replenishment=loadDemand d y.plan := by
  constructor
  · rintro ⟨a,b,c,e,f,g,h,i⟩
    have he : y.replenishment = loadDemand d y.plan := funext e
    exact ⟨⟨a,b,c,fun l=>(e l) ▸ f l,(fleetIff ..).mp g,
      (by rw [←he]; exact (fleetIff ..).mp h),fun l=>(fleetIff ..).mp (i l)⟩,he⟩
  · rintro ⟨⟨a,b,c,f,g,h,i⟩,he⟩
    exact ⟨a,b,c,fun l=>congrFun he l,fun l=> (congrFun he l).symm ▸ f l,
      (fleetIff ..).mpr g,(by rw [he]; exact (fleetIff ..).mpr h),fun l=>(fleetIff ..).mpr (i l)⟩

def rawCost {p} (d : Input p) (y : Numeric p) : ℝ :=
  let x:=y.plan
  edgeCost x.supply d.supplyCost + edgeCost x.professional d.professionalCost +
  (∑ l, edgeCost (x.localFleet l) (d.localCost l)) +
  (∑ c, ∑ k, d.compensation c k * bit (x.occasional c k))

theorem priceIff {p} (d : Input p) (y : Numeric p) (h : feasible d y.plan) :
    (model p).value d y.plan = rawCost d y := by
  obtain ⟨_,_,_,_,pro,sup,loc⟩:=h
  change fleetCost _ _ + fleetCost _ _ + (∑ l, fleetCost _ _) + _ = _
  unfold rawCost
  rw [costIff _ _ (fun j => (sup.1 j).1),costIff _ _ (fun j => (pro.1 j).1)]
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  exact costIff _ _ (fun j=>((loc l).1 j).1)

def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Numeric p
  accepts := fun d => legal d ∧ physical d
  feasible := rawRows
  observe := fun _ => Numeric.plan
  value := rawCost
  sense := .min

def referenceOnCapacities (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  {model p with accepts := fun d => legal d ∧ physical d}

theorem physicalEquivalent (p : Parameter) : ModelJudge.Equivalent (referenceOnCapacities p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (referenceOnCapacities p) (candidate p) withDemand (fun _ => Numeric.plan) rfl
  · intro d; rfl
  · intro d _ x hx
    exact ⟨(rowsIff d _).mpr ⟨hx,rfl⟩,rfl,(priceIff d (withDemand d x) hx).symm⟩
  · intro d _ y hy; have hx := ((rowsIff d y).mp hy).1
    exact ⟨hx,rfl,priceIff d y hx⟩

private abbrev param : Parameter := ⟨1,1,1⟩
private def input : Input param where
  homeDemand := fun _=>1
  collectDemand := fun _=>1
  pickup := fun _=>none
  willing := fun _ _=>false
  compensation := fun _ _=>0
  storage := fun _=>10
  professionalCapacity := -1
  supplyCapacity := 10
  localCapacity := fun _=>10
  professionalCost := fun _ _=>1
  supplyCost := fun _ _=>1
  localCost := fun _ _ _=>1

theorem domainDifference : (model param).accepts input ∧ ¬(candidate param).accepts input := by
  constructor
  · simp [model,legal,input]
  · intro h
    have bad:=h.2.1
    norm_num [input] at bad

#print axioms physicalEquivalent
#print axioms domainDifference
#print axioms pickupColumns
#print axioms joinColumns
#print axioms columnsJoin
#print axioms flagDomain
end
end NativeFleet