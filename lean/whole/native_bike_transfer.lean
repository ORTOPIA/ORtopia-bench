import WholeReference
import NativeTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Archimedean
open scoped BigOperators Classical
open WholeReference
namespace NativeBike
noncomputable section
def selectedSum {p} (S : Arc p → Prop) (f : Arc p → ℝ) : ℝ := by
  classical
  exact ∑ e, if S e then f e else 0

def internal {p} (f : Arc p → ℝ) (s : Finset (N p)) : ℝ :=
  selectedSum (fun e => e.val.1∈s ∧ e.val.2∈s) f

theorem twoArcs {p} (f : Arc p → ℝ) (u v : N p) (h : u ≠ v) :
    internal f {u,v} = f ⟨(u,v),h⟩ + f ⟨(v,u),h.symm⟩ := by
  classical
  let uv : Arc p := ⟨(u,v),h⟩
  let vu : Arc p := ⟨(v,u),h.symm⟩
  have cells (e : Arc p) :
     (if e.val.1∈({u,v}:Finset (N p)) ∧ e.val.2∈({u,v}:Finset (N p)) then f e else 0) =
      (if e=uv then f uv else 0) + (if e=vu then f vu else 0) := by
    by_cases a : e=uv
    · subst e; simp [uv,vu,h,h.symm]
    by_cases b : e=vu
    · subst e; simp [uv,vu,h,h.symm]
    have no : ¬(e.val.1∈({u,v}:Finset (N p)) ∧ e.val.2∈({u,v}:Finset (N p))) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro ⟨hu|hv,ht|hw⟩
      · exact e.property (hu.trans ht.symm)
      · exact a (Subtype.ext (Prod.ext hu hw))
      · exact b (Subtype.ext (Prod.ext hv ht))
      · exact e.property (hv.trans hw.symm)
    rw [if_neg no,if_neg a,if_neg b,add_zero]
  unfold internal selectedSum
  trans ∑ e : Arc p, ((if e=uv then f uv else 0) + (if e=vu then f vu else 0))
  · apply Finset.sum_congr rfl
    intro e _
    convert cells e using 1
    split_ifs <;> rfl
  · simp [Finset.sum_add_distrib,uv,vu]

def cut {p} (f : Arc p → ℝ) (n : Nat) : Prop :=
  ∀ s : Finset (N p), 0 ∉ s → n ≤ s.card → internal f s ≤ (s.card:ℝ)-1

def opposite {p} (f : Arc p → ℝ) : Prop :=
  ∀ e : Arc p, e.val.1 ≠ 0 → e.val.2 ≠ 0 → f e + f ⟨(e.val.2,e.val.1),e.property.symm⟩ ≤ 1

theorem twoCutIff {p} (f : Arc p → ℝ) (rev : opposite f) : cut f 2 ↔ cut f 3 := by
  constructor
  · intro all s node hn; exact all s node (by omega)
  · intro large s node hn
    by_cases h : 3 ≤ s.card
    · exact large s node h
    have size2 : s.card=2 := by omega
    obtain ⟨u,v,ne,rfl⟩ := Finset.card_eq_two.mp size2
    rw [twoArcs f u v ne,size2]
    have u0 : u ≠ 0 := by intro e; apply node; simp [e]
    have v0 : v ≠ 0 := by intro e; apply node; simp [e]
    convert rev ⟨(u,v),ne⟩ u0 v0 using 1
    norm_num
theorem subsetEnumeration {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (r : κ → Finset ι) (distinct : Function.Injective r) (count : Fintype.card κ = 2^Fintype.card ι) :
    Function.Surjective r := by
  classical
  have eq : Finset.univ.image r = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ distinct]
    simp [count,Fintype.card_finset]
  intro s
  have mem : s ∈ Finset.univ.image r := by rw [eq]; simp
  obtain ⟨i,_,h⟩ := Finset.mem_image.mp mem
  exact ⟨i,h⟩

theorem denseSum {p} (g : N p × N p → ℝ) :
    (∑ a : Arc p, g a.val) = ∑ i : N p, ∑ j : N p, if i ≠ j then g (i,j) else 0 := by
  classical
  let valid (v : N p × N p) := v.1 ≠ v.2
  calc
    _ = ∑ x ∈ Finset.univ.filter valid, g x := by
      apply Eq.symm
      apply Finset.sum_subtype
      intro x; simp [valid]
    _ = ∑ x : N p × N p, if valid x then g x else 0 := Finset.sum_filter _ _
    _ = _ := Fintype.sum_prod_type

def intCeil (z : ℝ) : Int := Classical.epsilon (fun i : Int => (i:ℝ)-1 < z ∧ z≤ i)
theorem floorAux (z : ℝ) (h : 0≤z) : ∃! k : Nat, (k:ℝ)-1 < z ∧ z≤k := by
  have h0 := Int.ceil_nonneg h
  have hi := Int.ceil_lt_add_one z
  have hl := Int.le_ceil z
  refine ⟨(⌈z⌉ : ℤ).toNat,?_,?_⟩
  · have eq : (((⌈z⌉ : ℤ).toNat:Nat):ℝ) = ((⌈z⌉ : ℤ):ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
    dsimp only
    rw [eq]; exact ⟨by linarith,hl⟩
  · intro m hm
    have e : ⌈z⌉ = (m:ℤ) := by
      apply le_antisymm
      · apply Int.ceil_le.mpr; exact_mod_cast hm.2
      · by_contra! no
        have hle : (⌈z⌉:ℤ) ≤ (m:ℤ)-1 := by omega
        have hre : ((⌈z⌉:ℤ):ℝ) ≤ (m:ℝ)-1 := by exact_mod_cast hle
        linarith [hm.1]
    simp [e]

theorem ceilAgrees (z : ℝ) : intCeil z = ⌈z⌉ := by
  have hx : (↑⌈z⌉ : ℝ)-1 < z ∧ z≤ ⌈z⌉ := ⟨by linarith [Int.ceil_lt_add_one z],Int.le_ceil z⟩
  have e : ∃ i : Int, (i:ℝ)-1 < z ∧ z≤i := ⟨_,hx⟩
  have prop : (intCeil z:ℝ)-1 < z ∧ z ≤ intCeil z := Classical.epsilon_spec e
  apply le_antisymm
  · by_contra! no
    have hi : (⌈z⌉:ℤ) ≤ intCeil z-1 := by omega
    have hr : ((⌈z⌉:ℤ):ℝ) ≤ (intCeil z:ℝ)-1 := by exact_mod_cast hi
    linarith [prop.1,hx.2]
  · exact Int.ceil_le.mpr prop.2

def minimum {p} (d : Input p) : ℝ :=
  Classical.epsilon (fun v => (∃ a, d.distanceCost a = v) ∧ ∀ a, v ≤ d.distanceCost a)

theorem minAvailable {p} (d : Input p) (stations : 0<p.stations) :
    (∃ a, d.distanceCost a=minimum d) ∧ ∀ a, minimum d ≤ d.distanceCost a := by
  classical
  let i : J p := ⟨0,stations⟩
  let a : Arc p := ⟨(0,i.succ),Fin.succ_ne_zero i |>.symm⟩
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image (Finset.univ : Finset (Arc p)) d.distanceCost ⟨a,Finset.mem_univ _⟩
  have ex : ∃ v : ℝ, (∃ a, d.distanceCost a = v) ∧ ∀ a, v ≤ d.distanceCost a := ⟨_,⟨m,rfl⟩,fun b=>hm b (Finset.mem_univ _)⟩
  exact Classical.epsilon_spec ex

theorem minUnique {p} (d : Input p) (stations : 0<p.stations) (v : ℝ)
    (attain : ∃ a, d.distanceCost a=v) (le : ∀ a, v ≤ d.distanceCost a) : v=minimum d := by
  obtain ⟨⟨m,em⟩,low⟩:=minAvailable d stations
  obtain ⟨a,rfl⟩ := attain
  exact le_antisymm (em ▸ le m) (low a)

noncomputable def depotEquiv {ι : Type} [DecidableEq ι] (d : ι) : ι ≃ Option {x : ι // x ≠ d} where
  toFun x := if h : x = d then none else some ⟨x,h⟩
  invFun x := x.elim d Subtype.val
  left_inv x := by by_cases h : x=d <;> simp [h]
  right_inv x := by cases x with
    | none => simp
    | some x => simp [x.property]

def num (b : Bool) : ℝ := if b then 1 else 0

def padded {α : Type} [DecidableEq α] (f : {e : α × α // e.1 ≠ e.2} → ℝ) (i j : α) : ℝ :=
  if h : i ≠ j then f ⟨(i,j),h⟩ else 0

theorem paddingRoundTrip {α : Type} [DecidableEq α] (a : α → α → ℝ) (diag : ∀ i, a i i = 0) :
    padded (fun e => a e.val.1 e.val.2) = a := by
  funext i j
  by_cases h : i=j
  · subst j; simp [padded,diag]
  · simp [padded,h]

theorem paddingOffDiagonal {α : Type} [DecidableEq α] (f : {e : α × α // e.1 ≠ e.2} → ℝ)
    (e : {a : α × α // a.1 ≠ a.2}) : padded f e.val.1 e.val.2 = f e := by simp [padded,e.property]

theorem binaryRoundTrip (z : ℝ) (h : z=0 ∨ z=1) : num (decide (z=1)) = z := by
  rcases h with rfl|rfl <;> norm_num [num]

theorem oneDepot {ι : Type} [Fintype ι] (depot : ι → Bool) :
    (∑ i, if depot i = true then (1:ℕ) else 0) = 1 ↔ ∃! i, depot i = true := by
  classical
  have card : (∑ i, if depot i = true then (1:ℕ) else 0) = (Finset.univ.filter (fun i => depot i=true)).card := by
    exact (Finset.card_filter _ Finset.univ).symm
  rw [card,Finset.card_eq_one]
  constructor
  · rintro ⟨i,h⟩
    have iffmem (j : ι) : depot j=true ↔ j=i := by
      have := Finset.ext_iff.mp h j
      simpa using this
    exact ⟨i,(iffmem i).mpr rfl,fun j hj=>(iffmem j).mp hj⟩
  · rintro ⟨i,hi,uniq⟩
    exact ⟨i,by ext j; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]; exact ⟨uniq j,fun h=>h ▸ hi⟩⟩

def rows {p} (d : Input p) (x : Plan p) : Prop :=
  (∀ j : J p, selectedSum (fun a : Arc p => a.val.2 = j.succ) (fun a => num (x.selected a)) = 1 ∧
     selectedSum (fun a : Arc p => a.val.1 = j.succ) (fun a => num (x.selected a)) = 1) ∧
  cut (fun a=>num (x.selected a)) 2 ∧ opposite (fun a=>num (x.selected a)) ∧
  (∀ s a, 0 ≤ x.loadOn s a ∧ x.loadOn s a ≤ d.capacity * num (x.selected a)) ∧
  (∀ s (j : J p), let slack : ℝ := (⌈d.tolerance * d.docks j⌉ : ℤ)
      selectedSum (fun a : Arc p=>a.val.1=j.succ) (x.loadOn s) -
      selectedSum (fun a : Arc p=>a.val.2=j.succ) (x.loadOn s) =
        d.netOut s j + x.increase s j - x.decrease s j ∧
      0 ≤ x.increase s j ∧ x.increase s j ≤ min slack (d.current j : ℝ) ∧
      0 ≤ x.decrease s j ∧ x.decrease s j ≤ min slack ((d.docks j : ℝ) - d.current j))

theorem rowIff {p} (d : Input p) (x : Plan p) : rows d x ↔ (model p).feasible d x := by
  constructor
  · rintro ⟨dept,cuts,reverse,load,flow⟩
    refine ⟨dept,(twoCutIff _ reverse).mp cuts,reverse,load,?_⟩
    intro s j
    have h:=flow s j
    rw [← ceilAgrees] at h
    exact h
  · rintro ⟨dept,cuts,reverse,load,flow⟩
    refine ⟨dept,(twoCutIff _ reverse).mpr cuts,reverse,load,?_⟩
    intro s j
    dsimp only
    rw [← ceilAgrees]
    exact flow s j

def value {p} (d : Input p) (x : Plan p) : ℝ :=
    (∑ a, d.distanceCost a * num (x.selected a)) + d.penalty * minimum d *
    (∑ s, d.probability s * ∑ j, (x.increase s j + x.decrease s j))

def accepted {p} (d : Input p) : Prop :=
  (∃ o t : N p, o ≠ t) ∧ (∀ j, d.current j ≤ d.docks j) ∧ 0≤d.capacity ∧
   0≤d.tolerance ∧ 0<d.penalty ∧ (∀ s, 0≤d.probability s) ∧ (∑ s, d.probability s)=1

theorem inputIff {p} (d : Input p) : (model p).accepts d ↔ accepted d := by
  constructor
  · rintro ⟨n,h⟩
    let j : J p := ⟨0,n⟩
    exact ⟨⟨0,j.succ,(Fin.succ_ne_zero j).symm⟩,h⟩
  · rintro ⟨⟨o,t,diff⟩,h⟩
    refine ⟨?_,h⟩
    by_contra! no
    have ho := o.isLt
    have ht := t.isLt
    change _ < p.stations+1 at ho ht
    exact diff (Fin.ext (by omega))

def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := accepted
  feasible := rows
  observe := fun _ x=>x
  value := value
  sense := .min

theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ x=>x) (fun _ x=>x) rfl
  · exact inputIff
  · intro d _ x h; exact ⟨(rowIff d x).mpr h,rfl,rfl⟩
  · intro d _ x h; exact ⟨(rowIff d x).mp h,rfl,rfl⟩
#print axioms wholeCertificate
#print axioms twoCutIff
#print axioms subsetEnumeration
#print axioms floorAux
#print axioms denseSum
#print axioms minUnique
#print axioms depotEquiv
#print axioms oneDepot
#print axioms paddingRoundTrip
#print axioms paddingOffDiagonal
#print axioms binaryRoundTrip

end
end NativeBike
