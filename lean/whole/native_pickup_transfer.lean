import WholeReference
import NativeTransfer
import NativeSubsets
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
open scoped BigOperators Classical
open WholeReference
namespace NativePickup
noncomputable section

def client {p} (i : Node p) : Prop := 2 ≤ i.val
def groups (p : Parameter) := Finset (Node p) → Prop
structure Table {p : Parameter} (t : groups p) : Prop where
  valid : ∀ s, t s → (∀ i ∈ s, client i) ∧ 1 < s.card
  pairs : ∀ i j, client i → client j → i ≠ j → t {i,j}
  extend : ∀ s i, t s → client i → i ∉ s → t (insert i s)

def canonical (p : Parameter) : groups p := fun s=>(∀ i ∈ s, client i) ∧ 1 < s.card

theorem tableExists (p : Parameter) : Table (canonical p) := by
  refine ⟨fun _ g=>g,?_,?_⟩
  · intro i j ci cj ij
    exact ⟨by intro v hv; simp only [Finset.mem_insert,Finset.mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption,by simp [ij]⟩
  · rintro s i ⟨cs,h⟩ ci hi
    refine ⟨?_,by rw [Finset.card_insert_of_not_mem hi]; omega⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ci
    · exact cs j hj

theorem allCuts {p} (t : groups p) (h : Table t) (s : Finset (Node p)) :
    t s ↔ canonical p s :=
  ⟨h.valid s,fun hs=>NativeSubsets.coverCustomerSubsets client t h.pairs h.extend s hs.1 hs.2⟩

def bit (b : Bool) : ℝ := if b then 1 else 0
def val {p} (x : Decision p) (k : Vehicle p) (i j : Node p) : ℝ := bit (x.plan.usesArc k i j)
def clean {p} (x : Decision p) : Decision p := ⟨⟨active x.plan,x.plan.handled⟩,x.load⟩
def diagonal {p} (x : Decision p) := ∀ k i, x.plan.usesArc k i i=false

theorem cleanDiag {p} (x : Decision p) : diagonal (clean x) := by simp [diagonal,clean,active]
theorem toMatrix {p} (x : Decision p) (k : Vehicle p) (i j : Node p) :
    val (clean x) k i j = edge x.plan k i j := rfl

theorem fromMatrix {p} (x : Decision p) (h : diagonal x) (k : Vehicle p) (i j : Node p) :
    edge x.plan k i j = val x k i j := by
  by_cases eq : i=j
  · subst j; simp [val,edge,bit,active,h k i]
  · simp [val,edge,bit,active,eq]

theorem uniqueKind (origin terminal pickup delivery : Bool) :
    ((if origin then 1 else 0) + (if terminal then 1 else 0) +
      ((if pickup then 1 else 0) + (if delivery then 1 else 0)) = (1:ℕ)) ↔
      (origin=true ∧ terminal=false ∧ pickup=false ∧ delivery=false) ∨
      (origin=false ∧ terminal=true ∧ pickup=false ∧ delivery=false) ∨
      (origin=false ∧ terminal=false ∧ pickup=true ∧ delivery=false) ∨
      (origin=false ∧ terminal=false ∧ pickup=false ∧ delivery=true) := by
  cases origin <;> cases terminal <;> cases pickup <;> cases delivery <;> decide

theorem noFakeBits (z : ℝ) (b : z=0 ∨ z=1) : bit (decide (z=1))=z := by
  rcases b with rfl|rfl <;> norm_num [bit]

def normalized {p} (d : Input p) (x : Decision p) (a : Vehicle p → Node p → Node p → ℝ)
    (t : groups p) : Prop :=
  (∀ k, (∑ j, a k (start p) j) = ∑ i, a k i (finish p)) ∧
  (∀ k i, (∑ j,a k i j) = ∑ j,a k j i) ∧
  (∀ i,(∑ k,x.plan.handled k i)=d.quantity i) ∧
  (∀ k i, client i → if d.isPickup i then
    0 ≤ x.plan.handled k i ∧ x.plan.handled k i ≤ min (d.quantity i) d.capacity*(∑ j,a k i j)
    else x.plan.handled k i ≤ 0 ∧ max (d.quantity i) (-d.capacity)*(∑ j,a k i j) ≤ x.plan.handled k i) ∧
  (∀ k i j, i ≠ j → client j → if d.isPickup j then
     x.load k i + x.plan.handled k j - (d.capacity+1)*(1-a k i j) ≤ x.load k j
     else x.load k j ≤ x.load k i + x.plan.handled k j + (d.capacity+1)*(1-a k i j)) ∧
  (∀ k i, 0 ≤ x.load k i ∧ x.load k i ≤ d.capacity) ∧
  (∀ k,(∑ i, ∑ j,d.travelTime i j*a k i j) ≤ d.durationLimit) ∧
  (∀ k s,t s → (∑ i ∈ s, ∑ j ∈ s,a k i j) ≤ (s.card:ℝ)-1) ∧
  (∀ k,x.plan.handled k (start p)=0 ∧ x.plan.handled k (finish p)=0)

theorem signs (u v c a : ℝ) : u+v-(1-a)*(c+1) = u+v+(a-1)*(c+1) := by ring

theorem transport {p} (t : groups p) (table : Table t) (d : Input p) (x : Decision p) :
    normalized d x (edge x.plan) t ↔ feasible d x := by
  unfold normalized feasible outFlow inFlow
  simp only [allCuts t table,canonical,client,and_imp,signs,mul_comm (d.capacity+1)]

theorem restrictedSum {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (a : α→α→ℝ)
    (diag : ∀ i,a i i=0) : (∑ i : α, ∑ j : α,if i≠j ∧ i∈s ∧ j∈s then a i j else 0)
      = ∑ i ∈ s, ∑ j ∈ s, a i j := by
  classical
  have each (i j : α) :
    (if i≠j ∧ i∈s ∧ j∈s then a i j else 0) = (if i∈s then (if j∈s then a i j else 0) else 0) := by
    by_cases h:i=j
    · subst j; simp [diag]
    · by_cases hi:i∈s <;> by_cases hj:j∈s <;> simp [h,hi,hj]
  simp_rw [each]
  simp [Finset.sum_ite_irrel,←Finset.sum_filter]

def candidate {p} (t : groups p) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>Decision p
  sense := .min
  accepts := legal
  feasible := fun d x=>diagonal x ∧ normalized d x (val x) t
  observe := fun _ x=>x.plan
  value := fun d x=>∑ k,∑ i,∑ j,d.travelCost i j * val x k i j

theorem wholeCertificate (p : Parameter) (t : groups p) (ht : Table t) :
    ModelJudge.Equivalent (model p) (candidate t) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate t) (fun _ x=>clean x) (fun _ x=>x) rfl (fun _=>Iff.rfl)
  · intro d _ x hx
    refine ⟨⟨cleanDiag x,?_⟩,rfl,rfl⟩
    exact (transport t ht d x).mpr hx
  · intro d _ x hx
    obtain ⟨diag,hn⟩ := hx
    have e : edge x.plan = val x := funext (fun k=>funext (fun i=>funext (fun j=>fromMatrix x diag k i j)))
    refine ⟨(transport t ht d x).mp (e ▸ hn),?_,?_⟩
    · change Plan.mk (active x.plan) x.plan.handled = x.plan
      have h : active x.plan = x.plan.usesArc := by
        funext k i j
        by_cases ij : i=j
        · subst j; simp [active,diag k i]
        · simp [active,ij]
      rw [h]
    · change (∑ k,∑ i,∑ j,d.travelCost i j * edge x.plan k i j)=_
      rw [e]
      rfl

#print axioms wholeCertificate
#print axioms tableExists
#print axioms allCuts
#print axioms restrictedSum
#print axioms noFakeBits
#print axioms uniqueKind

end
end NativePickup
