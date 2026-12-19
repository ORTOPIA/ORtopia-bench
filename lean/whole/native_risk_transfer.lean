import WholeReference
import NativeTransfer
import NativeSubsets
import Mathlib.Tactic.Ring
open WholeReference
open private origin dest bit count outgoing incoming inside from WholeReference
open scoped BigOperators Classical
namespace NativeRisk
noncomputable section
def groups (p : Parameter) := Finset (I p) → Prop
structure Listed {p} (s : groups p) : Prop where
  valid : ∀ a,s a → 2≤a.card
  pair : ∀ i j,i≠j → s {i,j}
  insert : ∀ a i,s a → i∉a → s (insert i a)

theorem groupIff {p} (t : groups p) (h : Listed t) (a : Finset (I p)) : t a ↔ 2≤a.card := by
  refine ⟨h.valid a,fun n=>?_⟩
  exact NativeSubsets.coverCustomerSubsets (fun _=>True) t (fun i j _ _=>h.pair i j)
    (fun s i h0 _=>h.insert s i h0) a (fun _ _=>trivial) n

theorem defaultGroups (p : Parameter) : Listed (p:=p) (fun a=>2≤a.card) := by
  refine ⟨fun _ h=>h,?_,?_⟩
  · intro i j ne;simp [ne]
  · intro s i h ne;rw [Finset.card_insert_of_not_mem ne];omega

theorem endpointsUnique {p} : Function.Injective (fun a : Arc p=>(origin a,dest a)) := by
  rintro (i|(ij|il)) (j|(ji|jl)) h <;> simp [origin,dest] at h ⊢
  · exact h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · exact Prod.ext h.1 h.2

/-- The three arc rows index the depot/customer, customer/customer and
    customer/marker fibers, with exactly one listed entry in each. -/
theorem arcBijection {p} {α : Type} (code : α→Arc p)
    (dep : ∀ i,∃! a,code a=.inl i)
    (cc : ∀ ij,∃! a,code a=.inr (.inl ij))
    (marker : ∀ il,∃! a,code a=.inr (.inr il)) : Function.Bijective code := by
  have all (e : Arc p) : ∃! a,code a=e := by
    rcases e with i|(ij|il)
    · exact dep i
    · exact cc ij
    · exact marker il
  constructor
  · intro a b h; exact (all (code b)).unique h rfl
  · intro e;exact (all e).exists

theorem transportSum {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β→ℝ) :
    (∑ a,f (e a))=∑ b,f b := Equiv.sum_comp e f

theorem bits (z : ℝ) (h : z=0 ∨ z=1) : bit (decide (z=1))=z := by
  rcases h with rfl|rfl <;> norm_num [bit]

def outside {p} (s : Finset (I p)) (x : Plan p) :=
  count x.selected (fun a=>inside s (origin a) ∧ ¬inside s (dest a))

def rows {p} (t : groups p) (d : Input p) (x : Plan p) :=
  (∀ i : I p,outgoing x.selected (some (.inl i))=1 ∧ incoming x.selected (some (.inl i))=1) ∧
  outgoing x.selected none=(∑ l : D p,incoming x.selected (some (.inr l))) ∧
  (∀ l : D p,incoming x.selected (some (.inr l))≤1 ∧ outgoing (x.belongs l) none=incoming x.selected (some (.inr l)) ∧
    incoming (x.belongs l) (some (.inr l))=incoming x.selected (some (.inr l))) ∧
  (∀ l (i : I p),incoming (x.belongs l) (some (.inl i))=outgoing (x.belongs l) (some (.inl i))) ∧
  (∀ l a,bit (x.belongs l a)≤bit (x.selected a)) ∧
  (∀ s,t s → (∑ i ∈ s,d.demand i)≤d.capacity*outside s x) ∧
  (∀ l k : D p,k.val=l.val+1 → (∑ a,bit (x.belongs k a))≤(∑ a,bit (x.belongs l a))) ∧
  (∀ l j,x.score l j=(∑ a,d.coefficient j a*bit (x.belongs l a))+d.intercept j-d.threshold ∧
    x.excess l j=(if 0≤x.score l j then x.score l j else 0) ∧ 0≤x.excess l j) ∧
  ∀ l,d.scale*(∑ j,x.excess l j)/((p.scores:ℝ)+1)≤x.risk l

theorem excess (s : ℝ) : (if 0≤s then s else 0)=max s 0 := by
  by_cases h:0≤s
  · rw [if_pos h,max_eq_left h]
  · rw [if_neg h,max_eq_right (le_of_not_ge h)]

theorem rowsIff {p} (t : groups p) (table : Listed t) (d : Input p) (hc : 0<d.capacity) (x : Plan p) :
    rows t d x ↔ (model p).feasible d x := by
  unfold rows model outside
  simp only [groupIff t table,excess,div_le_iff hc,mul_comm d.capacity]
  have reorder (sum : ℝ) : d.scale*sum/((p.scores:ℝ)+1)=d.scale/((p.scores:ℝ)+1)*sum := by ring
  simp only [reorder]

def candidate {p} (t : groups p) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>Plan p
  accepts := fun d=>0<p.customers ∧ 0<p.vehicles ∧ 0<p.scores ∧ 0<d.capacity ∧ 0≤d.scale
  feasible := rows t
  observe := fun _ x=>x
  value := fun _ x=>∑ l,x.risk l
  sense := .min

theorem wholeCertificate (p : Parameter) (t : groups p) (ht : Listed t) :
    ModelJudge.Equivalent (model p) (candidate t) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate t) (fun _ x=>x) (fun _ x=>x) rfl (fun _=>Iff.rfl)
  · intro d hd x hx;exact ⟨(rowsIff t ht d hd.2.2.2.1 x).mpr hx,rfl,rfl⟩
  · intro d hd x hx;exact ⟨(rowsIff t ht d hd.2.2.2.1 x).mp hx,rfl,rfl⟩
#print axioms wholeCertificate
#print axioms arcBijection
#print axioms endpointsUnique
#print axioms groupIff
#print axioms defaultGroups
#print axioms transportSum
#print axioms bits
end
end NativeRisk
