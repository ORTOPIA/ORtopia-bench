import WholeReference
import NativeTransfer
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
open WholeReference
open scoped BigOperators Classical
namespace NativePaths
noncomputable section
-- A used slot has one incoming and one outgoing arc on the depot and its members.
-- Only the depot has position zero; along each arc into a customer the rank rises by one.
theorem recoverCycle {V : Type} [Fintype V] [DecidableEq V]
    (base : V) (step : V ≃ V) (pos : V → Fin (Fintype.card V))
    (zero : ∀ i,(pos i).val=0 ↔ i=base)
    (rise : ∀ i, step i≠base → (pos (step i)).val=(pos i).val+1) :
    Function.Bijective pos := by
  have uniq : ∀ t,∀ a b,(pos a).val=t → (pos b).val=t → a=b := by
    intro t;induction t with
    | zero => intro a b ha hb;exact ((zero a).mp ha).trans ((zero b).mp hb).symm
    | succ t ih =>
      intro a b ha hb
      have az : a≠base := fun e=>by have z:=(zero a).mpr e;omega
      have bz : b≠base := fun e=>by have z:=(zero b).mpr e;omega
      have da:=rise (step.symm a) (by simpa using az)
      have db:=rise (step.symm b) (by simpa using bz)
      simp only [step.apply_symm_apply] at da db
      exact step.symm.injective (ih _ _ (by omega) (by omega))
  apply (Fintype.bijective_iff_injective_and_card pos).mpr
  exact ⟨fun a b e=>uniq (pos a).val a b rfl (congrArg Fin.val e.symm),by simp⟩
theorem lastReturns {V : Type} [Fintype V] (base : V) (step : V≃V) (pos : V→Fin (Fintype.card V))
    (rise : ∀ i,step i≠base → (pos (step i)).val=(pos i).val+1)
    (i : V) (last : (pos i).val+1=Fintype.card V) : step i=base := by
  by_contra ne
  have h:=rise i ne
  omega
theorem decodedSuccessor {V : Type} [Fintype V] (base : V) (step : V≃V) (rank : V ≃ Fin (Fintype.card V))
    (rise : ∀ i,step i≠base → (rank (step i)).val=(rank i).val+1)
    (i j : V) (h : (rank j).val=(rank i).val+1)
    (zero : (rank base).val=0) : step i=j := by
  have jne : j≠base := by intro e;subst j;omega
  let b:=step.symm j
  have eqj : step b=j := step.apply_symm_apply _
  have hb:=rise b (fun e=>jne (eqj.symm.trans e))
  rw [eqj] at hb
  have bi : b=i := rank.injective (Fin.ext (by omega))
  exact bi ▸ eqj
theorem incidence {V : Type} (edge : V→V→Prop)
    (outgoing : ∀ i,∃! j,edge i j) (incoming : ∀ j,∃! i,edge i j) :
    ∃ step : V≃V,∀ i j,edge i j ↔ step i=j := by
  choose f hf using fun i=>(outgoing i).exists
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact (incoming (f b)).unique (h ▸ hf a) (hf b)
    · intro b;obtain ⟨a,h⟩:=(incoming b).exists;exact ⟨a,(outgoing a).unique (hf a) h⟩
  exact ⟨Equiv.ofBijective f bij,fun i j=>⟨fun e=>(outgoing i).unique (hf i) e,fun e=>e ▸ hf i⟩⟩
theorem arcOrder {V : Type} [Fintype V] (base : V) (step : V≃V) (rank : V≃Fin (Fintype.card V))
    (rise : ∀ i,step i≠base → (rank (step i)).val=(rank i).val+1)
    (zero : (rank base).val=0) (i j : V) :
    step i=j ↔ (rank j).val=(rank i).val+1 ∨ (j=base ∧ (rank i).val+1=Fintype.card V) := by
  constructor
  · rintro rfl
    by_cases e:step i=base
    · right;refine ⟨e,?_⟩
      by_contra h
      let k : Fin (Fintype.card V) := ⟨(rank i).val+1,by have h0:=(rank i).isLt;omega⟩
      have nxt:=decodedSuccessor base step rank rise i (rank.symm k) (by simp [k]) zero
      rw [e] at nxt
      have eqn:=congrArg (fun x=>(rank x).val) nxt
      simp only [zero,rank.apply_symm_apply] at eqn
    · exact Or.inl (rise i e)
  · rintro (next|⟨eb,last⟩)
    · exact decodedSuccessor base step rank rise i j next zero
    · exact (lastReturns base step rank rise i last).trans eb.symm
def countArcs {n} (u : Vertex n) : Route n → Vertex n → Vertex n → Nat
  | [],i,j=>if i=u ∧ j=none then 1 else 0
  | a::r,i,j=>(if i=u ∧ j=some a then 1 else 0)+countArcs (some a) r i j
def networkOK {n} (d : Input n) (u : Vertex n) (r : Route n) :=
  ∀ i j,0<countArcs u r i j → (d.edge i j).isSome=true
theorem edgesIff {n} (d : Input n) (r : Route n) (u : Vertex n) :
    networkOK d u r ↔ followsEdges d u r := by
  induction r generalizing u with
  | nil =>
    constructor
    · intro h;exact h u none (by simp [countArcs])
    · intro h i j hij
      by_cases e:i=u ∧ j=none
      · obtain ⟨rfl,rfl⟩:=e;exact h
      · simp [countArcs,e] at hij
  | cons a r ih =>
    constructor
    · intro h
      exact ⟨h u (some a) (by simp [countArcs]),(ih _).mp (fun i j hp=>h i j (by simp only [countArcs];omega))⟩
    · rintro ⟨edge,rest⟩ i j hij
      have tail:=(ih _).mpr rest
      by_cases e:i=u ∧ j=some a
      · obtain ⟨rfl,rfl⟩:=e;exact edge
      · exact tail i j (by simpa [countArcs,e] using hij)
theorem delta {n} (d : Input n) (a b : Vertex n) :
    (∑ i : Vertex n,∑ j : Vertex n, (d.edge i j).getD 0 * (if i=a ∧ j=b then (1:ℝ) else 0))=
    (d.edge a b).getD 0 := by
  have row (i j : Vertex n) : (d.edge i j).getD 0 * (if i=a ∧ j=b then (1:ℝ) else 0)=
      (if i=a then (if j=b then (d.edge a b).getD 0 else 0) else 0) := by
    by_cases ei:i=a <;> by_cases ej:j=b <;> simp [ei,ej]
  simp_rw [row]
  simp [Finset.sum_ite_irrel]
def matrixCost {n} (d : Input n) (u : Vertex n) (r : Route n) :=
  ∑ i : Vertex n,∑ j : Vertex n,(d.edge i j).getD 0*(countArcs u r i j:ℝ)
theorem costsIff {n} (d : Input n) (r : Route n) (u : Vertex n) : matrixCost d u r=routeCost d u r := by
  induction r generalizing u with
  | nil => simp [matrixCost,countArcs,routeCost,Nat.cast_ite,delta]
  | cons a r ih =>
    unfold matrixCost
    simp only [countArcs,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,Finset.sum_add_distrib]
    rw [delta]
    exact congrArg ((d.edge u (some a)).getD 0+·) (ih (some a))
structure Slot (n : Nat) where
  length : Nat
  visit : Fin length→Customer n
def readSlot {n} (s : Slot n) := List.ofFn s.visit
def writeSlot {n} (r : Route n) : Slot n := ⟨r.length,r.get⟩
theorem roundTrip {n} (r : Route n) : readSlot (writeSlot r)=r := List.ofFn_get r
theorem oncePerSlot {n} (s : Slot n) : (readSlot s).Nodup ↔ Function.Injective s.visit := List.nodup_ofFn
def rows {n} (d : Input n) (slots : List (Slot n)) :=
  slots.length≤d.fleet ∧
  (∀ s∈slots,0<s.length ∧ Function.Injective s.visit ∧ networkOK d none (readSlot s) ∧
     ((readSlot s).map d.demand).sum≤d.capacity) ∧
  ∀ i : Customer n, ((slots.map readSlot).join.count i)=1
theorem rowsIff {n} (d : Input n) (s : List (Slot n)) : rows d s ↔ feasible d (s.map readSlot) := by
  unfold rows feasible
  have nonempty (x : Slot n) : (readSlot x≠[]) ↔ 0<x.length := by
    rw [←List.length_pos];simp [readSlot]
  simp [oncePerSlot,nonempty,edgesIff]
theorem memberLoad {n} (d : Input n) (s : Slot n) (h : Function.Injective s.visit) :
    (∑ i ∈ (readSlot s).toFinset,d.demand i)=((readSlot s).map d.demand).sum :=
  List.sum_toFinset _ ((oncePerSlot s).mpr h)
theorem slotBudget {n} (d : Input n) (routes : List (Route n)) (h : feasible d routes) : routes.length≤n := by
  have total : ∀ (rs : List (Route n)),(∀ r∈rs,r≠[]) → rs.length≤rs.join.length := by
    intro rs;induction rs with
    | nil => simp
    | cons r rs ih =>
      intro hn
      have a:=ih (fun l hl=>hn l (by simp [hl]))
      have b : 0<r.length := List.length_pos.mpr (hn r (by simp))
      simp only [List.length_cons,List.join_cons,List.length_append];omega
  have nd : routes.join.Nodup := List.nodup_iff_count_le_one.mpr (fun a=>(h.2.2 a).le)
  exact (total routes (fun r hr=>(h.2.1 r hr).1)).trans (by simpa using nd.length_le_card)
def candidate (n : Nat) : ModelJudge.Model (Input n) (Plan n) ℝ where
  Raw := fun _=>List (Slot n)
  accepts := validInput
  feasible := rows
  observe := fun _ s=>((s.map readSlot : List (Route n)) : Multiset (Route n))
  value := fun d s=>(s.map (fun x=>matrixCost d none (readSlot x))).sum
  sense := .min
theorem valueMap {n} (d : Input n) (s : List (Slot n)) :
    (candidate n).value d s=(model n).value d (s.map readSlot) := by
  unfold candidate model
  simp [costsIff,List.map_map,Function.comp_def]
theorem wholeCertificate (n : Nat) : ModelJudge.Equivalent (model n) (candidate n) := by
  apply NativeTransfer.ofPlanPredicates (model n) (candidate n) (fun _ x=>x.map writeSlot) (fun _ y=>y.map readSlot) rfl (fun _=>Iff.rfl)
  · intro d _ x hx
    have e : (x.map writeSlot).map readSlot=x := by simp [List.map_map,Function.comp_def,roundTrip]
    exact ⟨(rowsIff d _).mpr (by rw [e];exact hx),congrArg (fun r : List (Route n)=>(r:Multiset (Route n))) e,
      (valueMap d _).trans (congrArg ((model n).value d) e)⟩
  · intro d _ y hy;exact ⟨(rowsIff d _).mp hy,rfl,(valueMap d _).symm⟩
#print axioms wholeCertificate
#print axioms recoverCycle
#print axioms lastReturns
#print axioms decodedSuccessor
#print axioms incidence
#print axioms arcOrder
#print axioms slotBudget
#print axioms memberLoad
#print axioms costsIff
#print axioms oncePerSlot
end
end NativePaths
