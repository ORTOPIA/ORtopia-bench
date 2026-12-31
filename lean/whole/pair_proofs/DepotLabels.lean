import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace DepotLabels
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


abbrev last (p : Parameter) : Node p := Fin.last (p.customers + 1)
def σ (p : Parameter) := Equiv.swap (finish p) (last p)
theorem inv (i : Node p) : σ p (σ p i) = i := Equiv.swap_apply_self _ _ _
theorem first : σ p (start p) = start p := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun e => by have h := congrArg Fin.val e; simp [start,finish] at h
  · exact fun e => by have h := congrArg Fin.val e; simp [start,last] at h
theorem terminal : σ p (last p) = finish p := Equiv.swap_apply_right _ _
theorem finalSlot : σ p (finish p) = last p := Equiv.swap_apply_left _ _
theorem emp (i : Node p) : i.val = 0 ↔ i = start p := ⟨fun h => by apply Fin.ext; exact h,fun h => by rw [h]; rfl⟩
theorem dest (i : Node p) : i.val = p.customers+1 ↔ i = last p := ⟨fun h => by apply Fin.ext; exact h,fun h => by rw [h]; rfl⟩
theorem customer (i : Node p) :
    1 ≤ i.val ∧ i.val ≤ p.customers ↔ 2 ≤ (σ p i).val := by
  have s : i.val = 0 ↔ (σ p i).val = 0 := by
    rw [emp,emp]
    exact ⟨fun h => by rw [h,first],fun h => (σ p).injective (h.trans first.symm)⟩
  have t : i.val = p.customers+1 ↔ (σ p i).val = 1 := by
    rw [dest,show (σ p i).val = 1 ↔ σ p i = finish p from ⟨fun h => by apply Fin.ext; exact h,fun h => by rw [h]; rfl⟩]
    rw [← terminal,(σ p).injective.eq_iff]
  have h := i.isLt
  omega

def indexData (d : Input p) : Input p :=
  {d with isPickup := fun i => d.isPickup (σ p i)
          quantity := fun i => d.quantity (σ p i)
          travelCost := fun i j => d.travelCost (σ p i) (σ p j)
          travelTime := fun i j => d.travelTime (σ p i) (σ p j)}
def indexPlan (x : Plan p) : Plan p :=
  ⟨fun k i j => x.usesArc k (σ p i) (σ p j),fun k i => x.handled k (σ p i)⟩
def indexLoad (x : Vehicle p → Node p → ℝ) := fun k i => x k (σ p i)
theorem inputReset (d : Input p) : indexData (indexData d) = d := by
  cases d; simp [indexData,inv]
theorem planReset (x : Plan p) : indexPlan (indexPlan x) = x := by
  cases x; simp [indexPlan,inv]

def encode (x : Decision p) : Plan p × (Vehicle p → Node p → ℝ) :=
  (indexPlan ⟨active x.plan,x.plan.handled⟩,indexLoad x.load)
def decode (x : Plan p × (Vehicle p → Node p → ℝ)) : Decision p :=
  ⟨indexPlan x.1,indexLoad x.2⟩
theorem undo (r : Plan p × (Vehicle p → Node p → ℝ)) (h : ∀ k i, r.1.usesArc k i i = false) :
    encode (decode r) = r := by
  rcases r with ⟨⟨u,y⟩,z⟩
  dsimp at h
  dsimp only [encode,decode,indexPlan,indexLoad,active]
  simp only [inv]
  have e : (fun k i j => decide (σ p i ≠ σ p j) && u k i j) = u := by
    funext k i j
    by_cases a : i = j
    · subst j; simp [h]
    · simp [a]
  rw [e]
  congr 1
  funext k i
  simp [indexLoad,inv]
theorem restore (x : Decision p) (d : Input p) :
    indexPlan (encode x).1 = (model p).observe d x := planReset _

theorem alive (x : Plan p) (k : Vehicle p) (i j : Node p) (h : active x k i j = true) : i ≠ j :=
  fun e => by subst j; simp [active] at h
theorem ns (x : Plan p) (k : Vehicle p) (i j : Node p) : 0 ≤ edge x k i j := by
  unfold edge; split <;> norm_num
theorem nn (x : Plan p) (k : Vehicle p) (i : Node p) : 0 ≤ outFlow x k i :=
  Finset.sum_nonneg (fun j _ => ns x k i j)

theorem capacityFromFlow (x : Plan p) (k : Vehicle p) (i : Node p)
    (bal : outFlow x k i = inFlow x k i) (nz : outFlow x k i ≠ 0) :
    1 ≤ outFlow x k i ∧ ∃ j : Node p, j ≠ i ∧ edge x k j i = 1 := by
  have ex : ∃ j, active x k j i = true := by
    by_contra! e
    apply nz
    rw [bal]
    simp [inFlow,edge,e]
  obtain ⟨j,hj⟩ := ex
  have e : edge x k j i = 1 := if_pos hj
  exact ⟨by rw [bal, ← e]; exact Finset.single_le_sum (fun t _ => ns x k t i) (Finset.mem_univ j),
    j,alive x k _ _ hj,e⟩

theorem edgeMark (x : Plan p) (k : Vehicle p) (i j : Node p) :
    (if active x k i j then (1:ℝ) else 0) = edge x k i j := rfl
theorem mark (P : Prop) [Decidable P] :
    (↑(if P then (1:Nat) else 0) : ℝ) = if P then 1 else 0 := by split <;> simp
theorem countEq (a b : Nat) : a = b ↔ (a:ℝ) = (b:ℝ) := by simp
theorem countLe (a b : Nat) : a ≤ b ↔ (a:ℝ) ≤ (b:ℝ) := by simp
theorem dir (x : Plan p) (k : Vehicle p) (i j : Node p) :
    (i ≠ j ∧ active x k (σ p i) (σ p j) = true) ↔ active x k (σ p i) (σ p j) = true :=
  ⟨And.right,fun h => ⟨fun a => alive _ _ _ _ h (congrArg _ a),h⟩⟩
theorem rev (x : Plan p) (k : Vehicle p) (i j : Node p) :
    (i ≠ j ∧ active x k (σ p j) (σ p i) = true) ↔ active x k (σ p j) (σ p i) = true :=
  ⟨And.right,fun h => ⟨fun a => alive _ _ _ _ h (congrArg _ a.symm),h⟩⟩
theorem byRow (x : Plan p) (k : Vehicle p) (i j : Node p) (P : Prop) [Decidable P] :
    (if P ∧ active x k (σ p i) (σ p j) = true then (1:ℝ) else 0) =
      if P then edge x k (σ p i) (σ p j) else 0 := by by_cases h : P <;> simp [h,edge]
theorem weighted (x : Plan p) (k : Vehicle p) (i j : Node p) (c : ℝ) :
    (if i ≠ j then c * edge x k (σ p i) (σ p j) else 0) = c * edge x k (σ p i) (σ p j) := by
  by_cases h : i = j
  · subst j; simp [edge,active]
  · rw [if_pos h]
theorem bothWays (x : Plan p) (k : Vehicle p) (i j : Node p) :
    (if i ≠ j then edge x k (σ p i) (σ p j) + edge x k (σ p j) (σ p i) else 0) =
      edge x k (σ p i) (σ p j) + edge x k (σ p j) (σ p i) := by
  by_cases h : i = j
  · subst j; simp [edge,active]
  · rw [if_pos h]

theorem sumRows (x : Plan p) (k : Vehicle p) (i : Node p) :
    (∑ j, edge x k (σ p i) (σ p j)) = outFlow x k (σ p i) :=
  Equiv.sum_comp (σ p) (fun j => edge x k (σ p i) j)
theorem sumCols (x : Plan p) (k : Vehicle p) (i : Node p) :
    (∑ j, edge x k (σ p j) (σ p i)) = inFlow x k (σ p i) :=
  Equiv.sum_comp (σ p) (fun j => edge x k j (σ p i))

theorem weightedSum (x : Plan p) (k : Vehicle p) (c : Node p → Node p → ℝ) :
    (∑ i, ∑ j, c (σ p i) (σ p j) * edge x k (σ p i) (σ p j)) =
      ∑ i, ∑ j, c i j * edge x k i j := by
  have inner (i : Node p) : (∑ j, c i (σ p j) * edge x k i (σ p j)) = ∑ j, c i j * edge x k i j :=
    Equiv.sum_comp _ (fun j => c i j * edge x k i j)
  simp only [inner]
  exact Equiv.sum_comp _ (fun i => ∑ j, c i j * edge x k i j)
theorem cost (d : Input p) (x : Decision p) :
    (submitted p).value (indexData d) (encode x) = (model p).value d x := by
  dsimp only [submitted,indexData,encode,indexPlan,model]
  simp only [edgeMark,weighted,weightedSum]

-- Keep the original incident count in the manuscript, including both
-- directions. Its apparent factor of two is redundant only because each
-- used incoming arc carries the one-sided load requirement.
def incident {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  (∀ k, outFlow x.plan k (start p) = inFlow x.plan k (finish p)) ∧
  (∀ k i, outFlow x.plan k i = inFlow x.plan k i) ∧
  (∀ i, (∑ k, x.plan.handled k i) = d.quantity i) ∧
  (∀ k (i : Node p), 2 ≤ i.val →
    if d.isPickup i then
      0 ≤ x.plan.handled k i ∧ x.plan.handled k i ≤ min (d.quantity i) d.capacity * (outFlow x.plan k i + inFlow x.plan k i)
    else
      x.plan.handled k i ≤ 0 ∧ max (d.quantity i) (-d.capacity) * (outFlow x.plan k i + inFlow x.plan k i) ≤ x.plan.handled k i) ∧
  (∀ k (i j : Node p), i ≠ j → 2 ≤ j.val →
    if d.isPickup j then
      x.load k i + x.plan.handled k j + (edge x.plan k i j - 1) * (d.capacity + 1) ≤ x.load k j
    else
      x.load k j ≤ x.load k i + x.plan.handled k j + (1 - edge x.plan k i j) * (d.capacity + 1)) ∧
  (∀ k i, 0 ≤ x.load k i ∧ x.load k i ≤ d.capacity) ∧
  (∀ k, (∑ i, ∑ j, d.travelTime i j * edge x.plan k i j) ≤ d.durationLimit) ∧
  (∀ k (s : Finset (Node p)), (∀ i ∈ s, 2 ≤ i.val) → 1 < s.card →
    (∑ i ∈ s, ∑ j ∈ s, edge x.plan k i j) ≤ (s.card : ℝ) - 1) ∧
  (∀ k, x.plan.handled k (start p) = 0 ∧ x.plan.handled k (finish p) = 0)


theorem incidentEq (d : Input p) (x : Decision p) : incident d x ↔ feasible d x := by
  constructor
  · rintro ⟨pair,bal,total,bounds,prop,loads,time,cuts,depot⟩
    refine ⟨pair,bal,total,?_,prop,loads,time,cuts,depot⟩
    intro k i hi
    by_cases nz : outFlow x.plan k i = 0
    · simpa only [← bal,nz,add_zero] using bounds k i hi
    obtain ⟨one,j,hji,hit⟩ := capacityFromFlow _ _ _ (bal k i) nz
    have via := prop k j i hji hi
    have up := loads k j
    have dn := loads k i
    cases hp : d.isPickup i with
    | true =>
      have s (u : Vehicle p) : 0 ≤ x.plan.handled u i := by
        have v := bounds u i hi
        rw [if_pos hp] at v
        exact v.1
      have q : x.plan.handled k i ≤ d.quantity i := by
        rw [←total]
        exact Finset.single_le_sum (fun t _ => s t) (Finset.mem_univ k)
      rw [if_pos hp,hit,sub_self,zero_mul,add_zero] at via
      have c : x.plan.handled k i ≤ d.capacity :=
        le_trans (le_add_of_nonneg_left up.1) (via.trans dn.2)
      rw [if_pos rfl]
      exact ⟨s k,(le_min q c).trans (le_mul_of_one_le_right ((s k).trans (le_min q c)) one)⟩
    | false =>
      have s (u : Vehicle p) : x.plan.handled u i ≤ 0 := by
        have v := bounds u i hi
        rw [if_neg (by simp [hp])] at v
        exact v.1
      have q : d.quantity i ≤ x.plan.handled k i := by
        rw [←total]
        have n := Finset.single_le_sum (f := fun u => -x.plan.handled u i)
          (fun t _ => neg_nonneg.mpr (s t)) (Finset.mem_univ k)
        rw [Finset.sum_neg_distrib] at n
        exact neg_le_neg_iff.mp n
      rw [if_neg (by simp [hp]),hit,sub_self,zero_mul,add_zero] at via
      have c : -d.capacity ≤ x.plan.handled k i := by linarith [up.2,dn.1]
      rw [if_neg (by decide)]
      have n := mul_le_mul_of_nonpos_left one ((max_le q c).trans (s k))
      rw [mul_one] at n
      exact ⟨s k,n.trans (max_le q c)⟩
  · rintro ⟨pair,bal,total,bounds,prop,loads,time,cuts,depot⟩
    refine ⟨pair,bal,total,?_,prop,loads,time,cuts,depot⟩
    intro k i hi
    have h := bounds k i hi
    rw [←bal, mul_add, mul_add]
    split at h
    · rename_i hp; rw [if_pos hp]
      exact ⟨h.1,h.2.trans (le_add_of_nonneg_right (h.1.trans h.2))⟩
    · rename_i hp; rw [if_neg hp]
      exact ⟨h.1,(add_le_of_nonpos_right (h.2.trans h.1)).trans h.2⟩

theorem internal (x : Plan p) (k : Vehicle p) (s : Finset (Node p)) :
    (∑ i ∈ s, ∑ j ∈ s, edge x k (σ p i) (σ p j)) =
      (∑ i ∈ s.map (σ p).toEmbedding, ∑ j ∈ s.map (σ p).toEmbedding, edge x k i j) := by
  simp only [Finset.sum_map,Equiv.coe_toEmbedding]
theorem revertMap (s : Finset (Node p)) :
    (s.map (σ p).toEmbedding).map (σ p).toEmbedding = s := by
  ext i
  simp only [Finset.mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩; rwa [inv]
  · intro hi; exact ⟨_,⟨i,hi,rfl⟩,inv i⟩

theorem depotL (x : Plan p) (k : Vehicle p) :
    (∑ i : Node p, ∑ j : Node p, if i = start p then edge x k (σ p i) (σ p j) else 0) =
    outFlow x k (start p) := by
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,sumRows]
  rw [first]

theorem depotR (x : Plan p) (k : Vehicle p) :
    (∑ i : Node p, ∑ j : Node p, if j = last p then edge x k (σ p i) (σ p j) else 0) =
    inFlow x k (finish p) := by
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,sumCols]
  rw [terminal]

theorem decomp (d : Input p) (x : Decision p) :
    (submitted p).feasible (indexData d) (encode x) ↔ incident d x := by
  dsimp only [submitted,indexData,encode,indexPlan,indexLoad]
  have eq (k : Vehicle p) (i : Node p) : active x.plan k (σ p i) (σ p i) = false := by simp [active]
  simp only [emp,dest]
  simp only [eq,countEq,Nat.cast_sum,mark,dir,rev,byRow,edgeMark,weighted,
    bothWays,Finset.sum_add_distrib,sumRows,sumCols,depotL,depotR,weightedSum]
  have adjust (a b e c : ℝ) : a+b-(c+1)*(1-e) = a+b+(e-1)*(c+1) := by ring
  constructor
  · rintro ⟨_,dep,bal,total,zero,pos,neg,load,up,dn,time,cuts⟩
    refine ⟨dep,?_,?_,?_,?_,?_,time,?_,?_⟩
    · intro k i; simpa only [inv] using bal k (σ p i)
    · intro i; simpa only [inv] using total (σ p i)
    · intro k i hi
      have hc := (customer (σ p i)).mpr (by rwa [inv])
      cases hp : d.isPickup i with
      | true =>
        rw [if_pos rfl]
        simpa only [inv] using pos k (σ p i) ⟨hc.1,hc.2,by rwa [inv]⟩
      | false =>
        rw [if_neg (by decide)]
        simpa only [inv] using (neg k (σ p i) ⟨hc.1,hc.2,by rwa [inv]⟩).symm
    · intro k i j hne hj
      have hc := (customer (σ p j)).mpr (by rwa [inv])
      have ne := (σ p).injective.ne hne
      cases hp : d.isPickup j with
      | true =>
        rw [if_pos rfl]
        simpa only [inv,adjust] using up k (σ p j) (σ p i) ⟨hc.1,hc.2,by rwa [inv],ne⟩
      | false =>
        rw [if_neg (by decide)]
        simpa only [inv,mul_comm] using dn k (σ p j) (σ p i) ⟨hc.1,hc.2,by rwa [inv],ne⟩
    · intro k i; simpa only [inv] using load k (σ p i)
    · intro k s hs cnt
      have h := cuts k (s.map (σ p).toEmbedding) ⟨by rw [Finset.card_map]; exact cnt,by
        intro i hi
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
        exact (customer _).mpr (by rw [Equiv.coe_toEmbedding,inv]; exact hs a ha)⟩
      rw [countLe] at h
      simp only [Nat.cast_sum,mark,edgeMark,internal,revertMap,Finset.card_map,
        Nat.cast_sub cnt.le,Nat.cast_one] at h
      exact h
    · intro k
      exact ⟨by simpa only [first] using zero k (start p) (Or.inl rfl),
        by simpa only [terminal] using zero k (last p) (Or.inr rfl)⟩
  · rintro ⟨dep,bal,total,bounds,prop,loads,time,cuts,zero⟩
    refine ⟨fun _ _ => trivial,dep,fun k i => bal k _,fun i => total _,?_,?_,?_,fun k i => loads k _,?_,?_,time,?_⟩
    · rintro k i (rfl|rfl)
      · rw [first]; exact (zero k).1
      · rw [terminal]; exact (zero k).2
    · rintro k i ⟨lo,hi,hp⟩
      have h := bounds k _ ((customer i).mp ⟨lo,hi⟩)
      rwa [if_pos hp] at h
    · rintro k i ⟨lo,hi,hp⟩
      have h := bounds k _ ((customer i).mp ⟨lo,hi⟩)
      rw [if_neg (by simp [hp])] at h
      exact h.symm
    · rintro k j i ⟨lo,hi,hp,hij⟩
      have h := prop k _ _ ((σ p).injective.ne hij) ((customer j).mp ⟨lo,hi⟩)
      rw [if_pos hp] at h
      rw [adjust]
      exact h
    · rintro k j i ⟨lo,hi,hp,hij⟩
      have h := prop k _ _ ((σ p).injective.ne hij) ((customer j).mp ⟨lo,hi⟩)
      rw [if_neg (by simp [hp])] at h
      simpa only [mul_comm] using h
    · rintro k s ⟨cnt,hs⟩
      rw [countLe]
      have hc : 1 ≤ s.card := by omega
      simp only [Nat.cast_sum,mark,edgeMark,internal,Nat.cast_sub hc,Nat.cast_one]
      have h := cuts k (s.map (σ p).toEmbedding) (by
        intro i hi
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
        exact (customer a).mp (hs a ha)) (by rw [Finset.card_map]; exact cnt)
      rwa [Finset.card_map] at h
abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun d => (submitted p).Raw (indexData d)
  accepts := fun d => (submitted p).accepts (indexData d)
  feasible := fun d r => (submitted p).feasible (indexData d) r
  observe := fun d r => indexPlan ((submitted p).observe (indexData d) r)
  value := fun d r => (submitted p).value (indexData d) r
  sense := (submitted p).sense

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨encode x,(decomp _ _).mpr ((incidentEq _ _).mpr hx),restore _ _,cost _ _⟩
  · intro d ok r hr
    have e := undo r hr.1
    refine ⟨decode r,?_,?_,?_⟩
    · apply (incidentEq d _).mp
      apply (decomp d _).mp
      rw [e]
      exact hr
    · have h := restore (decode r) d
      rw [e] at h
      exact h.symm
    · have h := cost d (decode r)
      rw [e] at h
      exact h.symm

-- Original labels without conversion: 0↔2 pairs the two manuscript depots,
-- but omits the public depot 1. Even the costs and times are strictly positive.
abbrev sample : Parameter := ⟨1,1⟩
def sampleD : Input sample :=
  ⟨fun _ => true,fun _ => 0,fun _ _ => 1,fun _ _ => 1,1,2⟩
def sampleX : Plan sample := ⟨fun _ i j =>
  decide ((i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)),fun _ _ => 0⟩

theorem witness : (submitted sample).feasible sampleD (sampleX,fun _ _ => 0) := by
  dsimp only [submitted,sampleD,sample,sampleX]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_12 =>
    rintro k s ⟨cnt,all⟩
    have h : s ⊆ {(1:Fin 3)} := by
      intro i hi
      have e := all i hi
      exact Finset.mem_singleton.mpr (by apply Fin.ext; change i.val = 1; omega)
    have hc := Finset.card_le_card h
    rw [Finset.card_singleton] at hc
    omega
  all_goals norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  decide

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a := model sample) (b := submitted sample) sampleD (sampleX,fun _ _ => 0)
    ?_ witness ?_ (h sample)
  · simp [model,legal,sampleD]
  · rintro ⟨y,hy,hp,_⟩
    change (⟨active y.plan,y.plan.handled⟩ : Plan sample) = sampleX at hp
    have ha : active y.plan = sampleX.usesArc := congrArg Plan.usesArc hp
    have e := hy.1 0
    unfold outFlow inFlow edge at e
    rw [ha] at e
    norm_num [sampleX,sample,start,finish,Fin.sum_univ_succ,Fin.sum_univ_zero,Node] at e
    have e' : (2 : Fin 3) ∈ Finset.univ.filter (fun i : Fin 3 => i.val = 2) := by decide
    rw [e] at e'
    exact Finset.not_mem_empty _ e'
end
end DepotLabels
#print axioms DepotLabels.inv
#print axioms DepotLabels.customer
#print axioms DepotLabels.inputReset
#print axioms DepotLabels.planReset
#print axioms DepotLabels.undo
#print axioms DepotLabels.restore
#print axioms DepotLabels.capacityFromFlow
#print axioms DepotLabels.cost
#print axioms DepotLabels.incidentEq
#print axioms DepotLabels.decomp
#print axioms DepotLabels.operational
#print axioms DepotLabels.witness
#print axioms DepotLabels.separation
