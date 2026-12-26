import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
set_option maxHeartbeats 4500000
namespace Chains
variable {V : Type} [Fintype V]
def w (b : Bool) : ℝ := if b then 1 else 0
def card (P : V → Prop) := ∑ i, if P i then (1:ℝ) else 0
def sub (P : V → Prop) (f : V → Bool) : ℝ := ∑ i, if P i then w (f i) else 0
def cuts (E : V → V → Bool) := ∀ P : V → Prop, 0 < card P →
  ∑ i, ∑ j, (if P i ∧ P j then w (E i j) else 0) ≤ card P-1
def can (E : V → V → Bool) (R : V → Prop) (j : V) :=
  ∀ P : V → Prop, (∀ i, R i → P i) → (∀ i k, P i → E i k=true → P k) → P j
theorem non (b : Bool) : 0 ≤ w b := by cases b <;> norm_num [w]
theorem point (P : V → Prop) (i : V) (h : P i) : 1 ≤ card P := by
  have v := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => if P j then (1:ℝ) else 0)
    (by intro j _; dsimp; split <;> norm_num) (Finset.mem_univ i)
  simpa only [if_pos h] using v
theorem inner (P : V → Prop) (E : V → V → Bool) :
    (∑ i,∑ j, if P i ∧ P j then w (E i j) else 0) =
      ∑ j, if P j then sub P (fun i => E i j) else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : P j <;> simp [h,sub]
theorem cutLaw (E : V → V → Bool) (R U : V → Prop)
    (inCap : ∀ j, (∑ i,w (E i j)) ≤ 1)
    (source : ∀ j, R j → (∑ i,w (E i j)) = 0)
    (pos : ∀ i j, E i j=true → U i)
    (exactIn : ∀ j, U j → ¬ R j → (∑ i,w (E i j)) = 1) :
    cuts E ↔ ∀ j, U j → can E R j := by
  constructor
  · intro cut j used P start step
    by_contra no
    obtain ⟨S,spec⟩ : ∃ S : V → Prop, ∀ i, S i ↔ U i ∧ ¬P i :=
      ⟨fun i => U i ∧ ¬P i,fun _ => Iff.rfl⟩
    have h := cut S (lt_of_lt_of_le zero_lt_one (point S j ((spec j).mpr ⟨used,no⟩)))
    rw [inner S E] at h
    have m : (∑ k,if S k then sub S (fun i => E i k) else 0) = card S := by
      unfold card
      apply Finset.sum_congr rfl
      intro k _
      by_cases a : S k
      · have b := (spec k).mp a
        rw [if_pos a,if_pos a,← exactIn k b.1 (fun r => b.2 (start k r))]
        unfold sub
        apply Finset.sum_congr rfl
        intro i _
        by_cases e : E i k = true
        · exact if_pos ((spec i).mpr ⟨pos i k e, fun hi => b.2 (step i k hi e)⟩)
        · simp [w,e]
      · simp [a]
    rw [m] at h
    linarith
  · intro path P hp
    rw [inner]
    let g := fun j => if P j then 1 - sub P (fun i => E i j) else 0
    have le (j : V) : sub P (fun i => E i j) ≤ (∑ i,w (E i j)) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact le_rfl
      · exact non _
    have bound (j : V) : 0 ≤ g j := by
      dsimp only [g];split
      · exact sub_nonneg.mpr ((le j).trans (inCap j))
      · exact le_rfl
    have dif : (∑ j, g j) = card P - (∑ j, if P j then sub P (fun i => E i j) else 0) := by
      unfold card;rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : P j <;> simp [e,g]
    by_contra ng
    have small (j : V) (h : P j) : 0 < sub P (fun i => E i j) := by
      have v : g j ≤ ∑ i, g i := Finset.single_le_sum (fun i _ => bound i) (Finset.mem_univ j)
      rw [dif] at v
      dsimp only [g] at v
      rw [if_pos h] at v
      linarith
    have avoid : ∀ j, U j → ¬P j := by
      intro j a
      apply path j a (fun i => ¬P i)
      · intro i r h
        exact (small i h).not_le ((le i).trans (source i r).le)
      · intro i k no e yes
        have hi : sub P (fun b => E b k) + 1 ≤ (∑ b,w (E b k)) := by
          let f : V → ℝ := fun b => if i=b then 1 else 0
          have o : ∑ b,f b = 1 := by simp [f]
          rw [← o]
          unfold sub
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro b _
          by_cases eq : i=b
          · subst b; simp [no,e,w,f]
          · simp only [f,if_neg eq,add_zero]
            split
            · exact le_rfl
            · exact non _
        linarith [small k yes,inCap k]
    have ex : ∃ i,P i := by
      by_contra e
      have no : ∀ i,¬P i := fun i h => e ⟨i,h⟩
      simp [card,no] at hp
    obtain ⟨k,h⟩ := ex
    have z : sub P (fun b => E b k) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      by_cases e : E b k=true
      · exact if_neg (avoid b (pos b k e))
      · simp [w,e]
    exact (small k h).ne z.symm
variable {p : GParam} (x : GPlan p)
def edge : Node p → Node p → Bool
 | .inl i,.inl j => x.arc (.follow i j)
 | .inl i,.inr r => x.arc (.charge i r)
 | .inr r,.inl i => x.arc (.leave r i)
 | .inr _,.inr _ => false
def root : Node p → Prop
 | .inl i => x.arc (.start i) = true
 | .inr _ => False
def used : Node p → Prop
 | .inl _ => True
 | .inr r => ∃ i, x.arc (.leave r i) = true
theorem cnt (b : Bool) : w b = (bit b:ℝ) := by cases b <;> simp [bit,w]
theorem reachEq (j : Node p) : can (edge x) (root x) j ↔ reaches x j := by
  constructor
  · intro a P r f c l
    apply a P
    · rintro (i|i) h
      · exact r _ h
      · exact False.elim h
    · rintro (i|s) (k|t) h e
      · exact f i k h e
      · exact c i t h e
      · exact l s k h e
      · contradiction
  · intro a P r e
    exact a P (fun i h => r (.inl i) h)
      (fun i j h z => e (.inl i) (.inl j) h z)
      (fun i j h z => e (.inl i) (.inr j) h z)
      (fun i j h z => e (.inr i) (.inl j) h z)
theorem network (a : ∀ i, arrive x i = 1)
    (b : ∀ r,(∑ i,bit (x.arc (.leave r i))) ≤ 1 ∧
      (∑ i,bit (x.arc (.leave r i))) = ∑ i,bit (x.arc (.charge i r))) :
    cuts (edge x) ↔ ∀ i, reaches x (.inl i) := by
  have one (i : Trip p) :
      (∑ j,w (edge x j (.inl i))) + w (x.arc (.start i)) = 1 := by
    simp only [Fintype.sum_sum_type,edge,cnt,← Nat.cast_sum,← Nat.cast_add]
    exact_mod_cast a i
  have two (r : Copy p) :
      (∑ j,w (edge x j (.inr r))) = (∑ i,bit (x.arc (.leave r i)):ℕ) := by
    simp only [Fintype.sum_sum_type,edge,cnt,← Nat.cast_sum,(b r).2]
    simp [bit]
  have rad : ∀ j, (∑ i,w (edge x i j)) ≤ 1 := by
    rintro (i|r)
    · linarith [one i,non (x.arc (.start i))]
    · rw [two];exact_mod_cast (b r).1
  have org : ∀ j,root x j → (∑ i,w (edge x i j)) = 0 := by
    rintro (i|r) h
    · have a := one i
      change x.arc (.start i) = true at h
      simp [w,h] at a
      simpa [w] using a
    · exact False.elim h
  have act : ∀ i j,edge x i j=true → used x i := by
    rintro (i|r) (j|t) e
    · trivial
    · trivial
    · exact ⟨j,e⟩
    · contradiction
  have eq : ∀ j,used x j → ¬root x j → (∑ i,w (edge x i j)) = 1 := by
    rintro (i|r) h no
    · have a := one i
      change ¬x.arc (.start i) = true at no
      simpa [w,no] using a
    · rw [two]
      obtain ⟨i,hi⟩ := h
      have ge : bit (x.arc (.leave r i)) ≤ ∑ j, bit (x.arc (.leave r j)) :=
        Finset.single_le_sum (f:=fun j => bit (x.arc (.leave r j))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp [bit,hi] at ge
      have ve : (∑ j,bit (x.arc (.leave r j)))=1 := le_antisymm (b r).1 (by simpa [bit] using ge)
      rw [ve,Nat.cast_one]
  rw [cutLaw _ (root x) (used x) rad org act eq]
  constructor
  · exact fun h i => (reachEq x _).mp (h (.inl i) trivial)
  · rintro h (i|r) u
    · exact (reachEq x _).mpr (h i)
    · have z := eq (Sum.inr r) u (by simp [root])
      simp only [Fintype.sum_sum_type,edge] at z
      have ex : ∃ i,x.arc (.charge i r)=true := by
        by_contra no
        have n : ∀ i,x.arc (.charge i r) ≠ true := fun i h => no ⟨i,h⟩
        simp [w,n] at z
      obtain ⟨i,y⟩ := ex
      exact fun P o step => step (.inl i) (.inr r) ((reachEq x _).mpr (h i) P o step) y
def row (A : Trip p → Prop) (B : Copy p → Prop) : Prop :=
  0 < card A + card B →
   (∑ i,∑ j,if A i ∧ A j then w (x.arc (.follow i j)) else 0) +
   (∑ i,∑ r,if A i ∧ B r then w (x.arc (.charge i r)) + w (x.arc (.leave r i)) else 0)
      ≤ card A + card B - 1
theorem rowEq (P : Node p → Prop) :
 (0 < card P → (∑ i,∑ j, if P i ∧ P j then w (edge x i j) else 0) ≤ card P-1) ↔
 row x (fun i => P (.inl i)) (fun r => P (.inr r)) := by
  have zz : w false = 0 := by simp [w]
  have dist (a : Prop) [Decidable a] (u v : ℝ) :
      (if a then u+v else 0) = (if a then u else 0)+(if a then v else 0) := by
    by_cases h : a <;> simp [h]
  simp only [card,row,Fintype.sum_sum_type,edge,dist,zz,ite_self,Finset.sum_const_zero,add_zero,Finset.sum_add_distrib]
  have swap : (∑ r,∑ i, if P (.inr r) ∧ P (.inl i) then w (x.arc (.leave r i)) else 0) =
              (∑ i,∑ r, if P (.inl i) ∧ P (.inr r) then w (x.arc (.leave r i)) else 0) := by
    rw [Finset.sum_comm]
    simp only [and_comm]
  simp only [swap,add_assoc,add_left_comm,add_comm]
theorem allRow : cuts (edge x) ↔ ∀ A B,row x A B := by
  constructor
  · intro h A B
    exact (rowEq x (Sum.elim A B)).mp (h _)
  · intro h P
    exact (rowEq x P).mpr (h _ _)
theorem departEq (i : Trip p) : depart x i = 1 ↔
    (∑ j,w (x.arc (.follow i j))) + (∑ r,w (x.arc (.charge i r))) + w (x.arc (.finish i)) = 1 := by
  simp only [depart,cnt]; norm_cast
theorem balance (i : Trip p) : arrive x i = depart x i ↔
    w (x.arc (.start i)) + (∑ j,w (x.arc (.follow j i))) + (∑ r,w (x.arc (.leave r i))) =
    (∑ j,w (x.arc (.follow i j))) + (∑ r,w (x.arc (.charge i r))) + w (x.arc (.finish i)) := by
  simp only [arrive,depart,cnt,add_assoc,add_left_comm,add_comm];norm_cast
theorem cs (r : Copy p) : (∑ i,bit (x.arc (.leave r i))) ≤ 1 ↔
    (∑ i,w (x.arc (.leave r i))) ≤ 1 := by simp only [cnt];norm_cast
theorem ce (r : Copy p) : (∑ i,bit (x.arc (.leave r i))) = (∑ i,bit (x.arc (.charge i r))) ↔
    (∑ i,w (x.arc (.charge i r))) = (∑ i,w (x.arc (.leave r i))) := by
  simp only [cnt];norm_cast;exact eq_comm
variable (d : GInput p)
theorem fleet : ((∑ i, bit (x.arc (.start i))) = (∑ i,bit (x.arc (.finish i))) ∧
    (∑ i,bit (x.arc (.start i))) ≤ d.maxVehicles) ↔
    ((∑ i,w (x.arc (.start i))) = (∑ i,w (x.arc (.finish i))) ∧
    (∑ i,w (x.arc (.start i))) ≤ (d.maxVehicles:ℝ)) := by simp only [cnt];norm_cast
theorem rows (hd : legal d) : feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [submitted]
  constructor
  · rintro ⟨allow,t,c,f,m,b,r,follow,charge,leave,start,after,last⟩
    have a := (network x (fun i => (t i).2.1.trans (t i).1) c).mpr (fun i => (t i).2.2)
    have active (i : Trip p) (z : Copy p) (e : x.arc (.charge i z)=true) := by
      have h := (charge i z).2.2
      rw [if_pos e] at h
      exact h
    refine ⟨?_,fun i => (departEq x i).mp (t i).1,fun z => (cs x z).mp (c z).1,
      ⟨fun i => (balance x i).mp (t i).2.1,fun z => (ce x z).mp (c z).2⟩,
      (fleet x d).mp ⟨f,m⟩, (allRow x).mp a, ⟨fun i => ⟨(b _).1,(b _).2,r i⟩,fun z => b _⟩,
      fun i => ⟨fun j e => (follow i j e).2,fun z e => (active i z e).2.2⟩,
      fun j => ⟨start j,fun z => after z j⟩,last,fun i j e => (follow i j e).1,
      fun i z => ⟨(charge i z).1,(charge i z).2.1⟩,?_,?_,fun i z j h => leave i z j h.1 h.2⟩
    · intro i
      exact ⟨allow _,allow _,fun _ => allow _,fun h => by
        have nh := allow _ h;rw [hd.2.2.2.1] at nh;contradiction, fun z => ⟨allow _,allow _⟩⟩
    · intro i z e
      simpa only [if_neg e] using (charge i z).2.2
    · intro i z e
      exact ⟨(active i z e).1,by rw [(active i z e).2.1];ring⟩
  · rintro ⟨a,t,c,⟨u,v⟩,f,q,⟨b,b'⟩,g,l,fin,y,s,n,m,r⟩
    have cc := fun z => And.intro ((cs x z).mpr (c z)) ((ce x z).mpr (v z))
    have tt := fun i => (departEq x i).mpr (t i)
    have uu := fun i => (balance x i).mpr (u i)
    have path := (network x (fun i => (uu i).trans (tt i)) cc).mp ((allRow x).mpr q)
    obtain ⟨fj,fl⟩ := (fleet x d).mpr f
    refine ⟨?_,fun i => ⟨tt i,uu i,path i⟩,cc,fj,fl,?_,fun i => (b i).2.2,
      fun i j e => ⟨y i j e,(g i).1 j e⟩,?_,fun i z j e h => r i z j ⟨e,h⟩,
      fun i => (l i).1,fun z i => (l i).2 z,fin⟩
    · intro arc; cases arc with
      | start i => exact (a i).1
      | follow i j => exact (a i).2.2.1 j
      | charge i z => exact ((a i).2.2.2.2 z).1
      | leave z i => exact ((a i).2.2.2.2 z).2
      | finish i => exact (a i).2.1
    · rintro (i|z)
      · exact ⟨(b i).1,(b i).2.1⟩
      · exact b' z
    · intro i z
      refine ⟨(s i z).1,(s i z).2,?_⟩
      split
      · next e => exact ⟨(m i z e).1,by linarith [(m i z e).2],(g i).2 z e⟩
      · next e => exact n i z e
theorem cost (h : feasible d x) : (submitted p).value d x = (gold p).value d x := by
  dsimp only [submitted,gold,WholeReference.model]
  have z : ∀ i r, x.arc (.charge i r) ≠ true → x.chargeStart i r = 0 ∧ x.chargeEnd i r = 0 := by
    intro i r e
    simpa only [if_neg e] using (h.2.2.2.2.2.2.2.2.1 i r).2.2
  apply congrArg₂ (· + ·)
  · exact congrArg (fun v => d.fixed * v) (Finset.sum_congr rfl (fun i _ => cnt _))
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  by_cases e : x.arc (.charge i r)=true
  · simp only [if_pos e,chargeCost,max_comm,mul_comm]
  · simp [e,(z i r e).1,(z i r e).2]
end Chains
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x h => ⟨x,(Chains.rows x d hd).mp h,rfl,Chains.cost x d h⟩
  · exact fun d hd x h => ⟨x,(Chains.rows x d hd).mpr h,rfl,(Chains.cost x d ((Chains.rows x d hd).mpr h)).symm⟩
end
#print axioms Chains.cutLaw
#print axioms Chains.network
#print axioms fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check Chains.cutLaw
#check Chains.network
#check fullClaim
