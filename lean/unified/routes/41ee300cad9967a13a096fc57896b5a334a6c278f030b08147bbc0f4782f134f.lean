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
set_option maxHeartbeats 5000000
namespace Dock
variable {p : GParam} (d : GInput p) (u : PortPlan p) (i : Ship p) (y : Response p i)
def allowed := ∀ i t q,u.crane i t q = true → d.allowed i q = true
def canon (d : GInput p) (u : PortPlan p) : PortPlan p :=
  {u with crane := fun i t q => if d.allowed i q then u.crane i t q else false}
def plan (d : GInput p) (x : GPlan p) : GPlan p := ⟨canon d x.port,x.response⟩
theorem clear (h : portOk d u) : portOk d (canon d u) ∧ allowed d (canon d u) := by
  have eq : cranes d (canon d u) = cranes d u := by
    funext i t; apply Finset.sum_congr rfl
    intro q _;cases e : d.allowed i q <;> simp [e,canon]
  have ee : craneHours d (canon d u) = craneHours d u := by
    funext i t; apply Finset.sum_congr rfl
    intro q _;cases e : d.allowed i q <;> simp [e,canon]
  unfold portOk
  rw [eq,ee]
  refine ⟨⟨h.1,h.2.1,h.2.2.1,?_,h.2.2.2.2⟩,?_⟩
  · intro t q
    apply le_trans _ (h.2.2.2.1 t q)
    apply Finset.sum_le_sum
    intro j _
    cases a : d.allowed j q <;> cases b : u.crane j t q <;> norm_num [canon,bit,a,b]
  · intro j t q h
    by_contra e;simp [canon,e] at h
def hh (t : Hour p) : ℝ :=
  if d.shoreReady i = true ∧ d.shoreAvailable (u.berth i) = true ∧ y.powerHour t = true ∧
     u.start i ≤ (t.val:ℝ) ∧ (t.val:ℝ) < u.finish i then 1 else 0
def arr : ℝ := d.eta i + ∑ g,d.distance i g * (1 / y.speed g - 1 / d.referenceSpeed i g)
def ok : Prop := (∀ g,0 < y.speed g ∧ d.minSpeed i g ≤ y.speed g ∧ y.speed g ≤ d.maxSpeed i g) ∧
   0 ≤ arr d i y ∧ arr d i y ≤ u.start i ∧ (∑ t,hh d u i y t) ≤ u.finish i - u.start i
def bill : ℝ :=
  (∑ g,(d.mainFuel i g * (y.speed g / d.scaleSpeed i)^3 + d.auxFuel i g) *
    d.fuelPrice i g * d.distance i g / y.speed g) +
    d.portFuelRate i * ((u.start i - arr d i y) + (u.finish i - u.start i) - (∑ t,hh d u i y t)) +
    d.electricPower i * (∑ t,d.tariff t * hh d u i y t) +
    d.baseFee i * (if (∑ t,hh d u i y t) < d.threshold then 1 else d.discount)
theorem shore : hh d u i y = shoreHour d u i y := by
  funext t
  by_cases h : y.powerHour t = true <;> simp [h,hh,shoreHour,bit,and_assoc,and_left_comm,and_comm]
theorem ar : arr d i y = arrival d i y := by simp [arr,arrival,one_div]
theorem condition (hd : legal d) : ok d u i y ↔ responseOk d u i y := by
  unfold ok responseOk
  rw [ar,shore]
  apply and_congr_left
  intro _
  exact forall_congr' fun g => ⟨fun a => a.2, fun a => ⟨lt_of_lt_of_le (hd.2 i g).2.2.2.2.2.1 a.1,a⟩⟩
theorem fee : bill d u i y = companyCost d u i y := by
  unfold bill companyCost
  rw [ar,shore,Finset.mul_sum]
  have a : (∑ t,d.electricPower i * (d.tariff t * shoreHour d u i y t)) =
      (∑ t,d.tariff t * d.electricPower i * shoreHour d u i y t) := by
    apply Finset.sum_congr rfl; intro; intro;ring
  rw [a]
  have b : (∑ g,(d.mainFuel i g * (y.speed g / d.scaleSpeed i)^3 + d.auxFuel i g) *
    d.fuelPrice i g * d.distance i g / y.speed g) =
    ∑ g,d.fuelPrice i g * (d.mainFuel i g * (y.speed g / d.scaleSpeed i)^3 + d.auxFuel i g) *
    d.distance i g / y.speed g := by
    apply Finset.sum_congr rfl; intro;intro;ring
  rw [b]
  dsimp only
  by_cases e : (∑ t,shoreHour d u i y t) < d.threshold <;> simp only [e,if_true,if_false] <;> ring
variable (z : (i : Ship p) → Response p i)
theorem sep (h : ∀ i,responseOk d u i (z i)) :
  (∀ c (v : (i : Ship p) → Response p i),
    (∀ i,d.company i = c → responseOk d u i (v i)) → ownerBill d u z c ≤ ownerBill d u v c) ↔
  (∀ i (v : Response p i),responseOk d u i v → companyCost d u i (z i) ≤ companyCost d u i v) := by
  constructor
  · intro opt j v hv
    let g := Function.update z j v
    have a := opt (d.company j) g (by
      intro k _
      by_cases e : k=j
      · subst k;simpa [g] using hv
      · simpa [g,e] using h k)
    unfold ownerBill at a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),← Finset.add_sum_erase _ (fun i =>
        if d.company i = d.company j then companyCost d u i (g i) else 0) (Finset.mem_univ j)] at a
    have e : (∑ i in Finset.univ.erase j,if d.company i = d.company j then companyCost d u i (g i) else 0) =
        ∑ i in Finset.univ.erase j,if d.company i = d.company j then companyCost d u i (z i) else 0 := by
      apply Finset.sum_congr rfl;intro k hk;simp [g,(Finset.mem_erase.mp hk).1]
    rw [e] at a
    simpa [g] using (le_of_add_le_add_right a)
  · intro opt c v hv
    apply Finset.sum_le_sum
    intro k _
    by_cases e : d.company k = c
    · simpa only [if_pos e] using opt k _ (hv k e)
    · simp [e]
theorem best (hd : legal d) (h : ∀ i,responseOk d u i (z i)) :
  (∀ c (v : (i : Ship p) → Response p i),
    (∀ i,d.company i = c → responseOk d u i (v i)) → ownerBill d u z c ≤ ownerBill d u v c) ↔
  (∀ i (w : Fin (p.legs i) → ℝ) (g : Hour p → Bool), ok d u i ⟨w,g⟩ → bill d u i (z i) ≤ bill d u i ⟨w,g⟩) := by
  rw [sep d u z h]
  simp only [condition _ _ _ _ hd,fee]
  exact ⟨fun a i w g => a i ⟨w,g⟩,fun a i y => a i y.speed y.powerHour⟩
variable (x : GPlan p)
theorem rows (hd : legal d) : (feasible d x ∧ allowed d x.port) ↔ (submitted p).feasible d x := by
  have cr (a : allowed d x.port) (i : Ship p) (t : Hour p) : cranes d x.port i t =
      ∑ q : Count p,(q.val + 1:ℝ) * bit (x.port.crane i t q) := by
    apply Finset.sum_congr rfl;intro q _
    by_cases e : d.allowed i q=true
    · exact if_pos e
    · have f : x.port.crane i t q ≠ true := fun h => e (a i t q h)
      simp [e,f,bit]
  have hr (a : allowed d x.port) (i : Ship p) (t : Hour p) : craneHours d x.port i t =
      ∑ q : Count p,bit (x.port.crane i t q) := by
    apply Finset.sum_congr rfl;intro q _
    by_cases e : d.allowed i q=true
    · exact if_pos e
    · have f : x.port.crane i t q ≠ true := fun h => e (a i t q h)
      simp [e,f,bit]
  dsimp only [submitted]
  simp only [and_assoc]
  constructor
  · rintro ⟨⟨⟨m,l,b,c,n,w,s,f⟩,y,r⟩,a⟩
    simp only [cr a,hr a] at n w s
    exact ⟨fun i => ⟨(m i).1,(m i).2.1,(m i).2.2.1⟩,fun i => (m i).2.2.2,b,l,
      fun i j u t g h => f i j u t g h.1 h.2,fun t q => ⟨c t q,fun i => a i t q⟩,
      n,w,s,fun i => (condition d _ _ _ hd).mpr (y i),(best d x.port x.response hd y).mp r⟩
  · rintro ⟨m,k,b,l,f,c,n,w,s,y,r⟩
    have a : allowed d x.port := fun i t q => (c t q).2 i
    have z : ∀ i,responseOk d x.port i (x.response i) := fun i => (condition d _ _ _ hd).mp (y i)
    refine ⟨⟨⟨fun i => ⟨(m i).1,(m i).2.1,(m i).2.2,k i⟩,l,b,fun t q => (c t q).1,?_,?_,?_,
      fun i j u t g h e => f i j u t g ⟨h,e⟩⟩,z,(best d x.port x.response hd z).mpr r⟩,a⟩
    · simp only [cr a];exact n
    · simp only [cr a,hr a];exact w
    · simp only [hr a];exact s
def observable (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { gold p with observe := fun d x => plan d x }
theorem cost : (submitted p).value d x = (gold p).value d x := by
  dsimp only [submitted,gold,WholeReference.model,bit];simp only [max_comm]
theorem fix (a : allowed d x.port) : plan d x = x := by
  have e : (fun i t q => if d.allowed i q then x.port.crane i t q else false) = x.port.crane := by
    funext i t q
    by_cases b : x.port.crane i t q = true
    · simp [a i t q b]
    · simp [b]
  unfold plan canon
  rw [e]
end Dock
open Dock
theorem fullClaim : ∀ p, PlanGraph.Equivalent (observable p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    change feasible d x at h
    obtain ⟨v,a⟩ := clear d x.port h.1
    exact ⟨plan d x,(rows d _ hd).mp ⟨⟨v,h.2⟩,a⟩,rfl,cost d (plan d x)⟩
  · intro d hd x h
    obtain ⟨v,a⟩ := (rows d x hd).mpr h
    exact ⟨x,v,Dock.fix d x a,(cost d x).symm⟩
end
#print axioms Dock.sep
#print axioms Dock.clear
#print axioms fullClaim

#check Dock.sep
#check Dock.clear
#check fullClaim
