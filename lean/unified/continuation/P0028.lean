import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open WholeReference
open scoped BigOperators
noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else 0
def waiting {p : Parameter} (d : Input p) (a : A p) (i : F a) : ℝ :=
  if d.truck a then 0 else 720 / (2*(d.freq a i : ℝ))
def maxWait {p : Parameter} (d : Input p) (a : A p) : ℝ :=
  Classical.epsilon (fun z : ℝ => (∃ i, z = waiting d a i) ∧ ∀ i, waiting d a i ≤ z)
def frequency {p : Parameter} (d : Input p) (x : Plan p) (a : A p) : ℝ :=
  ∑ i, (d.freq a i : ℝ) * bit (x.chooseFreq a i)
def loadOn {p : Parameter} (d : Input p) (x : Plan p) (a : A p) : ℝ :=
  ∑ k, ∑ l, if a ∈ d.path k l then x.volume k l else 0


def rows {p : Parameter} (d : Input p) (x : Plan p) : Prop :=

    (∀ a, (∑ i, bit (x.chooseFreq a i)) = 1 ∧ loadOn d x a ≤ d.perTrip a * frequency d x a) ∧
    (∀ k, (∑ l, x.volume k l) + x.outsideVolume k + x.rivalVolume k = d.demand k ∧
      0 ≤ x.outsideVolume k ∧ x.outsideVolume k ≤ d.demand k * bit (x.outsideChosen k) ∧
      d.outside k - x.marginalCost k ≤ d.outside k * (1-bit (x.outsideChosen k)) ∧
      0 ≤ x.marginalCost k ∧ x.marginalCost k ≤ d.outside k ∧
      (p.competitor k = true → x.marginalCost k ≤ d.rival k ∧ 0 ≤ x.rivalVolume k ∧
        x.rivalVolume k ≤ d.demand k * bit (x.rivalChosen k) ∧
        d.rival k - x.marginalCost k ≤ d.rival k * (1 - bit (x.rivalChosen k))) ∧
      (p.competitor k = false → x.rivalChosen k = false ∧ x.rivalVolume k = 0)) ∧
    (∀ k l,
      let path := d.path k l
      let wait := (path.map (fun a => ∑ i, waiting d a i * bit (x.chooseFreq a i))).sum
      let upper := (path.map (maxWait d)).sum
      let cost := d.timeValue k * (d.travel k l + wait) + d.reliabilityValue k * d.unreliable k l
      let m := d.outside k + d.timeValue k * (d.travel k l + upper) + d.reliabilityValue k * d.unreliable k l
      0 ≤ x.volume k l ∧ x.volume k l ≤ d.demand k * bit (x.selected k l) ∧
      0 ≤ x.price k l ∧ x.price k l ≤ d.outside k ∧ 0 ≤ x.price k l + cost - x.marginalCost k ∧
      x.price k l + cost - x.marginalCost k ≤ m * (1 - bit (x.selected k l)) ∧
      d.travel k l + wait ≤ d.deadline k + (d.travel k l + upper) * (1 - bit (x.selected k l))) ∧
    (∀ k l a i, if a ∈ d.path k l ∧ d.truck a = false then
      0 ≤ x.assigned k l a i ∧ x.assigned k l a i ≤ x.volume k l ∧
      x.assigned k l a i ≤ d.demand k * bit (x.chooseFreq a i) ∧
      x.volume k l - d.demand k * (1-bit (x.chooseFreq a i)) ≤ x.assigned k l a i
      else x.assigned k l a i = 0)

def obj {p : Parameter} (d : Input p) (x : Plan p) := 
    (∑ k, (d.demand k * x.marginalCost k - d.outside k*x.outsideVolume k - d.rival k*x.rivalVolume k)) -
    (∑ k, ∑ l, (d.timeValue k*d.travel k l + d.reliabilityValue k*d.unreliable k l + d.variableCost k l)*x.volume k l) -
    (∑ k, ∑ l, ∑ a, ∑ i, (d.timeValue k+d.waitCost)*waiting d a i*x.assigned k l a i) -
    (∑ a, (d.fixedCost a * frequency d x a + d.idlePenalty*(d.perTrip a * frequency d x a - loadOn d x a)))

theorem listed {n : Nat} (l : List (Fin n)) (f : Fin n → ℝ) (h : l.Nodup) :
    (∑ i, (if i ∈ l then (1:ℝ) else 0)*f i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp h
    have eqn (i : Fin n) :
        (if i ∈ j::l then (1:ℝ) else 0)*f i =
        (if i = j then f i else 0)+(if i ∈ l then (1:ℝ) else 0)*f i := by
      by_cases he : i = j
      · subst i; simp [hj]
      · simp [he]
    simp only [eqn,Finset.sum_add_distrib,ih hn]
    simp

theorem single (b : Bool) {v u : ℝ} (hu : 0 ≤ u) (hv : v ≤ u * bit b) : v ≤ u := by
  cases b <;> simp [bit] at hv <;> first | assumption | exact hv.trans hu
theorem cost (b : Bool) {c m : ℝ} (hm : 0 ≤ m) (hc : m ≤ c) :
    c - m ≤ c * (1-bit b) ↔ (b = true → m = c) := by
  cases b
  · simp [bit,hm]
  · simp [bit]; exact ⟨fun h => le_antisymm hc h,fun he => he.ge⟩

theorem bindRow (P : Prop) [Decidable P] (t a : Bool) (v u z : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v ∧ v ≤ u) :
    (if P ∧ t = false then
      0 ≤ z ∧ z ≤ v ∧ z ≤ u * bit a ∧ v-u*(1-bit a) ≤ z
     else z = 0) ↔
     (let c := (if P then (1:ℝ) else 0) * (if t then (0:ℝ) else 1)
      0 ≤ z ∧ z ≤ u ∧ z ≤ u*c ∧ z ≤ v ∧ z ≤ u*bit a ∧
        z ≥ v-u*(1-bit a)-u*(1-c)) := by
  have e0 : (0 ≤ z ∧ z ≤ u ∧ z ≤ 0 ∧ z ≤ v ∧ z ≤ u*bit a ∧
      z ≥ v-u*(1-bit a)-u) ↔ z = 0 := by
    refine ⟨fun h => le_antisymm h.2.2.1 h.1,?_⟩
    intro he; subst z
    refine ⟨le_rfl,hu,le_rfl,hv.1,?_,?_⟩ <;>
      cases a <;> simp [bit] <;> linarith [hv.2]
  by_cases hp : P ∧ t = false
  · simp only [hp.1,hp.2,if_true, Bool.false_eq_true,if_false,
       one_mul,sub_self,mul_zero,sub_zero,true_and,ge_iff_le,mul_one]
    exact ⟨fun h => ⟨h.1,h.2.1.trans hv.2,h.2.1.trans hv.2,h.2⟩,
      fun h => ⟨h.1,h.2.2.2⟩⟩
  · have hz : (if P then (1:ℝ) else 0) * (if t then 0 else 1) = 0 := by
      by_cases h : P <;> cases t <;> simp_all only [if_true,if_false,
         Bool.false_eq_true,one_mul,zero_mul,and_true,not_true_eq_false]
    simp only [if_neg hp,hz,mul_zero,mul_one,sub_zero,e0]

variable {p : Parameter} (d : Input p) (x : Plan p)
theorem waitEq (a : A p) (j : F a) :
    (if d.truck a then (0:ℝ) else 1) * (720/(2*(d.freq a j : ℝ))) = waiting d a j := by
  cases ht : d.truck a <;> simp [waiting,ht]
theorem loadEq (a : A p) (k : K p) (l : L k) :
    (if a ∈ d.path k l then (1:ℝ) else 0) * x.volume k l =
    if a ∈ d.path k l then x.volume k l else 0 := by simp [ite_mul]
theorem supEq (hd : (model p).accepts d) (a : A p) :
    sSup (Set.range (waiting d a)) = maxWait d a := by
  have ex : ∃ m, (∃ i, m = waiting d a i) ∧ ∀ i, waiting d a i ≤ m := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (waiting d a)
      ⟨⟨0,(hd.1 a).1⟩,Finset.mem_univ _⟩
    exact ⟨_,⟨i,rfl⟩,fun j => hi j (Finset.mem_univ _)⟩
  have hm : (∃ i, maxWait d a = waiting d a i) ∧ ∀ i, waiting d a i ≤ maxWait d a :=
    Classical.epsilon_spec ex
  obtain ⟨i,hi⟩ := hm.1
  have hm' : maxWait d a ∈ Set.range (waiting d a) := ⟨i,hi.symm⟩
  have hu : ∀ x ∈ Set.range (waiting d a), x ≤ maxWait d a := by
    rintro _ ⟨j,rfl⟩
    exact hm.2 j
  exact le_antisymm (csSup_le ⟨_,hm'⟩ hu) (le_csSup ⟨maxWait d a,hu⟩ hm')

theorem agree (hd : (model p).accepts d) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  have hdemand k := (hd.2 k).2.2.1.le
  have hn (k : K p) (l : L k) : (d.path k l).Nodup := by
    have h := ((hd.2 k).2.1 _).mp ⟨l,rfl⟩
    exact List.Nodup.of_map d.head (List.nodup_cons.mp h.2).2
  have conv (k : K p) (l : L k) (f : A p → ℝ) := listed (d.path k l) f (hn k l)
  have reord (a : A p) (i : F a) :
      (if x.chooseFreq a i then (1:ℝ) else 0) * waiting d a i =
        waiting d a i * bit (x.chooseFreq a i) := mul_comm _ _
  change rows d x ↔ _
  unfold rows submitted
  simp only [div_one,waitEq,supEq d hd,loadEq,reord,conv,add_assoc]
  constructor
  · rintro ⟨fr,v,path,ass⟩
    have bound k l := single (x.selected k l) (hdemand k) (path k l).2.1
    have rv (k : K p) : 0 ≤ x.rivalVolume k ∧
        x.rivalVolume k ≤ d.demand k*bit (x.rivalChosen k) ∧
        (x.rivalChosen k = true → x.marginalCost k = d.rival k) := by
      obtain ⟨_,_,_,_,hm,_,yes,no⟩ := v k
      cases he : p.competitor k
      · rw [(no he).1,(no he).2]; simp [bit]
      · obtain ⟨u,b,c,g⟩ := yes he
        exact ⟨b,c,(cost _ hm u).mp g⟩
    refine ⟨fun a => (fr a).1,fun a => (fr a).2,
      fun k l => ⟨(path k l).1,bound k l⟩,?_,
      fun k => ⟨(rv k).1,single _ (hdemand k) (rv k).2.1⟩,fun k => (v k).1,
      fun k l => (path k l).2.1,fun k => (v k).2.2.1,fun k => (rv k).2.1,
      ?_,?_,fun k => (rv k).2.2,
      fun k l => ⟨(path k l).2.2.1,(path k l).2.2.2.1⟩,?_,?_,
      fun k l => (path k l).2.2.2.2,?_⟩
    · exact fun k => ⟨(v k).2.1,single _ (hdemand k) (v k).2.2.1⟩
    · intro k h
      exact ((v k).2.2.2.2.2.2.2 (Bool.eq_false_iff.mpr h)).1
    · intro k
      obtain ⟨_,_,_,h,a,b,_⟩ := v k
      exact (cost _ a b).mp h
    · exact fun k => ⟨(v k).2.2.2.2.1,(v k).2.2.2.2.2.1⟩
    · exact fun k ht => ((v k).2.2.2.2.2.2.1 ht).1
    · intro k l a i
      exact (bindRow _ _ _ _ _ _ (hdemand k) ⟨(path k l).1,bound k l⟩).mp (ass k l a i)
  · rintro ⟨freq,load,v,o,r,eq,uv,uo,ur,no,co,cr,pr,mo,mr,path,ass⟩
    refine ⟨fun a => ⟨freq a,load a⟩,?_,
      fun k l => ⟨(v k l).1,uv k l,(pr k l).1,(pr k l).2,path k l⟩,?_⟩
    · intro k
      refine ⟨eq k,(o k).1,uo k,(cost _ (mo k).1 (mo k).2).mpr (co k),
        (mo k).1,(mo k).2,?_,?_⟩
      · intro h
        exact ⟨mr k h,(r k).1,ur k,(cost _ (mo k).1 (mr k h)).mpr (cr k)⟩
      · intro h
        have hv := no k (by simp [h])
        have hu := ur k
        rw [hv] at hu
        simp at hu
        exact ⟨hv,le_antisymm hu (r k).1⟩
    · intro k l a i
      exact (bindRow _ _ _ _ _ _ (hdemand k) (v k l)).mpr (ass k l a i)

theorem values : (model p).value d x = (submitted p).value d x := by
  change obj d x = _
  unfold obj submitted
  simp only [div_one,waitEq,loadEq,Finset.sum_add_distrib,mul_assoc,sub_add_eq_sub_sub]
  rfl

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d hd x h
    exact ⟨x,(agree d x hd).mp h,rfl,(values d x).symm⟩
  · intro d hd x h
    exact ⟨x,(agree d x hd).mpr h,rfl,values d x⟩
#print axioms verified
