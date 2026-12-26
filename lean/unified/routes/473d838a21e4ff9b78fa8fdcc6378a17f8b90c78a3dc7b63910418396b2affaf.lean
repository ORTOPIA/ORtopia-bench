import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
open AgreedTourCount Dispatch Finset
variable {p : Parameter}
def referenceFor (p : Parameter) (c : C p) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  observe := fun _ x => x
  value := fun d a => ∑ t ∈ a, treeCost d t
  sense := .min
  accepts := fun d => 0 < d.secondCapacity ∧ d.secondCapacity < d.firstCapacity ∧
    (∑ o, d.mass o) = 1 ∧ (∀ o, 0 ≤ d.mass o) ∧ ∃ q, 0 < q ∧ scan d q
  feasible := fun d a => (∀ t ∈ a, valid d t) ∧ (∀ i, (∑ t ∈ a, visits t i)=1) ∧
    ∃ q n, 0 < q ∧ scan d q ∧ ceiling ((p.customers:ℝ)*mean d c/((theta d:ℝ)*q)) n ∧ n ≤ a.card
theorem bridge (d : Input p) (c : C p) (x : Tree p → Bool) :
    (original p c).feasible d x ↔ (referenceFor p c).feasible d (select d x) := by
  have size : (∑ t ∈ choices d,if x t=true then (1:Nat) else 0)=(select d x).card := by
    rw [← sum_filter]; simp [select]
  have val : (∑ _ : C p,mean d c) = (p.customers:ℝ)*mean d c := by simp [C]
  simp only [original,coverage,size,lower,val,referenceFor]
  constructor
  · rintro ⟨k,n,⟨q,a,b,v⟩,u⟩
    exact ⟨fun t ht => (available d t).mp (mem_filter.mp ht).1,k,q,n,a,b,v,u⟩
  · rintro ⟨_,k,q,n,a,b,v,u⟩
    exact ⟨k,n,⟨q,a,b,v⟩,u⟩
theorem expanded (p : Parameter) (c : C p) :
    PlanGraph.Equivalent (referenceFor p c) (original p c) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ a ha
    have e := recover (a:=a) (d:=d) ha.1
    have q := bridge d c (encode a)
    have u := cost d c (encode a)
    rw [e] at q u
    exact ⟨encode a,q.mpr ha,e,u⟩
  · intro d _ x hx
    exact ⟨select d x,(bridge d c x).mp hx,rfl,(cost d c x).symm⟩
abbrev q : Parameter := ⟨1,1,2,1⟩
def d : Input q := ⟨5,4,1,fun _ => 1,fun _ c => if c.val=0 then 1 else 3,fun _ => 1⟩
def a : Tree q := ⟨0,[(0,{[0,1]})]⟩
theorem sc : scan d 4 := by
  have total : quantity d univ = 4 := by
    norm_num [quantity,mean,d,q,C,O,Fin.sum_univ_one,Fin.sum_univ_two]
    all_goals try rw [Fin.sum_univ_two]
    all_goals norm_num [d,q,C,O]
  constructor
  · refine ⟨0,by simpa using total.symm,⟨univ,total,?_⟩,by simp⟩
    norm_num [probability,d,q,O,C,Fin.sum_univ_one,Fin.sum_univ_two]
    all_goals try rw [Fin.sum_univ_two]
    all_goals norm_num [d,q,C,O]
  · intro s hs
    have le : quantity d s ≤ quantity d univ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ s)
      intro j _ _
      simp [mean,d,q,O,Fin.sum_univ_one]
      split <;> norm_num
    exact (not_le.mpr hs (le.trans total.le)).elim
theorem inputOK : (referenceFor q 0).accepts d := by
  refine ⟨by decide,by decide,?_,?_,4,by norm_num,sc⟩
  · simp [d,q,O,Fin.sum_univ_one]
  · intro _
    exact zero_le_one
theorem chosen : (referenceFor q 0).feasible d ({a} : Plan q) := by
  have once : ∀ c, visits a c=1 := by
    intro c
    fin_cases c <;> norm_num [visits,a]
  refine ⟨?_,by simpa only [sum_singleton] using once,4,1,by norm_num,sc,?_,by simp⟩
  · intro t ht
    obtain rfl := mem_singleton.mp ht
    refine ⟨by simp [a],by simp [a],?_,fun c => (once c).le,?_⟩
    · norm_num [a,theta,d]
    · intro b hb r hr
      simp [a] at hb
      subst b
      simp at hr
      subst r
      norm_num [probability,d,q,C,O,Fin.sum_univ_one]
  · norm_num [ceiling,d,theta,mean,q,C,O,Fin.sum_univ_one]
theorem typedGap : ¬ PlanGraph.Equivalent (referenceFor q 0) (submitted q) := by
  intro eq
  obtain ⟨⟨x,k,b,n,f⟩,h,obs,_⟩ := (eq.2 d inputOK {a} _).mp ⟨({a} : Plan q),chosen,rfl,rfl⟩
  change x = {a} at obs
  subst x
  obtain ⟨cap,_,_,_,_,_,hc,_,hn⟩ := h
  have hb : (b:ℝ) * 4 ≤ 5 := cap.2.1
  have low := (hc.2.2 (1 : C q)).2
  norm_num [d,q,C,O,Fin.sum_univ_one,Fin.sum_univ_two] at low
  try rw [Fin.sum_univ_two] at low
  try norm_num [q,d] at low
  change n ≤ ({a} : Plan q).card at hn
  rw [card_singleton] at hn
  have bn : b * 4 ≤ 5 := by exact_mod_cast hb
  have le : (n:ℝ)*b ≤ 1 := by
    have : n * b ≤ 1 := by
      have bh : b ≤ 1 := by omega
      simpa using Nat.mul_le_mul hn bh
    exact_mod_cast this
  clear * - low le
  nlinarith [show (0:ℝ) ≤ (n:ℝ)*b*k by positivity]
#print axioms R14.typedGap
#check R14.typedGap

end R14
end
#print axioms R14.expanded
#check R14.expanded

