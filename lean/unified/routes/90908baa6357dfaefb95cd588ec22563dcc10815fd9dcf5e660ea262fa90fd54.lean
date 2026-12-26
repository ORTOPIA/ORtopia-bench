import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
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
open scoped BigOperators
namespace Seasonal
variable {p : GParam}
structure Laws (d : GInput p) : Prop where
  maskHistory : ∀ t a b, d.history t a b =
    d.history t (fun i => if i < t then a i else 0) (fun i => i < t ∧ b i)
  mono : ∀ a b, d.almostSure a → (∀ w, a w → b w) → d.almostSure b
  meet : ∀ a b, d.almostSure a → d.almostSure b → d.almostSure (fun w => a w ∧ b w)
  congr : ∀ f g, d.almostSure (fun w => f w = g w) → d.expect f = d.expect g
  atomless : ∀ q : p.Omega → Nat → ℝ,
    (∀ w v t, (∀ i, i < t → d.uniformDraw w i = d.uniformDraw v i) → q w t = q v t) →
    d.almostSure (fun w => ∀ i, d.uniformDraw w i ≠ q w i)
  linear : ∀ n (f : Nat → p.Omega → ℝ),
    d.expect (fun w => ∑ i : Fin n, f i.val w) = ∑ i : Fin n, d.expect (f i.val)

theorem blocks (n m : Nat) (f : Nat → ℝ) :
    (∑ i : Fin (n*m), f i.val) = ∑ j : Fin n, ∑ i : Fin m, f (j.val*m+i.val) := by
  induction n with
  | zero => rw [Nat.zero_mul]; simp
  | succ n ih =>
    rw [Nat.succ_mul,Fin.sum_univ_add,Fin.sum_univ_castSucc]
    exact congrArg (fun z => z + ∑ i : Fin m, f (n*m+i.val)) ih

theorem price (d : GInput p) (h : Laws d) (x : GPlan p) :
    (submitted p).value d x = (gold p).value d x := by
  let f := fun i w => if x.sold w i then x.quoted w i else (0 : ℝ)
  exact (h.linear (p.nSeason*p.nPeriod) f).trans
    (blocks p.nSeason p.nPeriod (fun i => d.expect (f i)))

theorem sound (d : GInput p) (ha : (gold p).accepts d) (h : Laws d) (x : GPlan p)
    (hx : (submitted p).feasible d x) : (gold p).feasible d x := by
  obtain ⟨b,i,q,r,s⟩ := hx
  have m := ha.2.1
  have dec (t : Nat) : ∃ k : Nat, ∃ j : Fin p.nPeriod, k*p.nPeriod + j.val = t :=
    ⟨t/p.nPeriod,⟨t%p.nPeriod,Nat.mod_lt _ m⟩,by rw [Nat.mul_comm]; exact Nat.div_add_mod t _⟩
  have quote (w : p.Omega) (t : Nat) :
      x.quoted w t = x.rule (d.history t (fun u => if u < t then x.quoted w u else 0)
        (fun u => u < t ∧ x.sold w u)) := by
    obtain ⟨k,j,rfl⟩ := dec t
    exact (q w k j).trans (congrArg x.rule (h.maskHistory _ _ _))
  let cut := fun w t => d.link (d.intercept + d.slope*x.quoted w t)
  have past (w v : p.Omega) (t : Nat) (obs : ∀ i, i < t → d.uniformDraw w i = d.uniformDraw v i) :
      x.stock w t = x.stock v t ∧ ∀ j, j < t →
      x.quoted w j = x.quoted v j ∧ (x.sold w j ↔ x.sold v j) := by
    induction t with
    | zero => exact ⟨(i w).trans (i v).symm,fun j hj => False.elim (by omega)⟩
    | succ t ih =>
      obtain ⟨st,pr⟩ := ih (fun j hj => obs j (by omega))
      have qt : x.quoted w t = x.quoted v t := by
        rw [quote w t,quote v t]
        congr 2
        · funext j; split
          · next hj => exact (pr j hj).1
          · rfl
        · funext j; apply propext; by_cases hj : j < t
          · simp only [hj,true_and,(pr j hj).2]
          · simp [hj]
      have sale : x.sold w t ↔ x.sold v t := by
        obtain ⟨k,j,e⟩ := dec t
        have u := r w k j
        have a := r v k j
        rw [e] at u a
        rw [u,a,st,qt,obs t (by omega)]
      constructor
      · obtain ⟨k,j,e⟩ := dec t
        have u := s w k j
        have a := s v k j
        rw [e] at u a
        rw [u,a,st,sale]
      · intro j hj
        by_cases e : j = t
        · subst j; exact ⟨qt,sale⟩
        · exact pr j (by omega)
  have nonatom : d.almostSure (fun w => ∀ i, d.uniformDraw w i ≠ cut w i) := by
    apply h.atomless cut
    intro w v t a
    have pr := (past w v t a).2
    dsimp only [cut]
    rw [quote w t,quote v t]
    have a1 : (fun u => if u < t then x.quoted w u else 0) =
        (fun u => if u < t then x.quoted v u else 0) := by
      funext u; split
      · next hu => exact (pr u hu).1
      · rfl
    have a2 : (fun u => u < t ∧ x.sold w u) = (fun u => u < t ∧ x.sold v u) := by
      funext u; apply propext; by_cases hu : u < t
      · simp only [hu,true_and,(pr u hu).2]
      · simp [hu]
    rw [a1,a2]
  refine ⟨b,fun w t _ => quote w t,h.mono _ _ nonatom ?_⟩
  intro w hn k
  constructor
  · cases k.val with
    | zero => simpa using i w
    | succ n =>
      let j : Fin p.nPeriod := ⟨p.nPeriod-1,by omega⟩
      have e : j.val.succ = p.nPeriod := by dsimp [j]; omega
      have u := s w n j
      rw [if_pos e] at u
      rw [Nat.succ_mul]
      rw [← Nat.add_succ,e] at u
      exact u
  · intro j
    constructor
    · have v := hn (k.val*p.nPeriod+j.val)
      dsimp only [cut] at v
      rw [r w k.val j]
      exact and_congr_right (fun _ => ⟨fun l => lt_of_le_of_ne l v,le_of_lt⟩)
    · intro a
      have u := s w k.val j
      rw [if_neg (ne_of_lt a)] at u
      split at u
      · next e => simpa only [if_pos e] using u
      · next e => simpa only [if_neg e,Nat.sub_zero] using u

def path (d : GInput p) (r : p.Hist → ℝ) (w : p.Omega) (n : Nat) : ℝ × Prop × Nat :=
  let q := r (d.history n
    (fun i => if h : i < n then (path d r w i).1 else 0)
    (fun i => if h : i < n then (path d r w i).2.1 else False))
  let s := if hn : 0 < n then
     let u := path d r w (n-1)
     if ((n-1)%p.nPeriod).succ = p.nPeriod then d.capacity
     else if u.2.1 then u.2.2 - 1 else u.2.2
    else d.capacity
  (q, s > 0 ∧ d.uniformDraw w n ≤ d.link (d.intercept + d.slope*q),s)
termination_by n

def build (d : GInput p) (r : p.Hist → ℝ) : GPlan p :=
  ⟨r,fun w n => (path d r w n).1,fun w n => (path d r w n).2.1,
    fun w n => (path d r w n).2.2⟩

theorem generated (d : GInput p) (h : Laws d) (r : p.Hist → ℝ)
    (b : ∀ i, d.low ≤ r i ∧ r i ≤ d.high) :
    (submitted p).feasible d (build d r) := by
  refine ⟨b,?_,?_,?_,?_⟩
  · intro w
    change (path d r w 0).2.2 = _
    rw [path]
    simp
  · intro w k j
    generalize k*p.nPeriod+j.val = n
    dsimp only [build]
    rw [h.maskHistory n]
    conv => lhs; rw [path]
    dsimp only
    congr 2
    · funext i; by_cases hi : i < n <;> simp [hi]
  · intro w k j
    generalize k*p.nPeriod+j.val = n
    dsimp only [build]
    rw [path]
  · intro w k j
    have e : (k*p.nPeriod+j.val)%p.nPeriod = j.val := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
    dsimp only [build]
    conv => lhs; rw [path]
    simp only [Nat.succ_pos,dif_pos,Nat.succ_sub_one,e]

theorem unique (d : GInput p) (h : Laws d) (x y : GPlan p)
    (hx : (gold p).feasible d x) (hy : (gold p).feasible d y) (r : x.rule=y.rule) :
    (gold p).value d x = (gold p).value d y := by
  simp only [gold,WholeReference.model]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply h.congr
  refine h.mono _ _ (h.meet _ _ hx.2.2 hy.2.2) ?_
  rintro w ⟨a,b⟩
  have bound (l : Fin p.nSeason) (s : Fin p.nPeriod) :
      l.val*p.nPeriod+s.val < p.nSeason*p.nPeriod := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right p.nPeriod l.isLt)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left s.isLt _
  have agree (t : Nat) (ht : t < p.nSeason*p.nPeriod) :
      x.quoted w t = y.quoted w t ∧ (x.sold w t ↔ y.sold w t) ∧ x.stock w t = y.stock w t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have pr (i : Nat) (hi : i < t) := ih i hi (lt_trans hi ht)
      have p1 : (fun i => if i < t then x.quoted w i else 0) =
          (fun i => if i < t then y.quoted w i else 0) := by
        funext i; split
        · next hi => exact (pr i hi).1
        · rfl
      have p2 : (fun i => i < t ∧ x.sold w i) = (fun i => i < t ∧ y.sold w i) := by
        funext i; apply propext; by_cases hi : i < t
        · simp only [hi,true_and,(pr i hi).2.1]
        · simp [hi]
      have q : x.quoted w t = y.quoted w t := by rw [hx.2.1 w t ht,hy.2.1 w t ht,r,p1,p2]
      have mp : 0 < p.nPeriod := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at ht; omega)
      let l : Fin p.nSeason := ⟨t/p.nPeriod,(Nat.div_lt_iff_lt_mul mp).mpr ht⟩
      let s : Fin p.nPeriod := ⟨t%p.nPeriod,Nat.mod_lt _ mp⟩
      have e : l.val*p.nPeriod+s.val = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t _
      have st : x.stock w t = y.stock w t := by
        by_cases f : s.val = 0
        · rw [f,Nat.add_zero] at e
          rw [← e,(a l).1,(b l).1]
        · let u : Fin p.nPeriod := ⟨s.val-1,lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩
          have ue : u.val+1 = s.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero f)
          have i : u.val+1 < p.nPeriod := by rw [ue]; exact s.isLt
          have ee : l.val*p.nPeriod+u.val+1=t := by rw [Nat.add_assoc,ue,e]
          have past := pr (l.val*p.nPeriod+u.val) (by omega)
          rw [← ee,((a l).2 u).2 i,((b l).2 u).2 i,past.2.2,past.2.1]
      have u := ((a l).2 s).1
      have v := ((b l).2 s).1
      rw [e] at u v
      exact ⟨q,by rw [u,v,q,st],st⟩
  have same := agree _ (bound k j)
  rw [same.1,same.2.1]

def business (p : GParam) (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (GInput p) (p.Hist → ℝ) (GValue p) where
  Raw := m.Raw
  accepts := fun d => m.accepts d ∧ Laws d
  feasible := m.feasible
  observe := fun d x => (m.observe d x).rule
  value := m.value
  sense := m.sense
end Seasonal

theorem effective (p : GParam) : PlanGraph.Equivalent
    (Seasonal.business p (gold p)) (Seasonal.business p (submitted p)) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    have r := Seasonal.generated d h.2 x.rule hx.1
    exact ⟨_,r,rfl,(Seasonal.price d h.2 _).trans
      (Seasonal.unique d h.2 _ x (Seasonal.sound d h.1 h.2 _ r) hx rfl)⟩
  · exact fun d h x hx => ⟨x,Seasonal.sound d h.1 h.2 x hx,rfl,(Seasonal.price d h.2 x).symm⟩
end
#print axioms effective


#check effective

#check effective
