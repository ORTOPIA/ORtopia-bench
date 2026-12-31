import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card
open WholeReference PlanGraph Classical
open private bit phys originVisit destVisit directionVisit travel board eligible countRiders from WholeReference
open scoped BigOperators
namespace EarlyBus
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

-- The first bus leaves one minute before the relative origin. Every rider
-- arrives at a nonnegative time. No rider uses trip zero.
def start (i : Trip) : ℝ := 6 * (i.val : ℝ) - 1
def ride (p : Rider) : Trip := ⟨p.val/25+1,by have := p.isLt; unfold Rider at p; omega⟩
def link (i k : Trip) : Bool := decide (k.val = i.val+1)
def d : Data := ⟨fun _ => 0, fun _ => 1,fun p => start (ride p),fun _ => false,
               fun _ => 0,0,fun _ => 0,0,0⟩
def x : Schedule := ⟨fun i _ => start i,fun i _ => start i,fun _ _ => 0,ride,link⟩

theorem accepted : (model ()).accepts d := by
  exact ⟨fun _ => by change (0:Stop) ≠ 1; decide,fun _ => le_rfl,le_rfl,fun _ => le_rfl,le_rfl,le_rfl⟩

theorem nonnegative (p : Rider) : 0 ≤ d.riderArrival p := by
  simp only [d,ride,start,Nat.cast_add,Nat.cast_one]
  linarith [Nat.cast_nonneg (α:=ℝ) (p.val/25)]

theorem queue (i : Trip) (j : Visit) : eligible d x i j = board d x i j := by
  funext p
  apply propext
  change (originVisit d p = j ∧ start (ride p) ≤ start i ∧ i ≤ ride p) ↔
    (ride p = i ∧ originVisit d p = j)
  constructor
  · rintro ⟨hp,h,k⟩
    have hi : ((ride p).val : ℝ) ≤ (i.val : ℝ) := by unfold start at h; linarith
    exact ⟨le_antisymm (Nat.cast_le.mp hi) k,hp⟩
  · rintro ⟨rfl,h⟩
    exact ⟨h,le_rfl,le_rfl⟩

theorem cap (i : Trip) (j : Visit) : countRiders (board d x i j) ≤ 30 := by
  let f : Rider → Fin 25 := fun p => ⟨p.val%25,Nat.mod_lt _ (by decide)⟩
  let s := Finset.univ.filter (board d x i j)
  have inj : Set.InjOn f (s: Set Rider) := by
    intro p hp q hq h
    have ha := (Finset.mem_filter.mp hp).2.1
    have hb := (Finset.mem_filter.mp hq).2.1
    have e : (ride p).val = (ride q).val := congrArg Fin.val (ha.trans hb.symm)
    have l : p.val%25 = q.val%25 := congrArg Fin.val h
    change p.val/25 + 1 = q.val/25 + 1 at e
    apply Fin.ext
    omega
  change s.card ≤ 30
  rw [← Finset.card_image_of_injOn inj]
  exact (Finset.card_le_univ _).trans (by simp)

theorem stationary (i : Trip) (j : Visit) :
    countRiders (fun p => x.boardsOn p = i ∧ originVisit d p < j ∧ j < destVisit d p) = 0 := by
  have ho (p : Rider) : originVisit d p = 0 := by rfl
  have hd (p : Rider) : destVisit d p = 1 := by rfl
  have hj : ¬ ((0:Visit) < j ∧ j < 1) := by change ¬ (0 < j.val ∧ j.val < 1); omega
  simp [countRiders,ho,hd,hj]

theorem links : (∀ i, (∑ k, bit (link i k)) ≤ 1 ∧ (∑ k, bit (link k i)) ≤ 1) ∧
    20 ≤ 8 + (∑ i, ∑ k, bit (link i k)) := by
  decide

theorem feasible : (model ()).feasible d x := by
  refine ⟨?_,?_,?_,?_,?_,links.1,links.2⟩
  · intro i j
    dsimp only
    rw [stationary,queue,Nat.sub_zero,min_eq_left (cap i j),zero_add]
    refine ⟨rfl,cap i j,fun _ h => h,fun _ _ _ h nh => (nh h).elim,?_,?_,?_⟩
    · simp [x,d]
    · simp [x]
    · change 0 ≤ 360 + start i
      unfold start
      linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  · intro i
    constructor
    · exact ⟨6 * (i.val : ℤ)-1, by simp [x,start]⟩
    · have bound : (i.val : ℝ) < 20 := by exact_mod_cast i.isLt
      change start i ≤ 840
      unfold start
      linarith
  · intro i j
    simp [x,d,travel]
  · intro i j
    have hc : i.castSucc.val = i.val := rfl
    simp only [x,start,hc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    linarith
  · intro i j h
    have he : j.val = i.val+1 := of_decide_eq_true h
    have e : start j = start i + 6 := by
      simp only [start,he,Nat.cast_add,Nat.cast_one]
      linarith
    refine ⟨show i.val < j.val by omega,?_,?_,?_⟩ <;> simp only [x,e] <;> linarith

theorem exclusion : ¬ (submitted ()).feasible d x := by
  intro h
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.2.2 (0:Rider) (0:Trip) (0:Visit) (by decide)
  have le := le_trans hu.2.2.2 hu.1
  change (0:ℝ) ≤ start 0 at le
  norm_num [start] at le

theorem separation : ¬∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine PlanGraph.refOnly (a:=model ()) (b:=submitted ()) d x accepted feasible ?_ (h ())
  rintro ⟨y,hy,he,_⟩
  change y = x at he
  subst y
  exact exclusion hy
end
end EarlyBus
#print axioms EarlyBus.accepted
#print axioms EarlyBus.nonnegative
#print axioms EarlyBus.queue
#print axioms EarlyBus.cap
#print axioms EarlyBus.links
#print axioms EarlyBus.feasible
#print axioms EarlyBus.exclusion
#print axioms EarlyBus.separation
