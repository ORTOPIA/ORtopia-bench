import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open WholeReference PlanGraph Classical
open private bit capacity annual fleet forTerminal from WholeReference
open scoped BigOperators
namespace Overnight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter} (d : Input p) (x : Plan p)

def scan {n : ℕ} (a : ℝ) (f : Fin n → ℝ → ℝ) : ℕ → ℝ
 | 0 => a
 | i+1 => if h : i < n then f ⟨i,h⟩ (scan a f i) else a

def advance (b : B p) (h : H p b) (u : ℝ) (L : ℝ) (w : W p) (z : ℝ) : ℝ :=
  if d.overlap b h w > 0 then min (z + x.power b h w*d.overlap b h w) L else z

theorem curtail (b : B p) (L : ℝ) (e : H p b → ℝ) :
    ∃ a z : H p b → ℝ, ∃ q : H p b → Fin (p.cells+1) → ℝ, ∀ h,
    (h.val = 0 → a h = L-e h) ∧ (∀ i : H p b, i.val.succ=h.val → a h = z i - e h) ∧
    (∀ w : Fin (p.cells+1), w.val = 0 → q h w = a h) ∧
    (∀ w : W p, q h w.succ = advance d x b h (a h) L w (q h w.castSucc)) ∧
    z h = q h (Fin.last p.cells) := by
  let step := fun (h : H p b) (u : ℝ) => scan (u-e h) (advance d x b h (u-e h) L) p.cells
  let r := scan L step
  let a := fun (h : H p b) => r h.val - e h
  let q := fun (h : H p b) (w : Fin (p.cells+1)) => scan (a h) (advance d x b h (a h) L) w.val
  refine ⟨a,fun h => q h (Fin.last p.cells),q,?_⟩
  intro h
  refine ⟨?_,?_,?_,?_,rfl⟩
  · intro hh
    simp only [a,hh,r,scan]
  · intro i hi
    dsimp only [a,r]
    rw [←hi,scan,dif_pos i.isLt]
    rfl
  · intro w hw
    simp only [q,hw,scan]
  · intro w
    simp only [q,Fin.val_succ,scan,dif_pos w.isLt,Fin.coe_castSucc]

theorem upper (l : List ℝ) (v c : ℝ) :
    l.foldl max c ≤ v ↔ c ≤ v ∧ ∀ z ∈ l, z ≤ v := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih => simp [ih,max_le_iff,and_assoc]
theorem rating (ok : (model p).accepts d) (k : C p) (best : ∀ j, d.powerRating j ≤ d.powerRating k) :
    (List.ofFn d.powerRating).foldl max 0 = d.powerRating k := by
  have g := fun v => upper (List.ofFn d.powerRating) v 0
  apply le_antisymm
  · refine (g _).mpr ⟨(ok.2.2.2.2.2.2.2.2.1 k).2,?_⟩
    intro z hz
    obtain ⟨i,rfl⟩ := (List.mem_ofFn _ _).mp hz
    exact best i
  · exact ((g _).mp le_rfl).2 _ ((List.mem_ofFn _ _).mpr ⟨k,rfl⟩)
theorem overlap (ok : (model p).accepts d) (b : B p) (h : H p b) (w : W p) :
    0 ≤ d.overlap b h w := (ok.2.2.2.2.2.2.2.2.2.2 b).2 h |>.2.2.2 w |>.1
theorem bitpos (q : Bool) : 0 ≤ bit q := by cases q <;> simp [bit]
theorem notch (ok : (model p).accepts d) (b : B p) (h : H p b) (w : W p) (a : ℝ) :
    (if d.overlap b h w > 0 then a*d.overlap b h w*x.power b h w else 0) =
       a*d.overlap b h w*x.power b h w := by
  rcases (overlap d ok b h w).eq_or_lt with e|e
  · simp [← e]
  · exact if_pos e
theorem cost (ok : (model p).accepts d) :
    (submitted p).value d x = (model p).value d x := by
  unfold submitted model
  dsimp only
  have order (t : T p) : (∑ q : Bool, d.demandRate q*x.peakDemand t q) =
     d.demandRate true*x.peakDemand t true + d.demandRate false*x.peakDemand t false := by
    simp [Fintype.sum_bool,add_comm]
  simp only [order,notch d x ok,annual,bit,fleet,mul_ite,mul_zero,mul_one,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  simp only [mul_comm]

theorem natle (a b : ℕ) : a ≤ b ↔ (a:ℝ) ≤ (b:ℝ) := Nat.cast_le.symm
theorem nateq (a b : ℕ) : a = b ↔ (a:ℝ) = (b:ℝ) := Nat.cast_inj.symm
theorem cap (b : B p) : (∑ e, if x.battery (d.route b) e then d.batterySize e else 0) =
     capacity d x (d.route b) := by simp [capacity,bit,mul_ite]
theorem power (t : T p) : (∑ c, if x.install t c then d.powerRating c else 0) =
     ∑ c, d.powerRating c*bit (x.install t c) := by simp [bit,mul_ite]
theorem energy (ok : (model p).accepts d) (b : B p) (h : H p b) :
    (∑ w, if d.overlap b h w > 0 then d.overlap b h w*x.power b h w else 0) =
      ∑ w, d.overlap b h w*x.power b h w := by
  apply Finset.sum_congr rfl
  intro w _
  simpa using notch d x ok b h w 1
def Outside := ∀ b h w, d.overlap b h w = 0 → x.used b h w = false ∧ x.power b h w = 0
theorem event (ok : (model p).accepts d) (out : Outside d x) (b : B p) (h : H p b) (w : W p) :
    (if d.overlap b h w > 0 ∧ x.used b h w then (1:ℝ) else 0) = bit (x.used b h w) := by
  rcases (overlap d ok b h w).eq_or_lt with e|e
  · simp [bit,(out b h w e.symm).1]
  · simp [bit,e]
theorem used (ok : (model p).accepts d) (out : Outside d x) (t : T p) (w : W p)
    (b : B p) (h : H p b) :
    (if d.terminal b h = t ∧ d.overlap b h w > 0 ∧ x.used b h w then (1:ℝ) else 0) =
       if d.terminal b h = t then bit (x.used b h w) else 0 := by
  by_cases e : d.terminal b h = t
  · simpa only [e,if_true,true_and] using event d x ok out b h w
  · simp [e]
theorem watts (ok : (model p).accepts d) (out : Outside d x) (t : T p) (w : W p)
    (b : B p) (h : H p b) :
    (if d.terminal b h = t ∧ d.overlap b h w > 0 then x.power b h w else 0) =
       if d.terminal b h = t then x.power b h w else 0 := by
  rcases (overlap d ok b h w).eq_or_lt with e|e
  · simp [(out b h w e.symm).2]
  · simp [e]
theorem peak (ok : (model p).accepts d) (t : T p) (w : W p)
    (b : B p) (h : H p b) :
    (if d.terminal b h = t ∧ d.overlap b h w > 0 then d.overlap b h w*x.power b h w else 0) =
       if d.terminal b h = t then d.overlap b h w*x.power b h w else 0 := by
  rcases (overlap d ok b h w).eq_or_lt with e|e
  · simp [← e]
  · simp [e]

theorem forward (ok : (model p).accepts d) (hx : (model p).feasible d x) :
    (submitted p).feasible d x := by
  obtain ⟨bat,st,leg,ter⟩ := hx
  dsimp only at leg
  have out : Outside d x := by
    intro b h w e
    have a := (leg b h).2.2.2.2.2.2.2.2.2.2.2 w
    have u := a.1 e
    have lim := a.2.2.1
    rw [u] at lim
    exact ⟨u,le_antisymm (by simpa [bit] using lim) a.2.1⟩
  obtain ⟨k,_,best⟩ := Finset.exists_max_image Finset.univ d.powerRating
    ⟨⟨0,ok.1⟩,Finset.mem_univ _⟩
  have bk := fun j => best j (Finset.mem_univ _)
  have mm := rating d ok k bk
  refine ⟨?_,?_,?_,?_,?_,⟨k,bk,?_⟩,?_,?_,fun t => (st t).2.1,?_,?_⟩
  · intro r
    apply (nateq ..).mpr
    simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,bit] using bat r
  · intro t
    apply (natle ..).mpr
    simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,bit] using (st t).1
  · intro t
    dsimp only
    intro c
    refine ⟨Nat.zero_le _,(natle ..).mpr ?_⟩
    simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,bit,fleet] using (st t).2.2 c
  · intro b
    dsimp only
    intro h
    obtain ⟨z,n,_,_,al,au,dl,du,g,_⟩ := leg b h
    rw [cap,energy d x ok,mul_comm (d.deviation b h)]
    exact ⟨z,n,g,al,au,dl,du⟩
  · intro b h
    have a := (leg b h).2.2.2.2.2.2.2.2.2
    simp only [natle,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,event d x ok out]
    exact ⟨a.1,a.2.1⟩
  · intro b h
    dsimp only
    intro w
    have a := (leg b h).2.2.2.2.2.2.2.2.2.2.2 w
    split
    · simp only [natle,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,←mm,power]
      exact a.2
    · rename_i eh
      exact out b h w (le_antisymm (le_of_not_gt eh) (overlap d ok b h w))
  · intro t w
    simp only [natle,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,used d x ok out]
    exact (ter t w).1
  · intro t w
    simp only [watts d x ok out]
    exact (ter t w).2.1
  · intro t w
    simp only [peak d x ok]
    exact (ter t w).2.2
  · intro b
    dsimp only
    intro e _
    exact curtail d x b _ e

theorem backward (ok : (model p).accepts d) (hx : (submitted p).feasible d x) :
    (model p).feasible d x := by
  obtain ⟨bat,st,counts,leg,ev,⟨k,hk,limit⟩,num,kw,pd,maxd,_⟩ := hx
  dsimp only at leg limit counts
  have mm := rating d ok k hk
  have out : Outside d x := by
    intro b h w e
    have t := limit b h w
    rw [if_neg (not_lt.mpr e.le)] at t
    exact t
  have powerNonneg (c : C p) := (ok.2.2.2.2.2.2.2.2.1 c).2
  refine ⟨?_,?_,?_,?_⟩
  · intro r
    simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,bit] using (nateq ..).mp (bat r)
  · intro t
    refine ⟨?_,pd t,?_⟩
    · simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,bit] using (natle ..).mp (st t)
    · intro c
      simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,bit,fleet] using
        (natle ..).mp (counts t c).2
  · intro b h
    have l := leg b h
    rw [cap,energy d x ok,mul_comm (d.deviation b h)] at l
    obtain ⟨a,z,g,al,au,dl,du⟩ := l
    have c : 0 ≤ d.lowerSOC * capacity d x (d.route b) := by
      apply mul_nonneg ok.2.2.2.1
      exact Finset.sum_nonneg fun i _ => mul_nonneg (ok.2.2.2.2.2.2.2.1 i).2 (bitpos _)
    have he := ev b h
    simp only [natle,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,event d x ok out] at he
    refine ⟨a,z,c.trans al,c.trans dl,al,au,dl,du,g,he.1,he.2,?_⟩
    intro w
    have t := limit b h w
    refine ⟨fun e => (out b h w e).1,?_⟩
    rcases (overlap d ok b h w).eq_or_lt with e|e
    · obtain ⟨u,y⟩ := out b h w e.symm
      rw [u,y]
      have h1 : 0 ≤ ∑ c, d.powerRating c * bit (x.install (d.terminal b h) c) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (powerNonneg i) (bitpos _)
      have h2 : 0 ≤ ∑ c, bit (x.install (d.terminal b h) c) :=
        Finset.sum_nonneg fun i _ => bitpos _
      simp only [show bit false = 0 by rfl,mul_zero]
      exact ⟨le_rfl,le_rfl,h1,h2,bitpos _⟩
    · rw [if_pos e] at t
      simp only [natle,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,←mm,power] at t
      exact t
  · intro t w
    have a := (natle ..).mp (num t w)
    have b := kw t w
    have c := maxd t w
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,used d x ok out] at a
    simp only [watts d x ok out] at b
    simp only [peak d x ok] at c
    exact ⟨a,b,c⟩
theorem equivalent : ∀ q, Equivalent (model q) (submitted q) := by
  intro q
  refine equivalentOfTransfers rfl ?_ ?_
  · intro y h z hz
    exact ⟨z,forward y z h hz,rfl,cost y z h⟩
  · intro y h z hz
    exact ⟨z,backward y z h hz,rfl,(cost y z h).symm⟩
end
end Overnight
#print axioms Overnight.curtail
#print axioms Overnight.rating
#print axioms Overnight.event
#print axioms Overnight.energy
#print axioms Overnight.cost
#print axioms Overnight.forward
#print axioms Overnight.backward
#print axioms Overnight.equivalent
