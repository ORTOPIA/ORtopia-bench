namespace Columns
open WholeReference
variable {p : GParam}
def ok (d : GInput p) (t : T p) (s : State p) (a : Action p) : Prop :=
  (t.val = 0 → ∀ i, (s i).val = p.capacity i) ∧
  ∀ i j, ((s i).val : Int) ≥ if a j then d.use i j else 0
def mask (d : GInput p) (x : Allocation p) : Allocation p :=
  ⟨fun t s a => if ok d t s a then x.mass t s a else 0⟩
def decode (d : GInput p) : GPlan p → GPlan p
  | .inl x => .inl (mask d x)
  | .inr y => .inr y
def reward (d : GInput p) (t : T p) (a : Action p) :=
  ∑ j, d.chance t j * d.fare j * (if a j then 1 else 0)
def carry (d : GInput p) (t : T p) (s : State p) (a : Action p) (i : I p) : ℝ :=
  ((s i).val:ℝ) - ∑ j, d.chance t j * (d.use i j:ℝ) * (if a j then 1 else 0)
def now (x : Allocation p) (t : T p) (i : I p) :=
  ∑ s : State p, ∑ a : Action p, ((s i).val : ℝ) * x.mass t s a
def nextStock (d : GInput p) (x : Allocation p) (t : T p) (i : I p) :=
  ∑ s, ∑ a, carry d t s a i * x.mass t s a
def nextValue (d : GInput p) (z : Valuation p) (t : T p) (s : State p) (a : Action p) (u : T p) :=
  z.offset u + ∑ i, z.bid u i * carry d t s a i
theorem chooseBit (b : Bool) (x y : ℝ) :
    (if b then x else 0) * y = x * y * (if b then 1 else 0) := by
  cases b <;> simp
theorem single {n : Nat} (i : Fin n) (f : Fin n → ℝ) :
    (∑ j, if i.val+1 = j.val then f j else 0) =
      if h : i.val+1 < n then f ⟨i.val+1,h⟩ else 0 := by
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨i.val+1,h⟩ : Fin n)]
    · simp
    · intro j _ hn
      exact if_neg (fun he => hn (Fin.ext he.symm))
    · simp
  · rename_i h
    exact Finset.sum_eq_zero fun j _ => if_neg (fun (e : i.val+1 = j.val) => h (lt_of_eq_of_lt e j.isLt))
theorem flow (d : GInput p) (x : Allocation p) :
    (∀ t u : T p, t.val + 1 = u.val → ∀ i, now x u i = nextStock d x t i) ↔
    (∀ l : Fin p.lastIndex, ∀ i, now x l.succ i = nextStock d x l.castSucc i) := by
  constructor
  · exact fun h l => h l.castSucc l.succ rfl
  · intro h t u e
    let l : Fin p.lastIndex := ⟨t.val, by have := u.isLt; omega⟩
    have ht : t = l.castSucc := rfl
    have hu : u = l.succ := Fin.ext e.symm
    rw [hu,ht]
    exact h l

theorem primal (d : GInput p) (x : Allocation p) :
    (gold p).feasible d (.inl (mask d x)) ↔ (submitted p).feasible d (.inl x) := by
  change (p.primal = true ∧
    (∀ t s a, 0 ≤ (mask d x).mass t s a ∧ (¬ ok d t s a → (mask d x).mass t s a = 0)) ∧
    (∀ t, (∑ s, ∑ a, (mask d x).mass t s a) = 1) ∧
    (∀ i, now (mask d x) 0 i = (p.capacity i : ℝ)) ∧
    ∀ t u : T p, t.val+1 = u.val → ∀ i, now (mask d x) u i = nextStock d (mask d x) t i) ↔ _
  rw [flow]
  have nonneg (t s a) : (0 ≤ (mask d x).mass t s a ∧ (¬ ok d t s a → (mask d x).mass t s a = 0)) ↔
      (ok d t s a → x.mass t s a ≥ 0) := by
    by_cases ho : ok d t s a <;> simp [mask,ho]
  simp only [nonneg]
  simp only [submitted, Sum.elim_inl, now, nextStock, mask, carry, ok,
     one_mul, mul_one, ite_mul, mul_ite, mul_zero, zero_mul]
  constructor <;> rintro ⟨a,b,c,e,f⟩ <;> refine ⟨a,b,?_,e,f⟩ <;> intro t <;> refine Eq.trans ?_ (c t) <;>
    apply Finset.sum_congr rfl <;> intro s _ <;> apply Finset.sum_congr rfl <;> intro a _ <;>
    split <;> rfl

theorem dual (d : GInput p) (z : Valuation p) :
    (gold p).feasible d (.inr z) ↔ (submitted p).feasible d (.inr z) := by
  change (p.primal = false ∧ ∀ t s a, ok d t s a →
    reward d t a ≤ z.offset t + (∑ i, z.bid t i * ((s i).val:ℝ)) -
      (∑ u, if t.val+1 = u.val then nextValue d z t s a u else 0)) ↔ _
  simp only [single,submitted, Sum.elim_inr, nextValue, carry, reward, ok, chooseBit]
  <;> rfl
def output (p : GParam) := { submitted p with observe := fun d x => decode d ((submitted p).observe d x) }
theorem feas (d : GInput p) (x : GPlan p) :
    (gold p).feasible d (decode d x) ↔ (submitted p).feasible d x := by
  cases x with
  | inl a => exact primal d a
  | inr a => exact dual d a
theorem fixed (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) :
    decode d x = x := by
  cases x with
  | inr a => rfl
  | inl a =>
    change (Sum.inl (mask d a) : GPlan p) = Sum.inl a
    apply congrArg (fun b => (Sum.inl b : GPlan p))
    have eq : (mask d a).mass = a.mass := by
      funext t s b
      by_cases h : ok d t s b
      · exact if_pos h
      · have zero : a.mass t s b = 0 := (hx.2.1 t s b).2 h
        exact (if_neg h).trans zero.symm
    cases a
    exact congrArg Allocation.mk eq
theorem score (d : GInput p) (x : GPlan p) (hx : (submitted p).feasible d x) :
    Effective.cost (gold p) d (decode d x) = Effective.cost (output p) d x := by
  cases x with
  | inl a =>
    have hp : p.primal = true := hx.1
    change (match (if p.primal then ModelJudge.Sense.max else .min) with
      | .min => ∑ t, ∑ s, ∑ b, reward d t b * (mask d a).mass t s b
      | .max => -(∑ t, ∑ s, ∑ b, reward d t b * (mask d a).mass t s b)) = _
    simp only [Effective.cost,output,submitted, hp,if_true,Sum.elim_inl,
      reward,mask,ok,chooseBit,mul_ite,mul_zero]
    <;> rfl
  | inr z =>
    have hp : p.primal = false := hx.1
    simp only [Effective.cost,output,gold,WholeReference.model,submitted, hp,
      Bool.false_eq_true, if_false, decode, Sum.elim_inr]
    <;> rfl
end Columns

theorem effective (p : GParam) : Effective.Equivalent (gold p) (Columns.output p) := by
  constructor
  · intro d _ x hx
    have he := Columns.fixed d x hx
    have hs := (Columns.feas d x).mp (by rw [he]; exact hx)
    refine ⟨x,hs,he,?_⟩
    have hv := Columns.score d x hs
    rw [he] at hv
    exact hv.symm.le
  · intro d _ x hx
    exact ⟨Columns.decode d x, (Columns.feas d x).mpr hx,rfl,(Columns.score d x hx).le⟩
end
#print axioms Effective.recover
#print axioms Effective.thresholds
#print axioms effective

