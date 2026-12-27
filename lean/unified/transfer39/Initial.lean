namespace Transfer39
-- This excludes recovery by dominance of the *reported* vector only.
-- The trajectory may encode intermediate values in the returned plan.
theorem reported :
    (∀ p : GParam, (WholeReference.model p).sense = .max ∧ (submitted p).sense = .max) ∧
    ¬ ∀ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d →
      ∀ x, (WholeReference.model p).feasible d x →
      ∃ y, (submitted p).feasible d y ∧
        ∀ u s, (WholeReference.model p).value d x u s ≤ (submitted p).value d y u s := by
  refine ⟨fun _ => ⟨rfl,rfl⟩,?_⟩
  intro recover
  obtain ⟨p,d,u,_,hd,⟨x,hx,one⟩,zero⟩ := ortopiaTransfer
  obtain ⟨y,_,better⟩ := recover p d hd x hx
  have b := better u d.initial
  rw [one,zero y] at b
  exact (not_le_of_gt zero_lt_one) b
end Transfer39
#print axioms Transfer39.reported

namespace Transfer39
open WholeReference Classical
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
noncomputable section
attribute [local instance] Classical.propDecidable

-- Evaluate a tariff by the submitted left fold. The branch at a knot
-- differs from the recursive interpolation in the reference.
abbrev Probe := ℝ × ℝ × ℝ × Prop
def visit (x : ℝ) (b : Probe) (t : ℝ × ℝ) : Probe :=
  (t.1,t.2,if b.1 ≤ x ∧ x < t.1 then
      b.2.1 + (t.2 - b.2.1)*(x - b.1)/(t.1 - b.1) else b.2.2.1,
      (b.1 ≤ x ∧ x < t.1) ∨ b.2.2.2)
def readCost (m x : ℝ) (b : Probe) : ℝ :=
  if b.2.2.2 then b.2.2.1 else b.2.1 + m*(x-b.1)
def cost (f : Tariff) (x : ℝ) :=
  readCost f.tailSlope x (f.knots.foldl (visit x) (0,f.initial,0,False))

lemma frozen (m x : ℝ) (ts : List (ℝ × ℝ)) (b : Probe)
    (ord : (b.1 :: ts.map Prod.fst).Pairwise (· < ·))
    (hx : x < b.1) (h : b.2.2.2) :
    readCost m x (ts.foldl (visit x) b) = b.2.2.1 := by
  induction ts generalizing b with
  | nil => simp [readCost,h]
  | cons t ts ih =>
    have rest := List.pairwise_cons.mp ord
    have ht : b.1 < t.1 := rest.1 t.1 (by simp)
    rw [List.foldl_cons,ih (visit x b t) rest.2 (hx.trans ht) (Or.inr h)]
    simp [visit,not_le_of_gt hx]

lemma atStart (m x y : ℝ) (ts : List (ℝ × ℝ))
    (ord : (x :: ts.map Prod.fst).Pairwise (· < ·)) :
    interpolate m x x y ts = y := by
  cases ts with
  | nil => simp [interpolate]
  | cons t ts =>
    have ht : x < t.1 := (List.pairwise_cons.mp ord).1 t.1 (by simp)
    rcases t with ⟨a,b⟩
    simp [interpolate,ht.le]

lemma advance (m x : ℝ) (ts : List (ℝ × ℝ)) (b : Probe)
    (ord : (b.1 :: ts.map Prod.fst).Pairwise (· < ·))
    (hx : b.1 ≤ x) (h : ¬b.2.2.2) :
    readCost m x (ts.foldl (visit x) b) = interpolate m x b.1 b.2.1 ts := by
  induction ts generalizing b with
  | nil => simp [readCost,interpolate,h]
  | cons t ts ih =>
    rcases t with ⟨a,c⟩
    have rest := List.pairwise_cons.mp ord
    have ht : b.1 < a := rest.1 a (by simp)
    rw [List.foldl_cons,interpolate]
    by_cases ha : x < a
    · rw [frozen m x ts (visit x b (a,c)) rest.2 ha (Or.inl ⟨hx,ha⟩)]
      simp [visit,ha,hx,ha.le]
    have ax := le_of_not_gt ha
    rw [ih (visit x b (a,c)) rest.2 ax (by simp [visit,h,ha])]
    change interpolate m x a c ts = _
    by_cases eq : x ≤ a
    · have e := le_antisymm eq ax
      subst a
      rw [atStart _ _ _ _ rest.2,if_pos le_rfl,mul_div_cancel_right₀ _ (sub_ne_zero.mpr ht.ne')]
      exact (add_sub_cancel _ _).symm
    · rw [if_neg eq]

lemma cost_eq (f : Tariff) (x : ℝ) (ord : ordered f) (hx : 0 ≤ x) :
    cost f x = tariff f x :=
  advance _ _ _ (0,f.initial,0,False) ord hx (fun h => h)

variable {p : GParam} {d : GInput p}
def level (d : GInput p) (c : C p) (b : Bool) := (if b = true then (1:ℝ) else 0)*d.storage c

def item (d : GInput p) (c : C p) (b : Bool) (n q : ℝ) :=
   cost (d.deliveryReward c) q - d.visitCost c*n -
   cost (d.holding c) (level d c b + q) -
   ∑ o, d.prob o*cost (d.shortage c) (max (d.demand o c - level d c b - q) 0)

lemma level_eq (d : GInput p) (c : C p) (b : Bool) : level d c b = stock d c b := by
  cases b <;> simp [level,stock]

lemma item_eq (hd : (WholeReference.model p).accepts d) (c : C p) (b : Bool)
    (n : ℕ) (q : ℝ) (hq : 0 ≤ q) : item d c b n q = immediate d true c b n q := by
  have ok := hd.2.2.2.2.2.2.2.2.2.2.2.2.1 c
  have hs : 0 ≤ stock d c b := by cases b <;> simp [stock,ok.1.le]
  obtain ⟨ord,hold,short,_⟩ := ok.2.2.2.2.2.2
  simp only [item,immediate,level_eq,cost_eq _ _ ord hq,cost_eq _ _ hold (add_nonneg hs hq),
    ↓reduceIte]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  rw [max_comm, cost_eq _ _ short (le_max_left _ _)]

def reconstructed (d : GInput p) (a : Iteration p) (s : State p) :=
    (∑ c, item d c (s c) (∑ v, ((a.improved s).visits c v : ℝ)) (total (a.improved s) c)) +
      d.discount * a.continuation (emptyState p)

lemma exposed (y : (submitted p).Raw d) (hy : (submitted p).feasible d y) (u : U p) (s : State p) :
    y.2.2.2.2 u s = reconstructed d (y.1 u) s :=
  (hy.2.2.2.2.2.1 u s).2

lemma allowed_choice (y : (submitted p).Raw d) (hy : (submitted p).feasible d y)
    (u : U p) (s : State p) : allowed d s ((y.1 u).improved s) := by
  have h := (hy.2.2.2.2.2.1 u s).1
  refine ⟨h.2.1, fun c v => (h.1 c v).2, ?_⟩
  intro c
  rw [← level_eq,add_comm]
  exact le_sub_iff_add_le.mp (h.2.2 c).2

lemma read_gain (hd : (WholeReference.model p).accepts d)
    (a : Iteration p) (s : State p) (ha : allowed d s (a.improved s)) :
    reconstructed d a s = gain d a.continuation s (a.improved s) := by
  have normal := hd.2.2.2.2.2.2.2.2.2.2.1
  simp only [reconstructed,gain,Visits.reset hd _ _ ha,← Finset.sum_mul,normal,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  have n : (∑ v, ((a.improved s).visits c v : ℝ)) = (count (a.improved s) c : ℝ) := by
    simp [count]
  rw [n]
  exact item_eq hd c (s c) _ _ (Finset.sum_nonneg fun v _ => (ha.2.1 c v).1)

theorem decoded :
    ∀ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d →
      ∃ decode : GPlan p → GValue p,
      (∀ x, (WholeReference.model p).feasible d x →
        decode ((WholeReference.model p).observe d x) = (WholeReference.model p).value d x) ∧
      ∀ y, (submitted p).feasible d y →
        (∀ u s, decode ((submitted p).observe d y) u s = y.2.2.2.2 u s) ∧
        (∀ u : U p, u.val + 1 = p.updates →
          decode ((submitted p).observe d y) u = (submitted p).value d y u) := by
  intro p d hd
  refine ⟨fun a => (WholeReference.model p).value d a,fun _ _ => rfl,?_⟩
  intro y hy
  have e (u : U p) (s : State p) : (WholeReference.model p).value d y.1 u s = y.2.2.2.2 u s :=
    ((exposed y hy u s).trans (read_gain hd _ _ (allowed_choice y hy u s))).symm
  refine ⟨e,?_⟩
  intro u last
  funext s
  change (WholeReference.model p).value d y.1 u s =
    if u.val + 1 = p.updates then y.2.2.2.2 u s else 0
  rw [if_pos last, e]

end
end Transfer39
#print axioms Transfer39.decoded

namespace Transfer39
open WholeReference Classical
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
noncomputable section
attribute [local instance] Classical.propDecidable
variable {p : GParam} {d : GInput p}

def countDays (d : GInput p) (r : Policy p) (u : U p) (c : C p) (l : A p c) :=
  let z := if ¬d.initial c = true then (1:ℝ) else 0
  let n := (d.simLength u:ℝ) - 1
  let hit := fun s => if (∑ v, ((r s).visits c v:ℝ)) = (l.val:ℝ) then (1:ℝ) else 0
  (d.priorWeight c false * d.prior c false l + z * hit d.initial + n * hit (emptyState p)) /
    (d.priorWeight c false + z + n)

lemma observed (hd : (WholeReference.model p).accepts d) (r : Policy p) (u : U p) (c : C p) (l : A p c) :
    countDays d r u c l = estimate d r u c false l := by
  have hu := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  simp only [countDays,estimate,e,Finset.filter_filter,Finset.card_filter,Finset.sum_range_succ',
    Nat.succ_ne_zero,↓reduceIte, emptyState, count]
  have hit (s : State p) : ((∑ v, ((r s).visits c v:ℝ)) = (l.val:ℝ)) ↔
      (∑ v, (r s).visits c v) = l.val := by
    rw [← Nat.cast_sum,Nat.cast_inj]
  simp only [hit, Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  cases b : d.initial c <;> simp [b,add_assoc,add_comm,add_left_comm]

def limits (d : GInput p) (c : C p) (b : Bool) (k : A p c) (n : ℕ) (q : ℝ) :=
  n ≤ k.val ∧ q ≥ 0 ∧ q ≤ min (d.vehicleCapacity*n) (d.storage c-level d c b)

def income (d : GInput p) (c : C p) (b : Bool) (n : ℕ) (q : ℝ) :=
   cost (d.deliveryReward c) q - d.visitCost c*n -
   cost (d.holding c) (level d c b) -
   ∑ o, d.prob o*cost (d.shortage c) (max (d.demand o c - level d c b - q) 0)

lemma limits_iff (c : C p) (b : Bool) (k : A p c) (n : ℕ) (q : ℝ) :
    limits d c b k n q ↔ localOK d c b k n q := by
  simp only [limits,localOK,level_eq,le_min_iff,le_sub_iff_add_le]

lemma income_eq (hd : (WholeReference.model p).accepts d) (c : C p) (b : Bool)
    (n : ℕ) (q : ℝ) (hq : 0 ≤ q) : income d c b n q = immediate d false c b n q := by
  have ok := hd.2.2.2.2.2.2.2.2.2.2.2.2.1 c
  have hs : 0 ≤ stock d c b := by cases b <;> simp [stock,ok.1.le]
  obtain ⟨ord,hold,short,_⟩ := ok.2.2.2.2.2.2
  simp only [income,immediate,level_eq,cost_eq _ _ ord hq,cost_eq _ _ hold hs,
    Bool.false_eq_true,↓reduceIte]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  rw [max_comm, cost_eq _ _ short (le_max_left _ _)]

abbrev Choice (p : GParam) := C p → Bool → ℕ → ℕ × ℝ
def chooseBest (d : GInput p) (a : Choice p) := ∀ c b (k : A p c),
  limits d c b k (a c b k.val).1 (a c b k.val).2 ∧
  ∀ n q, limits d c b k n q → income d c b n q ≤ income d c b (a c b k.val).1 (a c b k.val).2

def recurse (d : GInput p) (r : Policy p) (u : U p) (a : Choice p) (v : Table p) :=
  ∀ c b (k : A p c), v c b k = income d c b (a c b k.val).1 (a c b k.val).2 +
    d.discount * ∑ l, countDays d r u c l * v c false l

lemma customers (hd : (WholeReference.model p).accepts d) (r : Policy p) (u : U p) (v : Table p) :
    customerValues d r u v ↔ ∃ a, chooseBest d a ∧ recurse d r u a v := by
  let g (c : C p) := d.discount * ∑ l, estimate d r u c false l * v c false l
  constructor
  · intro h
    choose n q hn hv using (fun c b k => (h c b k).2)
    let a : Choice p := fun c b t => if ht : t < p.bound c + 1 then
      (n c b ⟨t,ht⟩,q c b ⟨t,ht⟩) else (0,0)
    have eq (c) (b) (k : A p c) : a c b k.val = (n c b k,q c b k) := by
      simp [a,k.isLt]
    refine ⟨a,?_,?_⟩
    · intro c b k
      rw [eq]
      refine ⟨(limits_iff _ _ _ _ _).mpr (hn c b k),?_⟩
      intro m z hz
      have ok := (limits_iff _ _ _ _ _).mp hz
      rw [income_eq hd _ _ _ _ ok.2.1,income_eq hd _ _ _ _ (hn c b k).2.1]
      exact le_of_add_le_add_right (((h c b k).1 m z ok).trans_eq (hv c b k))
    · intro c b k
      rw [eq,income_eq hd _ _ _ _ (hn c b k).2.1]
      simp only [observed hd]
      exact hv c b k
  · rintro ⟨a,ha,hv⟩ c b k
    have ok := (limits_iff _ _ _ _ _).mp (ha c b k).1
    have e := hv c b k
    simp only [observed hd,income_eq hd _ _ _ _ ok.2.1] at e
    refine ⟨?_,_,_,ok,e⟩
    intro m z hz
    have h := (ha c b k).2 m z ((limits_iff _ _ _ _ _).mpr hz)
    rw [income_eq hd _ _ _ _ hz.2.1,income_eq hd _ _ _ _ ok.2.1] at h
    exact (add_le_add_right h (g c)).trans_eq e.symm

abbrev Route (p : GParam) := C p → ℕ
def restricted (d : GInput p) (r : Route p) :=
  (∀ c, r c ≤ p.bound c) ∧ (∑ c,d.tripTime c * r c) ≤ p.vehicles * d.work
def totalValue (v : Table p) (s : State p) (r : Route p) :=
  ∑ c, ∑ k : A p c, if r c = k.val then v c (s c) k else 0
def witness (d : GInput p) (i : Iteration p) (s : State p) (r : Route p) :=
  restricted d r ∧ i.continuation s = totalValue i.customer s r ∧
  ∀ t, restricted d t → totalValue i.customer s t ≤ i.continuation s
def opt (d : GInput p) (i : Iteration p) (s : State p) :=
  (∀ h, allocationOK d h → allocationValue i.customer s h ≤ i.continuation s) ∧
  (∃ h, allocationOK d h ∧ allocationValue i.customer s h = i.continuation s)
lemma optimal (d : GInput p) (i : Iteration p) (s : State p) :
    opt d i s ↔ ∃ r, witness d i s r := by
  let val (x : Allocation p) := fun c => (x c).val
  have eval (x : Allocation p) :
      totalValue i.customer s (val x) = allocationValue i.customer s x := by
    unfold totalValue allocationValue
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have step (k : A p c) : val x c = k.val ↔ x c = k := Fin.ext_iff.symm
    simp only [step,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  have lift (x : Allocation p) (hx : allocationOK d x) : restricted d (val x) :=
    ⟨fun c => Nat.le_of_lt_succ (x c).isLt,hx⟩
  let restrict (r : Route p) (hr : restricted d r) : Allocation p :=
    fun c => ⟨r c,Nat.lt_succ_of_le (hr.1 c)⟩
  constructor
  · rintro ⟨h,x,hx,eq⟩
    refine ⟨val x,lift x hx,eq.symm.trans (eval x).symm,?_⟩
    intro t ht
    exact (eval (restrict t ht)).trans_le (h _ ht.2)
  · rintro ⟨r,hr,eq,h⟩
    exact ⟨fun x hx => (eval x).symm.trans_le (h _ (lift x hx)),
      restrict r hr,hr.2,(eval _).symm.trans eq.symm⟩


def before (a b : List ℝ) := a = b ∨ List.Lex (· < ·) a b
lemma cons_iff (x y : ℝ) (a b : List ℝ) :
    before (x::a) (y::b) ↔ x ≤ y ∧ (x = y → before a b) := by
  constructor
  · rintro (h|h)
    · cases h
      exact ⟨le_rfl,fun _ => .inl rfl⟩
    · cases h with
      | rel h => exact ⟨h.le,fun e => (h.ne e).elim⟩
      | cons h => exact ⟨le_rfl,fun _ => .inr h⟩
  · rintro ⟨h,e⟩
    rcases h.eq_or_lt with rfl|h
    · rcases e rfl with rfl|v
      · exact .inl rfl
      · exact .inr (.cons v)
    · exact .inr (.rel h)

lemma blocks (n : ℕ) (f g : Fin n → List ℝ) (A B : Fin n → Prop)
    (spec : ∀ i a b, before (f i ++ a) (g i ++ b) ↔ A i ∧ (B i → before a b))
    (x y : List ℝ) :
    before ((List.finRange n).bind f ++ x) ((List.finRange n).bind g ++ y) ↔
      (∀ i, (∀ j, j.val < i.val → B j) → A i) ∧
      ((∀ i, B i) → before x y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.finRange_succ_eq_map,List.cons_bind,List.append_assoc,List.map_bind]
    rw [spec, ih (fun i => f i.succ) (fun i => g i.succ) (fun i => A i.succ) (fun i => B i.succ)
       (fun i => spec i.succ)]
    simp only [Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Nat.not_lt_zero,
      Nat.zero_lt_succ,Nat.succ_lt_succ_iff, Function.comp_apply, false_implies,
      forall_const, true_implies,and_true]
    constructor
    · rintro ⟨a,h⟩
      exact ⟨⟨fun _ => a,fun i w => (h w.1).1 i w.2⟩,fun w => (h w.1).2 w.2⟩
    · rintro ⟨⟨a,h⟩,r⟩
      exact ⟨a ⟨trivial,fun _ => trivial⟩,fun b => ⟨fun i w => h i ⟨b,w⟩,fun v => r ⟨b,v⟩⟩⟩

def prior (i : C p) (j : V p) (k : C p) (l : V p) :=
    k.val < i.val ∨ k.val = i.val ∧ l.val < j.val
def orderedKey (f g : C p → V p → ℝ) :=
  ∀ i j, (∀ k l, prior i j k l → f k l = g k l) → f i j ≤ g i j
def linear (f : C p → V p → ℝ) :=
  (List.finRange p.customers).bind fun i => (List.finRange p.vehicles).map (f i)
lemma grid (f g : C p → V p → ℝ) (x y : List ℝ) :
    before (linear f ++ x) (linear g ++ y) ↔
      orderedKey f g ∧ ((∀ i j, f i j = g i j) → before x y) := by
  let A (i : C p) := ∀ j : V p, (∀ l : V p, l.val < j.val → f i l = g i l) → f i j ≤ g i j
  let B (i : C p) := ∀ j, f i j = g i j
  have row (i : C p) (a b : List ℝ) :
      before ((List.finRange p.vehicles).map (f i) ++ a)
        ((List.finRange p.vehicles).map (g i) ++ b) ↔ A i ∧ (B i → before a b) := by
    have e := blocks p.vehicles (fun j => [f i j]) (fun j => [g i j])
      (fun j => f i j ≤ g i j) (fun j => f i j = g i j)
      (fun j => cons_iff (f i j) (g i j)) a b
    simpa only [List.map_eq_bind] using e
  unfold linear
  rw [blocks _ _ _ A B row]
  apply and_congr_left'
  constructor
  · intro h i j pre
    exact h i (fun k hk l => pre k l (.inl hk)) j (fun l hl => pre i l (.inr ⟨rfl,hl⟩))
  · intro h i prev j small
    apply h
    intro k l lt
    rcases lt with ki | ⟨ki,lj⟩
    · exact prev k ki l
    · have e : k = i := Fin.ext ki
      subst k
      exact small l lj

def breaksTie (a b : Itinerary p) :=
  (∀ i j, (∀ k l, prior i j k l → a.visits k l = b.visits k l) → a.visits i j ≤ b.visits i j) ∧
    ((∀ i j, a.visits i j = b.visits i j) → orderedKey a.quantity b.quantity)
lemma ties (a b : Itinerary p) : breaksTie a b ↔ before (lexKey a) (lexKey b) := by
  let f (a : Itinerary p) := fun i j => (a.visits i j:ℝ)
  change _ ↔ before (linear (f a) ++ linear a.quantity) (linear (f b) ++ linear b.quantity)
  have k := grid a.quantity b.quantity [] []
  have gg : before (linear a.quantity) (linear b.quantity) ↔ orderedKey a.quantity b.quantity := by
    simpa [before] using k
  rw [grid,gg]
  simp only [breaksTie,f,orderedKey,Nat.cast_inj,Nat.cast_le]


def free (d : GInput p) (s : State p) (a : Itinerary p) :=
  (∀ c v, (a.visits c v:ℝ) * d.tripTime c ≤ d.work ∧
    a.quantity c v ≥ 0 ∧ a.quantity c v ≤ d.vehicleCapacity*a.visits c v) ∧
  (∀ v, (∑ c,d.tripTime c * a.visits c v) ≤ d.work) ∧
  ∀ c, total a c ≥ 0 ∧ total a c ≤ d.storage c-level d c (s c)
lemma legal_iff (hd : (WholeReference.model p).accepts d) (s : State p) (a : Itinerary p) :
    free d s a ↔ allowed d s a := by
  constructor
  · rintro ⟨i,j,k⟩
    refine ⟨j,fun c v => (i c v).2,?_⟩
    intro c
    rw [← level_eq,add_comm]
    exact le_sub_iff_add_le.mp (k c).2
  · rintro ⟨i,j,k⟩
    refine ⟨fun c v => ⟨?_,j c v⟩,i,fun c => ⟨Finset.sum_nonneg fun v _ => (j c v).1,?_⟩⟩
    · rw [mul_comm]
      apply le_trans _ (i v)
      exact Finset.single_le_sum (f:=fun c => d.tripTime c * a.visits c v)
        (fun l _ => mul_nonneg ((hd.2.2.2.2.2.2.2.2.2.2.2.2.1 l).2.1.le) (Nat.cast_nonneg _))
        (Finset.mem_univ c)
    · rw [level_eq,le_sub_iff_add_le,add_comm]
      exact k c

def priorPolicy (d : GInput p) (x : GPlan p) (u : U p) :=
  if u.val=0 then d.policy else (x ⟨u.val-1,by omega⟩).improved
def claim (d : GInput p) (x : GPlan p) := ∀ u,
  customerValues d (priorPolicy d x u) u (x u).customer ∧ ∀ s, opt d (x u) s ∧
    allowed d s ((x u).improved s) ∧ ∀ a, allowed d s a →
      (u.val+1 < p.updates → gain d (x u).continuation s a ≤ gain d (x u).continuation s ((x u).improved s)) ∧
      (gain d (x u).continuation s a = gain d (x u).continuation s ((x u).improved s) →
        before (lexKey ((x u).improved s)) (lexKey a))

def earn (d : GInput p) (z : State p → ℝ) (s : State p) (a : Itinerary p) :=
    (∑ c, item d c (s c) (∑ v, (a.visits c v:ℝ)) (total a c)) + d.discount * z (emptyState p)
lemma earn_eq (hd : (WholeReference.model p).accepts d) (z : State p → ℝ)
    (s : State p) (a : Itinerary p) (ha : allowed d s a) :
    earn d z s a = gain d z s a :=
  read_gain hd ⟨fun _ _ _ => 0,z,fun _ => a⟩ s ha

lemma forward (hd : (WholeReference.model p).accepts d)
    (y : (submitted p).Raw d) (hy : (submitted p).feasible d y) : claim d y.1 := by
  intro u
  have recursion : y.2.1 u = priorPolicy d y.1 u := by
    unfold priorPolicy
    split
    · exact (hy.2.1 u).1 ‹_›
    · exact (hy.2.1 u).2 _ (by simp; omega)
  constructor
  · apply (customers hd _ u _).mpr
    rw [← recursion]
    exact ⟨y.2.2.1 u,hy.2.2.1 u,hy.2.2.2.1 u⟩
  intro s
  have e := (exposed y hy u s).trans (read_gain hd _ _ (allowed_choice y hy u s))
  refine ⟨(optimal _ _ _).mpr ⟨y.2.2.2.1 u s,hy.2.2.2.2.1 u s⟩,allowed_choice y hy u s,?_⟩
  intro a ha
  have h := (legal_iff hd _ _).mpr ha
  have r := earn_eq hd (y.1 u).continuation s a ha
  constructor
  · intro t
    rw [← e,← r]
    exact hy.2.2.2.2.2.2.1 u s a ⟨t,h⟩
  intro same
  exact (ties _ _).mp (hy.2.2.2.2.2.2.2 u s a ⟨h,r.trans (same.trans e.symm)⟩)

lemma backward (hd : (WholeReference.model p).accepts d)
    (x : GPlan p) (hx : claim d x) :
    ∃ y, (submitted p).feasible d y ∧ (submitted p).observe d y = x := by
  choose a ha ea using (fun u => (customers hd _ _ _).mp (hx u).1)
  choose r hr using (fun u s => (optimal _ _ _).mp ((hx u).2 s).1)
  let y : (submitted p).Raw d := (x,priorPolicy d x,a,r,(WholeReference.model p).value d x)
  refine ⟨y,?_,rfl⟩
  have data := hd.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨⟨fun s => (legal_iff hd _ _).mpr (data.2.2 s),?_⟩,?_,ha,ea,hr,?_,?_,?_⟩
  · intro c b
    have ok := (data.1 c).2.2.2.2.2.2.2.2.2 b
    exact ⟨ok.1,ok.2.2,ok.2.1⟩
  · intro u
    change (u.val = 0 → priorPolicy d x u = _) ∧ ∀ t : U p,
      t.val + 1 = u.val → priorPolicy d x u = (x t).improved
    constructor
    · intro e
      simp [priorPolicy,e]
    intro t eq
    have h : u.val ≠ 0 := by omega
    rw [priorPolicy,if_neg h]
    have i : (⟨u.val-1,by omega⟩:U p) = t := Fin.ext (by simp;omega)
    rw [i]
  · intro u s
    have h := ((hx u).2 s).2.1
    exact ⟨(legal_iff hd _ _).mpr h,(read_gain hd _ _ h).symm⟩
  · rintro u s alt ⟨t,ha'⟩
    have f := (legal_iff hd s alt).mp ha'
    exact (earn_eq hd (x u).continuation s alt f).trans_le ((((hx u).2 s).2.2 alt f).1 t)
  · rintro u s alt ⟨ha',eq⟩
    have f := (legal_iff hd s alt).mp ha'
    exact (ties _ _).mpr ((((hx u).2 s).2.2 alt f).2 ((earn_eq hd (x u).continuation s alt f).symm.trans eq))


-- Natural trip counts are discrete. Admitted trip times bound every
-- count, so the mixed decision set is compact in this topology.
abbrev Space (p : GParam) := (C p → V p → ℕ) × (C p → V p → ℝ)
def plan (x : Space p) : Itinerary p := ⟨x.1,x.2⟩

lemma visitsCont (i : C p) (j : V p) : Continuous (fun x : Space p => (x.1 i j:ℝ)) :=
  (continuous_of_discreteTopology (f:=fun n : ℕ => (n:ℝ))).comp
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))

lemma volCont (i : C p) (j : V p) : Continuous (fun x : Space p => x.2 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)

lemma closed (d : GInput p) (s : State p) :
    IsClosed {x : Space p | allowed d s (plan x)} := by
  unfold allowed total plan
  simp only [Set.setOf_and,Set.setOf_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun v => isClosed_le
      (continuous_finset_sum _ fun c _ => continuous_const.mul (visitsCont c v)) continuous_const
  apply IsClosed.inter
  · exact isClosed_iInter fun c => isClosed_iInter fun v =>
      (isClosed_le continuous_const (volCont c v)).inter
        (isClosed_le (volCont c v) (continuous_const.mul (visitsCont c v)))
  exact isClosed_iInter fun c => isClosed_le
    (continuous_const.add (continuous_finset_sum _ fun v _ => volCont c v)) continuous_const

lemma compact (hd : (WholeReference.model p).accepts d) (s : State p) :
    IsCompact {x : Space p | allowed d s (plan x)} := by
  let n (i : C p) (_ : V p) := p.bound i
  let q (i : C p) (_ : V p) := d.vehicleCapacity * p.bound i
  have a : IsCompact (Set.Icc (0 : C p → V p → ℕ) n) := isCompact_Icc
  have b : IsCompact (Set.Icc (0 : C p → V p → ℝ) q) := isCompact_Icc
  apply (a.prod b).of_isClosed_subset (closed d s)
  intro x hx
  have h := (legal_iff hd s (plan x)).mpr hx
  have bounded (i : C p) (j : V p) : x.1 i j ≤ p.bound i := by
    have ok := hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i
    have hab : d.work ≤ (p.vehicles:ℝ)*d.work :=
      le_mul_of_one_le_left hd.2.2.2.2.2.1.le (by exact_mod_cast hd.2.1)
    have e := lt_of_le_of_lt ((h.1 i j).1.trans hab) ok.2.2.2.2.1
    have k := lt_of_mul_lt_mul_right e ok.2.1.le
    change (x.1 i j:ℝ) < (p.bound i:ℝ) + 1 at k
    exact Nat.le_of_lt_succ (by exact_mod_cast k)
  refine ⟨⟨fun i j => Nat.zero_le _,bounded⟩,⟨fun i j => (h.1 i j).2.1,?_⟩⟩
  intro i j
  exact (h.1 i j).2.2.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (bounded i j)) hd.2.2.2.2.1.le)

lemma smooth (m l y : ℝ) (ts : List (ℝ × ℝ))
    (ord : (l :: ts.map Prod.fst).Pairwise (· < ·)) :
    Continuous (fun x => interpolate m x l y ts) := by
  induction ts generalizing l y with
  | nil =>
    simp only [interpolate]
    exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  | cons t ts ih =>
    rcases t with ⟨a,b⟩
    have rest := List.pairwise_cons.mp ord
    have lt : l < a := rest.1 a (by simp)
    simp only [interpolate]
    apply Continuous.if_le _ (ih a b rest.2) continuous_id continuous_const
    · intro x hx
      change x = a at hx
      subst x
      rw [atStart m a b ts rest.2,mul_div_cancel_right₀ _ (sub_ne_zero.mpr lt.ne'),add_sub_cancel]
    exact continuous_const.add ((continuous_const.mul
      (continuous_id.sub continuous_const)).div_const _)

lemma utility (hd : (WholeReference.model p).accepts d) (z : State p → ℝ) (s : State p) :
    Continuous (fun x : Space p =>
      (∑ c, immediate d true c (s c) (count (plan x) c) (total (plan x) c)) +
        d.discount * z (emptyState p)) := by
  apply Continuous.add _ continuous_const
  apply continuous_finset_sum
  intro c _
  have ok := hd.2.2.2.2.2.2.2.2.2.2.2.2.1 c
  obtain ⟨ord,hold,short,_⟩ := ok.2.2.2.2.2.2
  have ct : Continuous (fun x : Space p => total (plan x) c) :=
    continuous_finset_sum _ fun v _ => volCont c v
  have cn : Continuous (fun x : Space p => (count (plan x) c:ℝ)) := by
    simp only [count,plan,Nat.cast_sum]
    exact continuous_finset_sum _ fun v _ => visitsCont c v
  have st (f : Tariff) (hf : ordered f) : Continuous (tariff f) :=
    smooth _ _ _ _ hf
  simp only [immediate,↓reduceIte]
  apply Continuous.sub
  · exact (((st _ ord).comp ct).sub (continuous_const.mul cn)).sub
      ((st _ hold).comp (continuous_const.add ct))
  exact continuous_finset_sum _ (fun o _ =>
    continuous_const.mul ((st _ short).comp (continuous_const.max (continuous_const.sub ct))))

def entries (p : GParam) : List (Space p → ℝ) :=
  ((List.finRange p.customers).bind fun c => (List.finRange p.vehicles).map
      (fun v x => (x.1 c v:ℝ))) ++
  ((List.finRange p.customers).bind fun c => (List.finRange p.vehicles).map
      (fun v x => x.2 c v))

lemma vector (x : Space p) : (entries p).map (fun f => f x) = lexKey (plan x) := by
  simp only [entries,lexKey,List.map_append,List.bind_map,List.map_map,Function.comp_def,plan]

lemma contKey (f : Space p → ℝ) (h : f ∈ entries p) : Continuous f := by
  simp only [entries,List.mem_append,List.mem_bind,List.mem_map] at h
  rcases h with ⟨i,_,j,_,rfl⟩ | ⟨i,_,j,_,rfl⟩
  · exact visitsCont i j
  · exact volCont i j

lemma chooseLex (K : Set (Space p)) (hc : IsCompact K) (hne : K.Nonempty)
    (fs : List (Space p → ℝ)) (hf : ∀ f ∈ fs, Continuous f) :
    ∃ x ∈ K, ∀ y ∈ K, before (fs.map (fun f => f x)) (fs.map (fun f => f y)) := by
  induction fs generalizing K with
  | nil => exact ⟨_,hne.choose_spec,fun _ _ => Or.inl rfl⟩
  | cons f fs ih =>
    have cf := hf f (by simp)
    obtain ⟨x,hx,best⟩ := hc.exists_isMinOn hne cf.continuousOn
    obtain ⟨y,⟨hy,eq⟩,small⟩ := ih (K ∩ {w | f w = f x})
      (hc.inter_right (isClosed_eq cf continuous_const)) ⟨x,hx,rfl⟩
      (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    refine ⟨y,hy,?_⟩
    intro w hw
    rw [List.map_cons,List.map_cons,cons_iff]
    change f y = f x at eq
    exact ⟨eq.trans_le (best hw),fun h => small w ⟨hw,h.symm.trans eq⟩⟩


lemma improve (hd : (WholeReference.model p).accepts d)
    (z : State p → ℝ) (s : State p) (a : Itinerary p) (ha : allowed d s a) :
    ∃ b, improvedOK d z s b := by
  let K := {x : Space p | allowed d s (plan x)}
  let f := fun x : Space p =>
      (∑ c, immediate d true c (s c) (count (plan x) c) (total (plan x) c)) +
        d.discount * z (emptyState p)
  have hf : Continuous f := utility hd z s
  have compactK : IsCompact K := compact hd s
  have agree (x : Space p) (hx : x ∈ K) : f x = gain d z s (plan x) := by
    have normal := hd.2.2.2.2.2.2.2.2.2.2.1
    simp only [gain,Visits.reset hd _ _ hx,← Finset.sum_mul,normal,one_mul,f]
  obtain ⟨x,hx,best⟩ := compactK.exists_isMaxOn ⟨(a.visits,a.quantity),ha⟩ hf.continuousOn
  obtain ⟨y,⟨hy,eq⟩,small⟩ := chooseLex (K ∩ {v | f v = f x})
    (compactK.inter_right (isClosed_eq hf continuous_const)) ⟨x,hx,rfl⟩ (entries p) contKey
  change f y = f x at eq
  refine ⟨plan y,hy,?_⟩
  intro b hb
  let w : Space p := (b.visits,b.quantity)
  have hw : w ∈ K := hb
  have val : gain d z s b = f w := (agree w hw).symm
  rw [val,← agree y hy,eq]
  refine ⟨best hw,?_⟩
  intro h
  have e := small w ⟨hw,h⟩
  rw [vector,vector] at e
  exact e

lemma extend (hd : (WholeReference.model p).accepts d)
    (x : GPlan p) (hx : claim d x) : ∃ a, (WholeReference.model p).feasible d a ∧
      (∀ u : U p, u.val + 1 < p.updates → a u = x u) ∧
      (∀ u, (a u).customer = (x u).customer ∧ (a u).continuation = (x u).continuation) ∧
      ∀ u s, (WholeReference.model p).value d x u s ≤ (WholeReference.model p).value d a u s := by
  choose b hb using (fun u s => improve hd (x u).continuation s _ ((hx u).2 s).2.1)
  let a : GPlan p := fun u =>
    if u.val + 1 < p.updates then x u else {x u with improved := b u}
  have early (u : U p) (h : u.val + 1 < p.updates) : a u = x u := if_pos h
  have tables (u : U p) :
      (a u).customer = (x u).customer ∧ (a u).continuation = (x u).continuation := by
    dsimp [a]
    split <;> exact ⟨rfl,rfl⟩
  have ok (u : U p) (s : State p) : improvedOK d (a u).continuation s ((a u).improved s) := by
    by_cases lt : u.val + 1 < p.updates
    · rw [early u lt]
      have h := ((hx u).2 s).2
      exact ⟨h.1,fun w hw => ⟨(h.2 w hw).1 lt,(h.2 w hw).2⟩⟩
    · dsimp only [a]
      rw [if_neg lt]
      exact hb u s
  refine ⟨a,?_,early,tables,?_⟩
  · intro u
    have prev : priorPolicy d a u = priorPolicy d x u := by
      unfold priorPolicy
      split
      · rfl
      · rw [early _ (by simp;omega)]
    refine ⟨?_,?_⟩
    · change customerValues d (priorPolicy d a u) u (a u).customer
      rw [prev,(tables u).1]
      exact (hx u).1
    intro s
    have h := ((hx u).2 s).1
    refine ⟨?_,?_,ok u s⟩
    · rw [(tables u).1,(tables u).2]
      exact h.1
    · rw [(tables u).1,(tables u).2]
      exact h.2
  · intro u s
    have h := (ok u s).2 _ ((hx u).2 s).2.1
    rw [(tables u).2] at h
    change gain d (x u).continuation s _ ≤ gain d (a u).continuation s _
    rw [(tables u).2]
    exact h.1


lemma sameKey (f g : C p → V p → ℝ) (h : orderedKey f g) (k : orderedKey g f) :
    ∀ i j, f i j = g i j := by
  intro i j
  suffices step : ∀ n : ℕ, ∀ c : C p, c.val = n → ∀ v, f c v = g c v from step _ i rfl j
  intro n
  induction n using Nat.strong_induction_on with
  | h n row =>
    intro c hc v
    suffices step : ∀ m : ℕ, ∀ u : V p, u.val = m → f c u = g c u from step _ v rfl
    intro m
    induction m using Nat.strong_induction_on with
    | h m col =>
      intro u hu
      subst n m
      have pre (s : C p) (t : V p) (e : prior c u s t) : f s t = g s t := by
        rcases e with ht | ⟨he,ht⟩
        · exact row _ ht s rfl t
        have se : s = c := Fin.ext he
        subst s
        exact col _ ht t rfl
      exact le_antisymm (h c u pre) (k c u fun i j e => (pre i j e).symm)

lemma sameItinerary (a b : Itinerary p) (ha : before (lexKey a) (lexKey b))
    (hb : before (lexKey b) (lexKey a)) : a = b := by
  have h := (ties a b).mpr ha
  have k := (ties b a).mpr hb
  let f (w : Itinerary p) := fun i j => (w.visits i j:ℝ)
  have visits (v w : Itinerary p) (e : breaksTie v w) : orderedKey (f v) (f w) := by
    simp only [orderedKey,f,Nat.cast_inj,Nat.cast_le]
    exact e.1
  have same := sameKey _ _ (visits _ _ h) (visits _ _ k)
  simp only [f,Nat.cast_inj] at same
  have q := sameKey _ _ (h.2 same) (k.2 (fun i j => (same i j).symm))
  have e1 : a.visits = b.visits := funext fun i => funext (same i)
  have e2 : a.quantity = b.quantity := funext fun i => funext (q i)
  cases a
  cases b
  congr

lemma sameStep (hd : (WholeReference.model p).accepts d) {r : Policy p} {u : U p}
    {a b : Iteration p} (ha : step d r u a) (hb : step d r u b) : a = b := by
  have same : a.customer = b.customer := by
    funext c s k
    exact le_antisymm
      (Visits.minimal hd ha.1 (fun i j m => (hb.1 i j m).1) c s k)
      (Visits.minimal hd hb.1 (fun i j m => (ha.1 i j m).1) c s k)
  have val : a.continuation = b.continuation := by
    funext s
    obtain ⟨i,hi,ei⟩ := (ha.2 s).2.1
    obtain ⟨j,hj,ej⟩ := (hb.2 s).2.1
    apply le_antisymm
    · rw [← ei,same]
      exact (hb.2 s).1 i hi
    · rw [← ej,← same]
      exact (ha.2 s).1 j hj
  have action : a.improved = b.improved := by
    funext s
    have x := (ha.2 s).2.2.2 _ (hb.2 s).2.2.1
    have y := (hb.2 s).2.2.2 _ (ha.2 s).2.2.1
    rw [val] at x
    exact sameItinerary _ _ (x.2 (le_antisymm x.1 y.1)) (y.2 (le_antisymm y.1 x.1))
  cases a
  cases b
  congr

lemma unique (hd : (WholeReference.model p).accepts d)
    (x y : GPlan p) (hx : (WholeReference.model p).feasible d x)
    (hy : (WholeReference.model p).feasible d y) : x = y := by
  funext i
  suffices step : ∀ n : ℕ, ∀ u : U p, u.val = n → x u = y u from step _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u e
    have prev : priorPolicy d x u = priorPolicy d y u := by
      unfold priorPolicy
      split
      · rfl
      · rw [ih (u.val-1) (by omega) ⟨u.val-1,by omega⟩ rfl]
    have h : step d (priorPolicy d x u) u (x u) := hx u
    rw [prev] at h
    exact sameStep hd h (hy u)


def best (d : GInput p) (y : (submitted p).Raw d) :=
  ∀ z, (submitted p).feasible d z → ∀ u s, (submitted p).value d z u s ≤ (submitted p).value d y u s

lemma view (hd : (WholeReference.model p).accepts d)
    (y : (submitted p).Raw d) (hy : (submitted p).feasible d y) (u : U p) (s : State p) :
    (submitted p).value d y u s = if u.val + 1 = p.updates then
      (WholeReference.model p).value d ((submitted p).observe d y) u s else 0 := by
  change (if u.val+1 = p.updates then y.2.2.2.2 u s else 0) = _
  rw [(exposed y hy u s).trans (read_gain hd _ _ (allowed_choice y hy u s))]
  rfl

lemma project (hd : (WholeReference.model p).accepts d) (x : GPlan p)
    (hx : (WholeReference.model p).feasible d x) :
    ∃ y, (submitted p).feasible d y ∧ (submitted p).observe d y = x ∧ best d y := by
  have h : claim d x := by
    intro u
    refine ⟨(hx u).1,?_⟩
    intro s
    obtain ⟨a,b,c,t⟩ := (hx u).2 s
    exact ⟨⟨a,b⟩,c,fun z hz => ⟨fun _ => (t z hz).1,(t z hz).2⟩⟩
  obtain ⟨y,hy,eq⟩ := backward hd x h
  refine ⟨y,hy,eq,?_⟩
  intro z hz u s
  obtain ⟨a,ha,_,_,ge⟩ := extend hd _ (forward hd z hz)
  rw [view hd y hy,view hd z hz,eq,unique hd x a hx ha]
  split
  · exact ge u s
  exact le_rfl

lemma restore (hd : (WholeReference.model p).accepts d)
    (y : (submitted p).Raw d) (hy : (submitted p).feasible d y) (win : best d y) :
    (WholeReference.model p).feasible d ((submitted p).observe d y) := by
  have h := forward hd y hy
  obtain ⟨a,ha,_,tables,_⟩ := extend hd _ h
  obtain ⟨b,hb,ex,_⟩ := project hd a ha
  intro u
  refine ⟨(h u).1,?_⟩
  intro s
  have k := (h u).2 s
  refine ⟨k.1.1,k.1.2,k.2.1,?_⟩
  intro alt good
  refine ⟨?_,(k.2.2 alt good).2⟩
  by_cases early : u.val+1 < p.updates
  · exact (k.2.2 alt good).1 early
  have last : u.val + 1 = p.updates := by omega
  have le := win b hb u s
  rw [view hd y hy,view hd b hb,ex,if_pos last,if_pos last] at le
  have top := ((ha u).2 s).2.2.2 _ good
  have bound := top.1.trans le
  rw [(tables u).2] at bound
  exact bound

-- The original iteration constraints already require the final policy
-- improvement to be optimal. The submitted program maximizes exactly this
-- terminal vector instead. Earlier rewards are uniquely recoverable.
theorem valid :
    ∀ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d →
      (WholeReference.model p).sense = .max ∧ (submitted p).sense = .max ∧
      ((∃ x, (WholeReference.model p).feasible d x) ↔ ∃ y, (submitted p).feasible d y) ∧
      (∀ x, (WholeReference.model p).feasible d x →
        (∀ z, (WholeReference.model p).feasible d z → z = x) ∧
        ∃ y, (submitted p).feasible d y ∧ (submitted p).observe d y = x ∧ best d y) ∧
      (∀ y, (submitted p).feasible d y →
        (best d y ↔ (WholeReference.model p).feasible d ((submitted p).observe d y)) ∧
        (∀ u : U p, u.val+1 = p.updates →
          (submitted p).value d y u =
            (WholeReference.model p).value d ((submitted p).observe d y) u) ∧
        ∃ x, (WholeReference.model p).feasible d x ∧
          (∀ u : U p, u.val+1 < p.updates → x u = (submitted p).observe d y u) ∧
          ∀ u s, (WholeReference.model p).value d ((submitted p).observe d y) u s ≤
            (WholeReference.model p).value d x u s) := by
  intro p d hd
  refine ⟨rfl,rfl,⟨?_,?_⟩,fun x hx => ⟨fun z hz => unique hd z x hz hx,project hd x hx⟩,?_⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,_⟩ := project hd x hx
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx,_⟩ := extend hd _ (forward hd y hy)
    exact ⟨x,hx⟩
  intro y hy
  refine ⟨⟨restore hd y hy,?_⟩,?_,?_⟩
  · intro h z hz u s
    obtain ⟨a,ha,_,_,ge⟩ := extend hd _ (forward hd z hz)
    rw [view hd z hz,view hd y hy, unique hd _ _ h ha]
    split
    · exact ge u s
    exact le_rfl
  · intro u last
    funext s
    rw [view hd y hy, if_pos last]
  · obtain ⟨x,hx,early,_,ge⟩ := extend hd _ (forward hd y hy)
    exact ⟨x,hx,early,ge⟩

end
end Transfer39
#print axioms Transfer39.valid
