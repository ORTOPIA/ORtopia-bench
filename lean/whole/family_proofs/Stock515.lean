import Parameterized
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- One product, one period, stock 2 and deterministic demand 2-price.
An observable fair coin is included in F₀. Nothing about this information
changes inventory or the law of demand. A price rule determined by opening
inventory cannot use the coin to choose different first-period quotes. -/
namespace Stock515
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

abbrev Vec := Fin 1 → ℝ
abbrev Stock := {s : Vec // ∀ i, 0 ≤ s i}
-- Each nonnegative stock has a canonical history. The second initial
-- history is represented by none and has exactly the same stock.
abbrev Hist := Option Stock
abbrev p : Parameter := ⟨1,1,Hist,Bool⟩
abbrev Rule := Hist → Vec
abbrev Code := Fin 1 → Vec → Hist
abbrev Info := ℕ → (Bool → Prop) → Prop
abbrev Noise := Vec → (Vec → ℝ) → ℝ
abbrev Tests := (Vec → ℝ) → Prop
abbrev L1 := Rule → (Bool → ℝ) → Prop

def initial : Stock := ⟨fun _ => 2, by intro i; norm_num⟩
def history (w : Bool) : Hist := if w then none else some initial

def data : Input p where
  initial := initial.val
  inMenu := fun v => ∀ i, 0 ≤ v i ∧ v i ≤ 2
  rate := fun v i => 2 - v i
  noise := fun _ _ _ _ => 0
  observed := fun _ w _ => history w
  stock := fun m w n i =>
    if n = 0 then initial.val i else max 0 (initial.val i - (2 - m (history w) i))
  almostSure := fun _ pred => ∀ w, pred w
  expect := fun _ f => (f false + f true)/2

def encode : Code := by
  classical
  exact fun _ s => if h : ∀ i, 0 ≤ s i then some ⟨s,h⟩ else none
def info : Info := fun _ _ => True
def noise : Noise := fun _ f => f (fun _ => 0)
def tests : Tests := fun f => Measurable f ∧ ∃ C, ∀ s, |f s| ≤ C
def finiteLone : L1 := fun _ f => ∃ C, ∀ w, |f w| ≤ C

theorem admitted : (model p).accepts data := by
  refine ⟨by decide,by decide,initial.property,?_⟩
  intro v hv i
  exact ⟨(hv i).1,sub_nonneg.mpr (hv i).2⟩

theorem external :
    externalInputs p data encode info noise tests finiteLone :=
  ⟨⟨by decide,by decide⟩,initial.property,fun _ _ _ => rfl⟩

theorem publicLegal (x : Plan p) : (model p).feasible data x ↔
    ∀ h, data.inMenu (x.post h) := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro w
  refine ⟨fun _ => rfl,?_⟩
  intro t i
  have e : t.val = 0 := by have ht : t.val < 1 := t.isLt; omega
  simp [data,e]

-- A valid history-based rule according to the unmodified public graph.
def splitQuote : Plan p := ⟨fun h _ => match h with
  | none => 2
  | some _ => 1⟩

theorem publicSplit : (model p).feasible data splitQuote := by
  apply (publicLegal splitQuote).mpr
  intro h i
  cases h <;> norm_num [data,splitQuote]

theorem revenue : (model p).value data splitQuote = (1:ℝ)/2 := by
  change modelValue p data encode info noise tests finiteLone splitQuote = _
  norm_num [modelValue,p,data,splitQuote,history,initial,Fin.sum_univ_one,min_def]

theorem impossible (c : Code) (f : Info) (q : Noise) (b : Tests) (l : L1) :
    ¬ feasibleRows p data c f q b l splitQuote := by
  intro hx
  have eq := hx.2.2.2.2.1 0 false true rfl
  have e := congrFun eq 0
  norm_num [data,history,splitQuote] at e

theorem separation (c : Code) (f : Info) (q : Noise) (b : Tests) (l : L1) :
    ¬ samePairs p data c f q b l := by
  intro heq
  obtain ⟨x,hx,obs,_⟩ := ((heq admitted).2 splitQuote (1/2)).mpr ⟨splitQuote,publicSplit,rfl,revenue⟩
  change x = splitQuote at obs
  subst x
  exact impossible c f q b l hx

end
end Stock515
#print axioms Stock515.admitted
#print axioms Stock515.external
#print axioms Stock515.publicLegal
#print axioms Stock515.publicSplit
#print axioms Stock515.revenue
#print axioms Stock515.impossible
#print axioms Stock515.separation

namespace Stock515
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

def regular (x : Plan p) : Prop :=
  Measurable (fun s : Vec => x.post (encode 0 (fun i => max 0 (s i))))

def deterministic (x : Plan p) : Prop :=
  x.post none = x.post (some initial)

private theorem codeOnStock (t : Fin 1) (s : Stock) :
    encode t s.val = some s := by
  unfold encode
  rw [dif_pos s.property]

private theorem fixed (x : Plan p) (hx : deterministic x) (w : Bool) :
    x.post (history w) = x.post (some initial) := by
  cases w
  · rfl
  · exact hx

private theorem finite (m : Rule) (f : Bool → ℝ) : finiteLone m f := by
  refine ⟨max |f false| |f true|,?_⟩
  intro w
  cases w
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem correctedRows (x : Plan p) :
    feasibleRows p data encode info noise tests finiteLone x ↔
    (model p).feasible data x ∧ regular x ∧ deterministic x := by
  constructor
  · intro hx
    have hd : deterministic x := hx.2.2.2.2.1 0 true false rfl
    refine ⟨(publicLegal x).mpr ?_,hx.2.1 0,hd⟩
    have legal (s : Stock) : data.inMenu (x.post (some s)) := by
      rw [← codeOnStock 0 s]
      exact hx.1 0 s.val s.property
    intro h
    cases h with
    | none => unfold deterministic at hd; rw [hd]; exact legal initial
    | some s => exact legal s
  · rintro ⟨hx,hm,hd⟩
    have legal := (publicLegal x).mp hx
    refine ⟨fun _ _ _ => legal _,?_,fun _ => rfl,?_,?_,?_,?_,?_,?_,?_,?_,finite _ _⟩
    · intro _
      exact hm
    · intro t w
      have et : t.val = 0 := by have ht : t.val < 1 := t.isLt; omega
      change x.post (history w) = x.post (encode t (data.stock x.post w t.val))
      rw [et]
      change x.post (history w) = x.post (encode t initial.val)
      rw [codeOnStock]
      exact fixed x hd w
    · intro t w v _
      exact (fixed x hd w).trans (fixed x hd v).symm
    · exact fun _ _ => legal _
    · exact ⟨fun _ _ _ => trivial,fun _ _ _ => trivial⟩
    · exact fun _ _ _ => trivial
    · exact fun _ _ _ _ => rfl
    · intro t event i _
      simp [data]
    · intro t w i
      rw [max_comm]
      exact (hx.2 w).2 t i

theorem correctedPairs (x : Plan p) (v : ℝ) :
    submittedPairs p data encode info noise tests finiteLone x v ↔
    (model p).feasible data x ∧ regular x ∧ deterministic x ∧ (model p).value data x = v := by
  constructor
  · rintro ⟨z,hz,e,hv⟩
    change z = x at e
    subst z
    obtain ⟨hx,hm,hd⟩ := (correctedRows x).mp hz
    exact ⟨hx,hm,hd,hv⟩
  · rintro ⟨hx,hm,hd,hv⟩
    exact ⟨x,(correctedRows x).mpr ⟨hx,hm,hd⟩,rfl,hv⟩

theorem isolated : regular splitQuote ∧ ¬ deterministic splitQuote := by
  have eq : (fun s : Vec => splitQuote.post (encode 0 (fun i => max 0 (s i)))) =
      (fun _ : Vec => (fun _ : Fin 1 => (1:ℝ))) := by
    funext s
    have pos : ∀ i, (0:ℝ) ≤ max 0 (s i) := fun _ => le_max_left _ _
    unfold encode
    rw [dif_pos pos]
    rfl
  constructor
  · unfold regular
    rw [eq]
    exact measurable_const
  · intro h
    have hi := congrFun h 0
    norm_num [splitQuote] at hi
end
end Stock515
#print axioms Stock515.correctedRows
#print axioms Stock515.correctedPairs
#print axioms Stock515.isolated




/- Arbitrary horizon and item count. The laws below identify the exact
interface requirements needed to compare policies on the public histories.
No regularity, probability or integrability axiom is added to Lean. -/
namespace General515
open WholeReference Classical
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open scoped BigOperators

abbrev T (p : Parameter) := Fin p.nPeriod
abbrev I (p : Parameter) := Fin p.nItem
abbrev Vec (p : Parameter) := I p → ℝ
abbrev Rule (p : Parameter) := p.Hist → Vec p
abbrev Code (p : Parameter) := T p → Vec p → p.Hist
abbrev Info (p : Parameter) := ℕ → (p.Omega → Prop) → Prop
abbrev Noise (p : Parameter) := Vec p → (Vec p → ℝ) → ℝ
abbrev Tests (p : Parameter) := (Vec p → ℝ) → Prop
abbrev L1 (p : Parameter) := Rule p → (p.Omega → ℝ) → Prop

variable {p : Parameter} (d : Input p) (c : Code p) (f : Info p)
  (q : Noise p) (b : Tests p) (l : L1 p)

def price (m : Rule p) (w : p.Omega) (t : T p) : Vec p := m (d.observed m w t)
def shock (m : Rule p) (w : p.Omega) (t : T p) : Vec p := d.noise w t (price d m w t)
def regular (m : Rule p) :=
  ∀ t : T p, Measurable (fun s : Vec p => m (c t (fun i => max 0 (s i))))
def stockOnly (m : Rule p) :=
  ∀ t : T p, ∀ w : p.Omega, price d m w t = m (c t (d.stock m w t.val))

/-- Histories must be covered by encoded inventory states or actual
observations. The latter alternative only uses positive-probability
points. With inventory as history the first alternative always suffices. -/
structure Compatible : Prop where
  initial : ∀ m w, d.stock m w 0 = d.initial
  monotone : ∀ m (A B : p.Omega → Prop), (∀ w, A w → B w) →
    d.almostSure m A → d.almostSure m B
  finiteAll : ∀ m (A : T p → p.Omega → Prop), (∀ t, d.almostSure m (A t)) →
    d.almostSure m (fun w => ∀ t, A t w)
  covered : ∀ m h, (∃ t s, (∀ i, 0 ≤ s i) ∧ c t s = h) ∨
    (∃ t w, d.observed m w t = h ∧ ∀ A, d.almostSure m A → A w)

def information (m : Rule p) :=
  (∀ t : T p, ∀ i r, f t.val (fun w => price d m w t i ≤ r)) ∧
  (∀ t : T p, ∀ i r, f t.val (fun w => d.stock m w t.val i ≤ r)) ∧
  (∀ t : T p, ∀ i r, f (t.val+1) (fun w => shock d m w t i ≤ r))

def conditional (m : Rule p) :=
  (∀ t : T p, ∀ h g, f t.val h ∧ b g →
    d.expect m (fun w => if h w then g (shock d m w t) else 0) =
    d.expect m (fun w => if h w then q (price d m w t) g else 0)) ∧
  (∀ t : T p, ∀ h i, f t.val h →
    d.expect m (fun w => if h w then shock d m w t i else 0) = 0)

def integrable (m : Rule p) := l m (fun w =>
  ∑ t : T p, |∑ i : I p, price d m w t i *
    min (d.rate (price d m w t) i + shock d m w t i) (d.stock m w t.val i)|)

def business (m : Rule p) := regular c m ∧ stockOnly d c m ∧
  information d f m ∧ conditional d f q b m ∧ integrable d l m

private def transition (m : Rule p) (t : T p) (w : p.Omega) :=
  ∀ i, d.stock m w (t.val+1) i = max 0
    (d.stock m w t.val i - (d.rate (price d m w t) i + shock d m w t i))

theorem matchingRows (ok : Compatible d c) (x : Plan p) :
    feasibleRows p d c f q b l x ↔
      (model p).feasible d x ∧ business d c f q b l x.post := by
  constructor
  · rintro ⟨domain,reg,init,rule,_,actual,⟨ip,is⟩,ie,law,mean,steps,fin⟩
    refine ⟨⟨?_,?_⟩,reg,rule,⟨ip,is,ie⟩,⟨law,mean⟩,fin⟩
    · intro h
      rcases ok.covered x.post h with ⟨t,s,hs,rfl⟩ | ⟨t,w,rfl,support⟩
      · exact domain t s hs
      · exact support _ (actual t)
    · have ht : ∀ t, d.almostSure x.post (transition d x.post t) := by
        intro t
        refine ok.monotone _ _ _ ?_ (steps t)
        intro w hw i
        unfold price shock
        rw [max_comm]
        exact hw i
      refine ok.monotone _ _ _ ?_ (ok.finiteAll x.post _ ht)
      intro w hw
      exact ⟨fun i => congrFun (init w) i,hw⟩
  · rintro ⟨⟨domain,steps⟩,reg,rule,⟨ip,is,ie⟩,⟨law,mean⟩,fin⟩
    refine ⟨fun _ _ _ => domain _,reg,ok.initial _,rule,?_,?_,⟨ip,is⟩,ie,law,mean,?_,fin⟩
    · intro t w v eq
      exact (rule t w).trans ((congrArg (fun s => x.post (c t s)) eq).trans (rule t v).symm)
    · exact fun t => ok.monotone _ _ _ (fun _ _ => domain _) steps
    · intro t
      refine ok.monotone _ _ _ ?_ steps
      intro w hw i
      rw [max_comm]
      exact hw.2 t i

theorem matchingPairs (ok : Compatible d c) (x : Plan p) (v : ℝ) :
    submittedPairs p d c f q b l x v ↔
    (model p).feasible d x ∧ business d c f q b l x.post ∧ (model p).value d x = v := by
  constructor
  · rintro ⟨z,hz,e,hv⟩
    change z = x at e
    subst z
    obtain ⟨hx,hb⟩ := (matchingRows d c f q b l ok x).mp hz
    exact ⟨hx,hb,hv⟩
  · rintro ⟨hx,hb,hv⟩
    exact ⟨x,(matchingRows d c f q b l ok x).mpr ⟨hx,hb⟩,rfl,hv⟩

theorem exactScope (ok : Compatible d c) (admitData : (model p).accepts d) :
    samePairs p d c f q b l ↔
    ∀ x : Plan p, (model p).feasible d x → business d c f q b l x.post := by
  constructor
  · intro h x hx
    have hm := ((h admitData).2 x ((model p).value d x)).mpr ⟨x,hx,rfl,rfl⟩
    exact ((matchingPairs d c f q b l ok x _).mp hm).2.1
  · intro h _
    refine ⟨rfl,?_⟩
    intro y v
    rw [matchingPairs d c f q b l ok]
    constructor
    · rintro ⟨hy,_,hv⟩
      exact ⟨y,hy,rfl,hv⟩
    · rintro ⟨z,hz,e,hv⟩
      change z = y at e
      subst y
      exact ⟨hz,h z hz,hv⟩

end
end General515
#print axioms General515.matchingRows
#print axioms General515.matchingPairs
#print axioms General515.exactScope

/- With one possible path, zero noise and no supplementary signals, the
public history can be the period. Constant extensions at each period encode
every on-path price schedule. This comparison does not distinguish values of
a pricing function at unreachable stocks. -/
namespace Deterministic515
open WholeReference General515
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev prm (h n : ℕ) : Parameter := ⟨h, n, Fin h, Unit⟩
abbrev V (n : ℕ) := Fin n → ℝ
structure Market (n : ℕ) where
  initial : V n
  menu : V n → Prop
  rate : V n → V n
  nonneg : ∀ i, 0 ≤ initial i
  prices : ∀ v, menu v → ∀ i, 0 ≤ v i ∧ 0 ≤ rate v i

variable {h n : ℕ} (a : Market n)

def stock (m : Fin h → V n) : ℕ → V n
  | 0 => a.initial
  | t+1 => if ht : t < h then
    fun i => max 0 (stock m t i - a.rate (m ⟨t,ht⟩) i)
    else stock m t

def data (h : ℕ) : Input (prm h n) where
  initial := a.initial
  inMenu := a.menu
  rate := a.rate
  noise := fun _ _ _ _ => 0
  observed := fun _ _ t => t
  stock := fun m _ => stock a m
  almostSure := fun _ P => P ()
  expect := fun _ g => g ()

def code (h n : ℕ) : Code (prm h n) := fun t _ => t
def allInfo (h n : ℕ) : Info (prm h n) := fun _ _ => True
def zeroNoise (h n : ℕ) : Noise (prm h n) := fun _ g => g (fun _ => 0)
def boundedTest (h n : ℕ) : Tests (prm h n) := fun g => Measurable g ∧ ∃ C, ∀ v, |g v| ≤ C
def finiteL1 (h n : ℕ) : L1 (prm h n) := fun _ g => ∃ C, ∀ w, |g w| ≤ C

theorem admitted (ht : 0 < h) (hn : 0 < n) : (model (prm h n)).accepts (data a h) :=
  ⟨ht,hn,a.nonneg,a.prices⟩

theorem external (ht : 0 < h) (hn : 0 < n) :
    externalInputs (prm h n) (data a h) (code h n) (allInfo h n)
      (zeroNoise h n) (boundedTest h n) (finiteL1 h n) :=
  ⟨⟨ht,hn⟩,a.nonneg,fun _ _ _ => rfl⟩

theorem compatible (h : ℕ) : Compatible (data a h) (code h n) where
  initial := fun _ _ => rfl
  monotone := fun _ _ _ imp => imp ()
  finiteAll := fun _ _ proofs t => proofs t
  covered := fun _ t => Or.inl ⟨t,a.initial,a.nonneg,rfl⟩

theorem posted (m : Plan (prm h n)) : (model (prm h n)).feasible (data a h) m ↔
    ∀ t, a.menu (m.post t) := by
  refine ⟨fun hm => hm.1,fun hm => ⟨hm,fun _ => rfl,?_⟩⟩
  intro t i
  change stock a m.post (t.val+1) i =
    max 0 (stock a m.post t.val i - (a.rate (m.post t) i + 0))
  rw [stock, dif_pos t.isLt, add_zero]

theorem same (ht : 0 < h) (hn : 0 < n) :
    samePairs (prm h n) (data a h) (code h n) (allInfo h n)
      (zeroNoise h n) (boundedTest h n) (finiteL1 h n) := by
  apply (exactScope _ _ _ _ _ _ (compatible a h) (admitted a ht hn)).mpr
  intro m _
  have finite (g : Unit → ℝ) : finiteL1 h n m.post g :=
    ⟨|g ()|, fun u => by cases u; exact le_rfl⟩
  refine ⟨?_,fun _ _ => rfl,?_,?_,finite _⟩
  · intro t
    change Measurable (fun _ : V n => m.post t)
    exact measurable_const
  · exact ⟨fun _ _ _ => trivial,fun _ _ _ => trivial,fun _ _ _ => trivial⟩
  · refine ⟨fun _ _ _ _ => rfl,?_⟩
    intro t prior _ _
    simp [data,shock]

end
end Deterministic515
#print axioms Deterministic515.admitted
#print axioms Deterministic515.external
#print axioms Deterministic515.compatible
#print axioms Deterministic515.posted
#print axioms Deterministic515.same

namespace Deterministic515
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {h n : ℕ} (a : Market n)

abbrev Policy (h n : ℕ) := Fin h → V n → V n

def legal (π : Policy h n) :=
  (∀ t, Measurable (fun s : V n => π t (fun i => max 0 (s i)))) ∧
  (∀ t s, (∀ i, 0 ≤ s i) → a.menu (π t s))

def inventory (π : Policy h n) : ℕ → V n
  | 0 => a.initial
  | t+1 => if ht : t < h then
      fun i => max 0 (inventory π t i - a.rate (π ⟨t,ht⟩ (inventory π t)) i)
    else inventory π t

def schedule (π : Policy h n) : Plan (prm h n) :=
  ⟨fun t => π t (inventory a π t.val)⟩

theorem stateMatches (π : Policy h n) (k : ℕ) :
    stock a (schedule a π).post k = inventory a π k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stock, inventory, ih]
    split
    · rfl
    · rfl

theorem nonnegative (π : Policy h n) (k : ℕ) : ∀ i, 0 ≤ inventory a π k i := by
  induction k with
  | zero => exact a.nonneg
  | succ k ih =>
    rw [inventory]
    split
    · exact fun _ => le_max_left _ _
    · exact ih

-- The observable schedule and reward are preserved in both directions.
theorem allSchedules (m : Plan (prm h n)) :
    (model (prm h n)).feasible (data a h) m ↔
      ∃ π : Policy h n, legal a π ∧ schedule a π = m := by
  rw [posted]
  constructor
  · intro hm
    refine ⟨fun t _ => m.post t, ⟨fun _ => measurable_const,fun t _ _ => hm t⟩,rfl⟩
  · rintro ⟨π,hπ,rfl⟩
    exact fun t => hπ.2 t _ (nonnegative a π t.val)

def revenue (π : Policy h n) : ℝ :=
  ∑ t : Fin h, ∑ i : Fin n, π t (inventory a π t.val) i *
    min (a.rate (π t (inventory a π t.val)) i) (inventory a π t.val i)

theorem valueMatches (π : Policy h n) :
    (model (prm h n)).value (data a h) (schedule a π) = revenue a π := by
  change (∑ t : Fin h, ∑ i : Fin n, (schedule a π).post t i *
    min (a.rate ((schedule a π).post t) i + 0) (stock a (schedule a π).post t.val i)) = _
  simp only [stateMatches,add_zero]
  rfl

theorem priceAndValue (ht : 0 < h) (hn : 0 < n) (m : Plan (prm h n)) (v : ℝ) :
    submittedPairs (prm h n) (data a h) (code h n) (allInfo h n)
      (zeroNoise h n) (boundedTest h n) (finiteL1 h n) m v ↔
    ∃ π : Policy h n, legal a π ∧ schedule a π = m ∧ revenue a π = v := by
  rw [((same a ht hn (admitted a ht hn)).2 m v)]
  constructor
  · rintro ⟨z,hz,obs,hv⟩
    obtain ⟨π,hπ,e⟩ := (allSchedules a z).mp hz
    change z = m at obs
    subst z
    exact ⟨π,hπ,obs,(valueMatches a π).symm.trans hv⟩
  · rintro ⟨π,hπ,rfl,rfl⟩
    exact ⟨schedule a π,(allSchedules a _).mpr ⟨π,hπ,rfl⟩,rfl,valueMatches a π⟩
end
end Deterministic515
#print axioms Deterministic515.stateMatches
#print axioms Deterministic515.allSchedules
#print axioms Deterministic515.valueMatches
#print axioms Deterministic515.priceAndValue

/- A sufficient condition allowing random demand, multiple sales dates
and countably many history labels. Conditional kernels and the filtration
are supplied by the input. This lemma does not infer a noise law. -/
namespace Atomic515
open WholeReference General515 Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
attribute [local instance] Classical.propDecidable
open scoped BigOperators
variable {p : Parameter} (d : Input p) (c : Code p) (f : Info p)
  (q : Noise p) (b : Tests p) (l : L1 p)

structure MarketLaw : Prop where
  domain : Compatible d c
  measurableCell : ∀ t h, MeasurableSet {s : Vec p | c t (fun i => max 0 (s i)) = h}
  canonical : ∀ m w t, d.observed m w t = c t (d.stock m w t.val)
  preDemand : ∀ m (t : T p) (S : p.Hist → Prop),
    f t.val (fun w => S (d.observed m w t))
  preStock : ∀ m (t : T p) i r, f t.val (fun w => d.stock m w t.val i ≤ r)
  endShock : ∀ m (t : T p) i r, f (t.val+1) (fun w => shock d m w t i ≤ r)
  shockLaw : ∀ m : Rule p, (∀ h, d.inMenu (m h)) → conditional d f q b m
  boundedL1 : ∀ m (g : p.Omega → ℝ), (∃ C, ∀ w, |g w| ≤ C) → l m g

-- Countability is only used for the preimage of a Borel set of prices.
theorem priceRule [Countable p.Hist]
    (cells : ∀ t h, MeasurableSet {s : Vec p | c t (fun i => max 0 (s i)) = h})
    (m : Rule p) : regular c m := by
  intro t S _
  have decomposition :
      (fun s : Vec p => m (c t (fun i => max 0 (s i)))) ⁻¹' S =
      ⋃ h : {h : p.Hist // m h ∈ S}, {s : Vec p | c t (fun i => max 0 (s i)) = h.val} := by
    ext s
    rw [Set.mem_iUnion]
    constructor
    · intro hs
      exact ⟨⟨_,hs⟩,rfl⟩
    · rintro ⟨⟨h,mh⟩,he⟩
      change c t (fun i => max 0 (s i)) = h at he
      subst h
      exact mh
  rw [decomposition]
  exact MeasurableSet.iUnion (fun _ => cells _ _)

theorem finitePayoff [Fintype p.Omega] (g : p.Omega → ℝ) :
    ∃ C, ∀ w, |g w| ≤ C := by
  refine ⟨∑ w, |g w|, fun w => ?_⟩
  exact Finset.single_le_sum (f := fun u => |g u|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)

theorem stochastic [Countable p.Hist] [Fintype p.Omega]
    (public : (model p).accepts d) (extras : externalInputs p d c f q b l)
    (law : MarketLaw d c f q b l) :
    externalInputs p d c f q b l ∧ samePairs p d c f q b l := by
  refine ⟨extras,(exactScope d c f q b l law.domain public).mpr ?_⟩
  intro x hx
  refine ⟨priceRule c law.measurableCell _,?_,?_,law.shockLaw _ hx.1,?_⟩
  · intro t w
    exact congrArg x.post (law.canonical x.post w t)
  · refine ⟨?_,law.preStock x.post,law.endShock x.post⟩
    intro t i r
    exact law.preDemand x.post t (fun h => x.post h i ≤ r)
  · exact law.boundedL1 _ _ (finitePayoff _)
end
end Atomic515
#print axioms Atomic515.priceRule
#print axioms Atomic515.finitePayoff
#print axioms Atomic515.stochastic

/- One product, one sales period, an independent fair shock ±1. Demand
can be negative, as allowed by the stated sales and stock equations.
A single opening inventory is reachable, so the observable is the price. -/
namespace FairShock515
open WholeReference General515 Atomic515
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev p : Parameter := ⟨1,1,Unit,Bool⟩

def eps (w : Bool) : Fin 1 → ℝ := fun _ => if w then 1 else -1

def data : Input p where
  initial := fun _ => 2
  inMenu := fun v => ∀ i, 0 ≤ v i ∧ v i ≤ 2
  rate := fun v i => 2 - v i
  noise := fun w _ _ => eps w
  observed := fun _ _ _ => ()
  stock := fun m w n i => if n = 0 then 2 else max 0 (2 - ((2 - m () i) + eps w i))
  almostSure := fun _ P => ∀ w, P w
  expect := fun _ g => (g false + g true)/2

def code : Code p := fun _ _ => ()
def info : Info p := fun n P => n = 0 → (P false ↔ P true)
def kernel : Noise p := fun _ g => (g (eps false) + g (eps true))/2
def tests : Tests p := fun g => Measurable g ∧ ∃ C, ∀ v, |g v| ≤ C
def finiteL1 : L1 p := fun _ g => ∃ C, ∀ w, |g w| ≤ C

theorem admitted : (model p).accepts data := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro i
    norm_num [data]
  · intro v hv i
    exact ⟨(hv i).1,sub_nonneg.mpr (hv i).2⟩

theorem external : externalInputs p data code info kernel tests finiteL1 := by
  refine ⟨⟨by decide,by decide⟩,?_,?_⟩
  · intro i
    norm_num [data]
  · intro v _ _
    norm_num [kernel,eps]

theorem market : MarketLaw data code info kernel tests finiteL1 := by
  refine ⟨?_,?_,fun _ _ _ => rfl,?_,?_,?_,?_,fun _ _ h => h⟩
  · refine ⟨fun _ _ => rfl, fun _ _ _ imp h w => imp w (h w),
      fun _ _ h w t => h t w,?_⟩
    intro m h
    exact Or.inr ⟨0,false,Subsingleton.elim _ _,fun _ h => h false⟩
  · intro t h
    cases h
    simp [code,p]
  · exact fun _ _ _ _ => Iff.rfl
  · intro m t i r ht
    simp [data,ht]
  · intro m t i r ht
    exact False.elim (Nat.succ_ne_zero t.val ht)
  · intro m _
    constructor
    · rintro t h g ⟨hf,_⟩
      have ht : t.val = 0 := by have a : t.val < 1 := t.isLt; omega
      have e := hf ht
      by_cases h0 : h false
      · have h1 := e.mp h0
        simp [data,shock,kernel,h0,h1]
      · have h1 := mt e.mpr h0
        simp [data,shock,kernel,h0,h1]
    · intro t h i hf
      have ht : t.val = 0 := by have a : t.val < 1 := t.isLt; omega
      have e := hf ht
      by_cases h0 : h false
      · have h1 := e.mp h0
        norm_num [data,shock,eps,h0,h1]
      · have h1 := mt e.mpr h0
        simp [data,shock,h0,h1]

theorem same : samePairs p data code info kernel tests finiteL1 := by
  haveI : Countable p.Hist := inferInstanceAs (Countable Unit)
  haveI : Fintype p.Omega := inferInstanceAs (Fintype Bool)
  exact (stochastic data code info kernel tests finiteL1 admitted external market).2

theorem allQuotes (m : Plan p) :
    (model p).feasible data m ↔ data.inMenu (m.post ()) := by
  refine ⟨fun h => h.1 (),fun h => ⟨?_,?_⟩⟩
  · intro u
    cases u
    exact h
  · intro w
    refine ⟨fun _ => rfl,?_⟩
    intro t i
    have e : t.val = 0 := by have a : t.val < 1 := t.isLt; omega
    simp [data,e]
end
end FairShock515
#print axioms FairShock515.admitted
#print axioms FairShock515.external
#print axioms FairShock515.market
#print axioms FairShock515.same
#print axioms FairShock515.allQuotes

/- P0515: the A4 law conditional on posted price does not imply the
same law conditional on all pre-demand information. F₀ is allowed to
reveal the amplitude, but not the sign, of a symmetric shock.
One product, one period; no previous shocks; the posted price depends
only on the single opening inventory. This compares a fixed filtration,
not just an optimal value after forgetting the exogenous signal. -/
namespace Signal515
open WholeReference Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
attribute [local instance] Classical.propDecidable

abbrev V := Fin 1 → ℝ
abbrev Stock := {s : V // ∀ i, 0 ≤ s i}
abbrev W := Option Bool
abbrev p : Parameter := ⟨1,1,Stock,W⟩
abbrev Policy := Stock → V
abbrev Code := Fin 1 → V → Stock
abbrev Info := ℕ → (W → Prop) → Prop
abbrev Kernel := V → (V → ℝ) → ℝ
abbrev Tests := (V → ℝ) → Prop
abbrev L1 := Policy → (W → ℝ) → Prop

def initial : Stock := ⟨fun _ => 2, by intro i; norm_num⟩
def encode : Code := fun _ s => ⟨fun i => max 0 (s i),fun _ => le_max_left _ _⟩
def eps : W → V
  | none => fun _ => 0
  | some false => fun _ => -1
  | some true => fun _ => 1

def E (g : W → ℝ) : ℝ := (2 * g none + g (some false) + g (some true))/4
def F : Info := fun n h => n = 0 → (h (some false) ↔ h (some true))
def Q : Kernel := fun _ g => E (fun w => g (eps w))
def tests : Tests := fun g => Measurable g ∧ ∃ C, ∀ v, |g v| ≤ C
def finiteL1 : L1 := fun _ g => ∃ C, ∀ w, |g w| ≤ C

def data : Input p where
  initial := initial.val
  inMenu := fun v => ∀ i, 0 ≤ v i ∧ v i ≤ 2
  rate := fun v i => 2 - v i
  noise := fun w _ _ => eps w
  observed := fun _ _ _ => initial
  stock := fun m w n i => if n = 0 then 2 else max 0 (2 - ((2 - m initial i) + eps w i))
  almostSure := fun _ h => ∀ w, h w
  expect := fun _ => E

theorem admitted : (model p).accepts data := by
  refine ⟨by decide,by decide,initial.property,?_⟩
  intro v hv i
  exact ⟨(hv i).1,sub_nonneg.mpr (hv i).2⟩

theorem external : externalInputs p data encode F Q tests finiteL1 := by
  refine ⟨⟨by decide,by decide⟩,initial.property,?_⟩
  intro v _ _
  norm_num [Q,E,eps]

theorem publicPolicy (x : Plan p) : (model p).feasible data x ↔
    ∀ s, data.inMenu (x.post s) := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro w
  refine ⟨fun _ => rfl,?_⟩
  intro t i
  have e : t.val = 0 := by have ht : t.val < 1 := t.isLt; omega
  simp [data,e]

def quote : Plan p := ⟨fun _ _ => 1⟩

theorem quoteLegal : (model p).feasible data quote := by
  apply (publicPolicy quote).mpr
  intro s i
  norm_num [data,quote]

theorem revenue : (model p).value data quote = (1:ℝ) := by
  change modelValue p data encode F Q tests finiteL1 quote = _
  norm_num [modelValue,p,data,E,quote,eps,Fin.sum_univ_one,min_def]

theorem regular : ∀ t, Measurable (fun s : V =>
    quote.post (encode t (fun i => max 0 (s i)))) :=
  fun _ => measurable_const

theorem stockPrice (m : Policy) (w : W) (t : Fin 1) :
    m (data.observed m w t) = m (encode t (data.stock m w t.val)) := by
  have e : t.val = 0 := by omega
  apply congrArg m
  apply Subtype.ext
  funext i
  norm_num [data,encode,e,initial]

theorem observedShock (i : Fin 1) (r : ℝ) :
    F 1 (fun w => eps w i ≤ r) := by simp [F]

theorem predictable (m : Policy) (i : Fin 1) (r : ℝ) :
    F 0 (fun w => m (data.observed m w 0) i ≤ r) := fun _ => Iff.rfl

theorem bounded (w : W) (i : Fin 1) : |eps w i| ≤ 1 := by
  rcases w with _ | (_ | _) <;> norm_num [eps]

-- The full A4 conditional law, testing every price event and every
-- real function of the shock. Earlier-shock history is empty.
theorem givenPrice (m : Policy) (A : V → Prop) (g : V → ℝ) :
    E (fun w => if A (m (data.observed m w 0)) then g (eps w) else 0) =
    E (fun w => if A (m (data.observed m w 0)) then Q (m initial) g else 0) := by
  by_cases h : A (m initial)
  · simp [data,h,E,Q]
    ring
  · simp [data,h,E]

theorem predrawMean (h : W → Prop) (i : Fin 1) (prior : F 0 h) :
    E (fun w => if h w then eps w i else 0) = 0 := by
  have e := prior rfl
  by_cases a : h (some false)
  · have c := e.mp a
    norm_num [E,eps,a,c]
  · have c := mt e.mpr a
    norm_num [E,eps,a,c]

def silent : W → Prop := fun w => w = none
def active : W → Prop := fun w => w ≠ none
def test (v : V) : ℝ := if v 0 = 0 then 1 else 0

theorem legalTest : tests test := by
  constructor
  · have h : MeasurableSet {v : V | v 0 = 0} :=
      (measurableSet_singleton (0:ℝ)).preimage (measurable_pi_apply 0)
    exact Measurable.ite h measurable_const measurable_const
  · refine ⟨1,?_⟩
    intro v
    unfold test
    split <;> norm_num

theorem discrepancy :
    E (fun w => if silent w then test (eps w) else 0) = 1/2 ∧
    E (fun w => if silent w then Q (quote.post initial) test else 0) = 1/4 := by
  norm_num [E,silent,Q,test,eps]

-- No price-only kernel can match both observable signal events.
theorem impossible (m : Plan p) (c : Code) (q : Kernel) (l : L1) :
    ¬ feasibleRows p data c F q tests l m := by
  intro hx
  have law := hx.2.2.2.2.2.2.2.2.1
  have h0 := law 0 silent test ⟨by simp [F,silent],legalTest⟩
  have h1 := law 0 active test ⟨by simp [F,active],legalTest⟩
  norm_num [data,E,silent,active,test,eps] at h0 h1
  linarith

theorem separation (c : Code) (q : Kernel) (l : L1) :
    ¬ samePairs p data c F q tests l := by
  intro eq
  obtain ⟨x,hx,_,_⟩ := ((eq admitted).2 quote 1).mpr ⟨quote,quoteLegal,rfl,revenue⟩
  exact impossible x c q l hx

end
end Signal515

#print axioms Signal515.admitted
#print axioms Signal515.external
#print axioms Signal515.publicPolicy
#print axioms Signal515.quoteLegal
#print axioms Signal515.revenue
#print axioms Signal515.regular
#print axioms Signal515.stockPrice
#print axioms Signal515.observedShock
#print axioms Signal515.predictable
#print axioms Signal515.bounded
#print axioms Signal515.givenPrice
#print axioms Signal515.predrawMean
#print axioms Signal515.legalTest
#print axioms Signal515.discrepancy
#print axioms Signal515.impossible
#print axioms Signal515.separation

namespace Signal515
open WholeReference Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
attribute [local instance] Classical.propDecidable

-- For the same physical paths and law, forget only the pre-season
-- amplitude signal. The original inventory-price strategy now passes.
def natural : Info := fun n h => n = 0 → ∀ w, h w ↔ h none

theorem subInfo (n : ℕ) (h : W → Prop) (hh : natural n h) : F n h :=
  fun hn => (hh hn _).trans (hh hn _).symm

theorem strictInfo : F 0 silent ∧ ¬ natural 0 silent := by
  refine ⟨by simp [F,silent],?_⟩
  intro h
  have s := (h rfl (some false)).mpr (show silent none from rfl)
  simp [silent] at s

theorem naturalOutside : externalInputs p data encode natural Q tests finiteL1 := by
  refine ⟨⟨by decide,by decide⟩,initial.property,?_⟩
  intro v _ _
  norm_num [Q,E,eps]

theorem finiteAll (m : Policy) (g : W → ℝ) : finiteL1 m g := by
  refine ⟨max |g none| (max |g (some false)| |g (some true)|),?_⟩
  rintro (_ | (_ | _))
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

def borel (x : Plan p) := ∀ t, Measurable (fun s : V =>
    x.post (encode t (fun i => max 0 (s i))))

theorem reducedRows (x : Plan p) :
    feasibleRows p data encode natural Q tests finiteL1 x ↔
    (model p).feasible data x ∧ borel x := by
  constructor
  · intro h
    refine ⟨(publicPolicy x).mpr ?_,h.2.1⟩
    intro s
    have r : encode 0 s.val = s := by
      apply Subtype.ext
      funext i
      exact max_eq_right (s.property i)
    rw [← r]
    exact h.1 0 s.val s.property
  · rintro ⟨h,regularity⟩
    have menu := (publicPolicy x).mp h
    refine ⟨fun _ _ _ => menu _,regularity,fun _ => rfl,
      fun t w => stockPrice x.post w t,fun _ _ _ _ => rfl,
      fun _ _ => menu _,?_,?_,?_,?_,?_,finiteAll _ _⟩
    · refine ⟨fun _ _ _ _ _ => Iff.rfl,?_⟩
      intro t i r ht w
      simp [data,ht]
    · intro t i r ht
      exact False.elim (Nat.succ_ne_zero t.val ht)
    · rintro t h g ⟨prior,_⟩
      have ht : t.val = 0 := by have e : t.val < 1 := t.isLt; omega
      have a := prior ht (some false)
      have b := prior ht (some true)
      by_cases h0 : h none
      · simp [data,E,Q,h0,a.mpr h0,b.mpr h0]
        ring
      · simp [data,E,h0,mt a.mp h0,mt b.mp h0]
    · intro t h i prior
      have ht : t.val = 0 := by have e : t.val < 1 := t.isLt; omega
      rw [ht] at prior
      exact predrawMean h i (subInfo 0 h prior)
    · intro t w i
      rw [max_comm]
      exact (h.2 w).2 t i

theorem naturalPairs (x : Plan p) (v : ℝ) :
    submittedPairs p data encode natural Q tests finiteL1 x v ↔
    (model p).feasible data x ∧ borel x ∧ (model p).value data x = v := by
  constructor
  · rintro ⟨z,hz,hobs,hv⟩
    change z = x at hobs
    subst z
    obtain ⟨hh,hb⟩ := (reducedRows x).mp hz
    exact ⟨hh,hb,hv⟩
  · rintro ⟨hh,hb,hv⟩
    exact ⟨x,(reducedRows x).mpr ⟨hh,hb⟩,rfl,hv⟩

theorem isolate :
    submittedPairs p data encode natural Q tests finiteL1 quote 1 ∧
    ¬ submittedPairs p data encode F Q tests finiteL1 quote 1 := by
  refine ⟨(naturalPairs quote 1).mpr ⟨quoteLegal,regular,revenue⟩,?_⟩
  rintro ⟨x,hx,_,_⟩
  exact impossible x encode Q finiteL1 hx

end
end Signal515
#print axioms Signal515.subInfo
#print axioms Signal515.strictInfo
#print axioms Signal515.naturalOutside
#print axioms Signal515.finiteAll
#print axioms Signal515.reducedRows
#print axioms Signal515.naturalPairs
#print axioms Signal515.isolate

namespace Signal515
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

-- The remaining scalar assumptions of the market. All price kernels
-- coincide, so the diagonal coupling gives cost zero for every pair.
def rate (x : ℝ) := 2 - x
def rev (x : ℝ) := x * rate x

theorem menuRate (x : ℝ) (i : Fin 1) :
    data.rate (fun _ => x) i = rate x := rfl

theorem invert (x : ℝ) : rate (rate x) = x := by unfold rate; ring

theorem closedRange (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 2) :
    rate x ∈ Set.Icc (0:ℝ) 2 := by
  rcases h with ⟨a,b⟩
  unfold rate
  exact ⟨sub_nonneg.mpr b,sub_le_self _ a⟩

theorem decreasing {x y : ℝ} (h : x < y) : rate y < rate x := by
  exact sub_lt_sub_left h _

theorem interiorMax (x : ℝ) (hx : x ≠ 1) : rev x < rev 1 := by
  have e : rev 1 - rev x = (x-1)^2 := by unfold rev rate; ring
  exact sub_pos.mp (e.symm ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr hx))

theorem strict (x y a : ℝ) (h : x ≠ y) (h0 : 0 < a) (h1 : a < 1) :
    a * rev x + (1-a) * rev y < rev (a*x + (1-a)*y) := by
  have e : rev (a*x + (1-a)*y) - (a * rev x + (1-a) * rev y) =
      a*(1-a)*(x-y)^2 := by unfold rev rate; ring
  rw [← sub_pos,e]
  exact mul_pos (mul_pos h0 (sub_pos.mpr h1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

theorem smooth (x : ℝ) :
    HasDerivAt rev (2 - 2*x) x ∧
    HasDerivAt (fun t : ℝ => 2 - 2*t) (-2) x ∧
    HasDerivAt (fun _ : ℝ => (-2:ℝ)) 0 x := by
  have h : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  have c : HasDerivAt (fun _ : ℝ => (2:ℝ)) 0 x := hasDerivAt_const x 2
  refine ⟨?_,?_,hasDerivAt_const x (-2)⟩
  · unfold rev rate
    convert h.mul (c.sub h) using 1
    ring
  · convert c.sub (c.mul h) using 1
    ring

theorem revenueBound (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 2) (hy : y ∈ Set.Icc (0:ℝ) 2) :
    |rev x - rev y| ≤ 2 * |x-y| := by
  rcases hx with ⟨x0,x1⟩
  rcases hy with ⟨y0,y1⟩
  have e : rev x - rev y = (2-x-y)*(x-y) := by unfold rev rate; ring
  rw [e,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

def diagonal (f : V → V → ℝ) : ℝ := E (fun w => f (eps w) (eps w))

theorem coupling (v u : V) :
    (∀ g, diagonal (fun x _ => g x) = Q v g) ∧
    (∀ g, diagonal (fun _ y => g y) = Q u g) ∧
    diagonal (fun x y => (x 0-y 0)^2) = 0 :=
  ⟨fun _ => rfl,fun _ => rfl,by norm_num [diagonal,E]⟩

end
end Signal515
#print axioms Signal515.menuRate
#print axioms Signal515.invert
#print axioms Signal515.closedRange
#print axioms Signal515.decreasing
#print axioms Signal515.interiorMax
#print axioms Signal515.strict
#print axioms Signal515.smooth
#print axioms Signal515.revenueBound
#print axioms Signal515.coupling

/- Exact remaining restriction in P0515 with possibly uncountable demand,
state and price spaces. The A4/B4 joint-history identity is an input
hypothesis, not inferred from the fields of WholeReference.Input. -/
namespace Filtration515
open WholeReference General515 Classical
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {p : Parameter} (d : Input p) (c : Code p) (f : Info p)
  (q : Noise p) (b : Tests p) (l : L1 p)

def admissible (x : Plan p) : Prop :=
  (model p).feasible d x ∧ regular c x.post ∧ stockOnly d c x.post ∧ integrable d l x.post

-- The recorded price and the strictly earlier vector shocks.
abbrev Records (p : Parameter) (t : T p) := Vec p × (Fin t.val → Vec p)
def record (m : Rule p) (t : T p) (w : p.Omega) : Records p t :=
  (price d m w t, fun j => shock d m w ⟨j.val,lt_trans j.isLt t.isLt⟩)

def generated (m : Rule p) (t : T p) (h : p.Omega → Prop) : Prop :=
  ∃ S : Set (Records p t), MeasurableSet S ∧ ∀ w, h w ↔ record d m t w ∈ S

def testEq (m : Rule p) (t : T p) (h : p.Omega → Prop) (g : Vec p → ℝ) :=
  d.expect m (fun w => if h w then g (shock d m w t) else 0) =
  d.expect m (fun w => if h w then q (price d m w t) g else 0)

-- Exactly the events that cannot be represented by price and shock history.
def extraSignals (m : Rule p) :=
  ∀ (t : T p) h g, f t.val h → ¬ generated d m t h → b g → testEq d q m t h g

structure Physical : Prop where
  domain : Compatible d c
  stockNonneg : ∀ x, admissible d c l x → ∀ w (t : T p) i,
    0 ≤ d.stock x.post w t.val i
  opening : ∀ x, admissible d c l x → ∀ (t : T p) (S : Set (Vec p)),
    MeasurableSet S → f t.val (fun w => d.stock x.post w t.val ∈ S)
  closing : ∀ x, admissible d c l x → ∀ (t : T p) i r,
    f (t.val+1) (fun w => shock d x.post w t i ≤ r)
  mean : ∀ x, admissible d c l x → ∀ (t : T p) h i, f t.val h →
    d.expect x.post (fun w => if h w then shock d x.post w t i else 0) = 0
  -- A4/B4 as a conditional moment identity for all joint Borel events.
  joint : ∀ x, admissible d c l x → ∀ (t : T p) (S : Set (Records p t)) g,
    MeasurableSet S → b g → testEq d q x.post t (fun w => record d x.post t w ∈ S) g

theorem priceIsKnown (law : Physical d c f q b l) (x : Plan p) (hx : admissible d c l x) :
    information d f x.post := by
  refine ⟨?_,?_,law.closing x hx⟩
  · intro t i r
    let decision := fun s : Vec p => x.post (c t (fun j => max 0 (s j)))
    have hm : Measurable decision := hx.2.1 t
    have hs : MeasurableSet {s : Vec p | decision s i ≤ r} :=
      measurableSet_le ((measurable_pi_apply i).comp hm) measurable_const
    have h := law.opening x hx t _ hs
    have eq : (fun w => price d x.post w t i ≤ r) =
        (fun w => d.stock x.post w t.val ∈ {s : Vec p | decision s i ≤ r}) := by
      funext w
      have state : (fun j => max 0 (d.stock x.post w t.val j)) =
          d.stock x.post w t.val := funext (fun j => max_eq_right (law.stockNonneg x hx w t j))
      change (price d x.post w t i ≤ r) = (decision (d.stock x.post w t.val) i ≤ r)
      dsimp only [decision]
      rw [state,hx.2.2.1 t w]
    rw [eq]
    exact h
  · intro t i r
    exact law.opening x hx t {s : Vec p | s i ≤ r}
      (measurableSet_le (measurable_pi_apply i) measurable_const)

theorem kernel (law : Physical d c f q b l) (x : Plan p) (hx : admissible d c l x) :
    conditional d f q b x.post ↔ extraSignals d f q b x.post := by
  constructor
  · exact fun h t e g he _ hg => h.1 t e g ⟨he,hg⟩
  · intro he
    refine ⟨?_,law.mean x hx⟩
    rintro t e g ⟨prior,test⟩
    by_cases gen : generated d x.post t e
    · obtain ⟨S,hs,eq⟩ := gen
      have ee : e = fun w => record d x.post t w ∈ S :=
        funext (fun w => propext (eq w))
      rw [ee]
      exact law.joint x hx t S g hs test
    · exact he t e g prior gen test

theorem withSignals (law : Physical d c f q b l) (x : Plan p) (v : ℝ) :
    submittedPairs p d c f q b l x v ↔
    admissible d c l x ∧ extraSignals d f q b x.post ∧ (model p).value d x = v := by
  rw [matchingPairs d c f q b l law.domain x v]
  constructor
  · rintro ⟨feas,⟨reg,stock,_,noise,fin⟩,hv⟩
    have hx : admissible d c l x := ⟨feas,reg,stock,fin⟩
    exact ⟨hx,(kernel d c f q b l law x hx).mp noise,hv⟩
  · rintro ⟨hx,sig,hv⟩
    exact ⟨hx.1,⟨hx.2.1,hx.2.2.1,priceIsKnown d c f q b l law x hx,
      (kernel d c f q b l law x hx).mpr sig,hx.2.2.2⟩,hv⟩

-- No finiteness, countability or bounded-price hypothesis.
theorem withoutSignals (law : Physical d c f q b l)
    (natural : ∀ x, admissible d c l x → ∀ (t : T p) h, f t.val h → generated d x.post t h)
    (x : Plan p) (v : ℝ) :
    submittedPairs p d c f q b l x v ↔
    admissible d c l x ∧ (model p).value d x = v := by
  rw [withSignals d c f q b l law]
  refine ⟨fun h => ⟨h.1,h.2.2⟩,?_⟩
  rintro ⟨hx,hv⟩
  exact ⟨hx,fun t h _ prior ng _ => False.elim (ng (natural x hx t h prior)),hv⟩

end
end Filtration515
#print axioms Filtration515.priceIsKnown
#print axioms Filtration515.kernel
#print axioms Filtration515.withSignals
#print axioms Filtration515.withoutSignals

/- A fixed admissible probability space with genuinely extra pre-sale
information. This proves the signal example meets the hypotheses of
the unrestricted theorem and fails exactly the extra-event clause. -/
namespace Applied515
open WholeReference Filtration515 Signal515
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem covered : General515.Compatible data encode where
  initial := fun _ _ => rfl
  monotone := fun _ _ _ imp h w => imp w (h w)
  finiteAll := fun _ _ h w t => h t w
  covered := by
    intro m s
    refine Or.inl ⟨0,s.val,s.property,?_⟩
    apply Subtype.ext
    funext i
    exact max_eq_right (s.property i)

theorem blind (m : Policy) (t : Fin 1) (w : W) :
    record data m t w = record data m t none := by
  apply Prod.ext
  · rfl
  · funext j
    have hj : j.val < t.val := j.isLt
    omega

theorem newEvent (m : Policy) : ¬ generated data m 0 silent := by
  rintro ⟨S,_,hs⟩
  have hit := (hs none).mp (show silent none from rfl)
  have other : record data m 0 (some true) ∈ S := by
    rw [blind m 0 (some true)]
    exact hit
  have clash := (hs (some true)).mpr other
  simp [silent] at clash

theorem physical : Physical data encode F Q tests finiteL1 := by
  refine ⟨covered,?_,?_,?_,?_,?_⟩
  · intro x _ w t i
    have ht : t.val = 0 := by have a : t.val < 1 := t.isLt; omega
    norm_num [data,ht]
  · intro x _ t S _ ht
    simp [data,ht]
  · intro x _ t i r ht
    exact False.elim (Nat.succ_ne_zero _ ht)
  · intro x _ t h i hh
    have ht : t.val = 0 := by have a : t.val < 1 := t.isLt; omega
    rw [ht] at hh
    exact predrawMean h i hh
  · intro x _ t S g _ _
    let A : V → Prop := fun _ => record data x.post t none ∈ S
    have e : (fun w => record data x.post t w ∈ S) =
        (fun w => A (x.post (data.observed x.post w 0))) := by
      funext w
      rw [blind x.post t w]
    rw [e]
    exact givenPrice x.post A g

theorem legal : admissible data encode finiteL1 quote :=
  ⟨quoteLegal,regular,fun t w => stockPrice quote.post w t,finiteAll _ _⟩

theorem extraFails (x : Plan p) (hx : admissible data encode finiteL1 x) :
    ¬ extraSignals data F Q tests x.post := by
  intro sig
  have h := (withSignals data encode F Q tests finiteL1 physical x
    ((model p).value data x)).mpr ⟨hx,sig,rfl⟩
  obtain ⟨z,hz,_,_⟩ := h
  exact impossible z encode Q finiteL1 hz

theorem fixedInput :
    externalInputs p data encode F Q tests finiteL1 ∧
    Physical data encode F Q tests finiteL1 ∧
    admissible data encode finiteL1 quote ∧
    (model p).value data quote = (1 : ℝ) ∧
    ¬ extraSignals data F Q tests quote.post ∧
    ¬ submittedPairs p data encode F Q tests finiteL1 quote 1 :=
  ⟨external,physical,legal,revenue,extraFails quote legal,isolate.2⟩

end
end Applied515
#print axioms Applied515.covered
#print axioms Applied515.blind
#print axioms Applied515.newEvent
#print axioms Applied515.physical
#print axioms Applied515.legal
#print axioms Applied515.extraFails
#print axioms Applied515.fixedInput
