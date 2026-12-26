set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
noncomputable section
namespace Spring
open Classical WholeReference Water MeasureTheory Set
attribute [local instance] Classical.propDecidable
open scoped ENNReal BigOperators
variable {d : Data} {x : Policy} {n : Nat}

-- Connect the control recursion compiled from the typed expression.
def history (d : Data) (x : Policy) (w : Path) (n : Nat) :=
  Nat.rec (motive := fun _ => S) (d.initialWater,d.initialAge)
    (fun i s => Water.change s (act x w i) (w i)) n

theorem same (d : Data) (x : Policy) (w : Path) : history d x w = stock d x w := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    change Water.change (history d x w n) (act x w n) (w n) = _
    rw [ih,stockStep]

-- Recover the extended nonnegative real number from all rational
-- lower bounds. This includes negative arguments and requires no cap.
def amount (z : ℝ) : ℝ≥0∞ :=
  ⨆ m : Nat, ⨆ k : Nat, if (m:ℝ) ≤ z * ((k+1 : Nat):ℝ) then
    (m:ℝ≥0∞) / ((k+1 : Nat):ℝ≥0∞) else 0

theorem realAmount (z : ℝ) : amount z = ENNReal.ofReal z := by
  apply le_antisymm
  · apply iSup_le
    intro m
    apply iSup_le
    intro k
    have pos : (0:ℝ) < ((k+1:Nat):ℝ) := by positivity
    split
    · have e := ENNReal.ofReal_le_ofReal ((div_le_iff pos).mpr (by assumption : (m:ℝ) ≤ z * ((k+1:Nat):ℝ)))
      simpa only [ENNReal.ofReal_div_of_pos pos,ENNReal.ofReal_natCast] using e
    · exact bot_le
  · by_contra! small
    have finite := ne_top_of_lt (lt_of_lt_of_le small le_top)
    obtain ⟨q,lo,hi⟩ := exists_rat_btwn (ENNReal.toReal_lt_of_lt_ofReal small)
    have pos : (0:ℝ) < (q:ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg lo
    have sign : 0 ≤ q := by exact_mod_cast pos.le
    have numerator := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr sign)
    have denominator := Nat.sub_add_cancel (show 1 ≤ q.den from q.den_pos)
    have rat : (q:ℝ) = (q.num.natAbs:ℝ) / (q.den:ℝ) := by
      have id : ((q.num.natAbs:Nat):ℝ) = (q.num:ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a:ℝ)) numerator
      rw [Rat.cast_def,id]
    have pden : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
    have smallQ : (q.num.natAbs:ℝ) ≤ z * (q.den:ℝ) := by
      rw [rat] at hi
      exact (div_le_iff pden).mp hi.le
    have inside : ENNReal.ofReal (q:ℝ) ≤ amount z := by
      refine le_iSup_of_le q.num.natAbs (le_iSup_of_le (q.den-1) ?_)
      rw [denominator,if_pos smallQ,rat,ENNReal.ofReal_div_of_pos pden,
        ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
    have bigger := (ENNReal.ofReal_lt_ofReal_iff pos).mpr lo
    rw [ENNReal.ofReal_toReal finite] at bigger
    exact (not_le.mpr bigger) inside

theorem value (hd : valid d) (y : (submitted ()).Raw d) :
    (submitted ()).value d y = (gold ()).value d y.1 := by
  apply lintegral_congr_ae
  filter_upwards [positive hd] with w hw
  rw [if_pos hw]
  apply tsum_congr
  intro n
  change amount (d.discount ^ n * (d.purchaseCost * (act y.1 w n).2 +
      d.lostCost * max (w n - (water (history d y.1 w n) (act y.1 w n) + (act y.1 w n).2)) 0 +
      (d.health (age (history d y.1 w n) (act y.1 w n) : ℝ) *
        min (water (history d y.1 w n) (act y.1 w n) + (act y.1 w n).2) (w n) +
        if (act y.1 w n).1 then d.flushCost * (history d y.1 w n).1 else 0))) =
    ENNReal.ofReal (d.discount ^ n * stage d y.1 w n)
  rw [realAmount,same,← expenseEq,← add_assoc (_ + _)]
  rfl

-- The submitted controller quantifies over every sigma algebra that
-- measures the coordinate cuts. Use its own quantifier in both directions.
def cylinder (Q : (Hist n → Prop) → Prop) :=
  Q (fun _ => True) ∧ (∀ E, Q E → Q (fun h => ¬ E h)) ∧
    (∀ f : Nat → Hist n → Prop, (∀ i, Q (f i)) → Q (fun h => ∃ i, f i h)) ∧
    ((∀ r : ℝ, Q (fun h => h.2.1 ≤ r)) ∧ (∀ r : ℝ, Q (fun h => (h.2.2:ℝ) ≤ r))) ∧
    ∀ j, ((∀ r : ℝ, Q (fun h => (h.1 j).1.1 ≤ r)) ∧
          (∀ r : ℝ, Q (fun h => ((h.1 j).1.2:ℝ) ≤ r))) ∧
          Q (fun h => (h.1 j).2.1.1 = true) ∧ (∀ r : ℝ, Q (fun h => (h.1 j).2.1.2 ≤ r)) ∧
          ∀ r : ℝ, Q (fun h => (h.1 j).2.2 ≤ r)

theorem standard (n : Nat) : cylinder (n:=n) (fun E => MeasurableSet {h | E h}) := by
  have cast : Measurable (fun a : Nat => (a:ℝ)) := measurable_of_countable _
  refine ⟨by simp,fun _ e => e.compl,?_,⟨?_,?_⟩,?_⟩
  · intro f e
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion e
  · intro r;exact measurableSet_le measurable_snd.fst measurable_const
  · intro r;exact measurableSet_le (cast.comp measurable_snd.snd) measurable_const
  · intro j
    have q : Measurable (fun h : Hist n => h.1 j) := (measurable_pi_apply j).comp measurable_fst
    exact ⟨⟨fun _ => measurableSet_le q.fst.fst measurable_const,
              fun _ => measurableSet_le (cast.comp q.fst.snd) measurable_const⟩,
            q.snd.fst.fst (measurableSet_singleton true),
            fun _ => measurableSet_le q.snd.fst.snd measurable_const,
            fun _ => measurableSet_le q.snd.snd measurable_const⟩

def admissible (d : Data) (h : Hist n) :=
  good d h.2 ∧ ∀ j, good d (h.1 j).1 ∧ 0 ≤ (h.1 j).2.1.2 ∧ 0 ≤ (h.1 j).2.2

def encode (d : Data) (x : Policy) : (submitted ()).Raw d :=
  (x,fun n h => if admissible d h then flush x n h else false,
     fun n h b => if admissible d h then order x n h b else 0)

theorem canRead (d : Data) (hx : ∀ n, Measurable (x.action n)) (n : Nat)
    (Q : (Hist n → Prop) → Prop) (H : cylinder Q) :
    Q (fun h => (encode d x).2.1 n h = true) ∧
      ∀ b r, Q (fun h => (encode d x).2.2 n h b ≤ r) := by
  letI : MeasurableSpace (Hist n) :=
    { MeasurableSet' := Q
      measurableSet_empty := by
        have h := H.2.1 _ H.1
        simpa only [not_true] using h
      measurableSet_compl := H.2.1
      measurableSet_iUnion := by
        intro f hf
        rw [show (⋃ i, f i) = {h | ∃ i, f i h} from (Set.setOf_exists (fun i h => f i h)).symm]
        exact H.2.2.1 f hf }
  have zero {t : Hist n → ℝ} (h : ∀ r, Q (fun z => t z ≤ r)) :
      MeasurableSet {z | 0 ≤ t z} :=
    measurableSet_le measurable_const (measurable_of_Iic h)
  have legal {t : Hist n → S} (h : (∀ r, Q (fun z => (t z).1 ≤ r)) ∧
      (∀ r, Q (fun z => ((t z).2:ℝ) ≤ r))) : MeasurableSet {z | good d (t z)} := by
    have b : MeasurableSet {z | ((t z).2:ℝ) ≤ (d.gapLimit:ℝ)} := h.2 d.gapLimit
    simp only [Nat.cast_le] at b
    exact (zero h.1).inter b
  have rest : MeasurableSet {h : Hist n | admissible d h} := by
    refine (legal (t:=fun h => h.2) H.2.2.2.1).inter ?_
    change MeasurableSet {h : Hist n | ∀ j, good d (h.1 j).1 ∧ 0 ≤ (h.1 j).2.1.2 ∧ 0 ≤ (h.1 j).2.2}
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro j
    have h := H.2.2.2.2 j
    exact (legal (t:=fun z => (z.1 j).1) h.1).inter ((zero h.2.2.1).inter (zero h.2.2.2))
  have dm : Measurable (@demands n) :=
    measurable_pi_lambda _ (fun j => measurable_of_Iic (H.2.2.2.2 j).2.2.2)
  have F : Measurable ((encode d x).2.1 n) :=
    Measurable.ite rest ((hx n).comp dm).fst measurable_const
  have B (b : Bool) : Measurable (fun h => (encode d x).2.2 n h b) :=
    Measurable.ite rest ((hx n).comp dm).snd measurable_const
  exact ⟨F (measurableSet_singleton true),fun b r => B b measurableSet_Iic⟩

theorem controllers (y : (submitted ()).Raw d) (hy : (submitted ()).feasible d y) (n : Nat) :
    Measurable (y.2.1 n) ∧ ∀ b, Measurable (fun h => y.2.2 n h b) := by
  have h := hy.2.1 n _ (standard n)
  constructor
  · have e : y.2.1 n = fun s => if y.2.1 n s = true then true else false := by
      funext s
      cases (y.2.1 n s) <;> rfl
    rw [e]
    exact Measurable.ite h.1 measurable_const measurable_const
  · exact fun b => measurable_of_Iic (h.2 b)

-- A negative recorded demand is off support. Normalize this case as
-- required by the public policy, preserving every nonnegative path.
def clean (x : Policy) : Policy := ⟨fun n z =>
  if ∀ j, 0 ≤ z j then x.action n z else (false,0)⟩

theorem cleanPath (d : Data) (x : Policy) (w : Path) (hw : ∀ i, 0 ≤ w i) (n : Nat) :
    stock d (clean x) w n = stock d x w n ∧ act (clean x) w n = act x w n := by
  have e : ∀ i, act (clean x) w i = act x w i :=
    fun i => if_pos (fun j : Fin i => hw j.val)
  refine ⟨?_, e n⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [stockStep,stockStep,ih,e]

theorem nonneg (n : Nat) : MeasurableSet {z : Fin n → ℝ | ∀ j, 0 ≤ z j} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter (fun j => measurableSet_le measurable_const (measurable_pi_apply j))

theorem cleanOriginal (hx : original d x) : original d (clean x) := by
  refine ⟨fun n => Measurable.ite (nonneg n) (hx.1 n) measurable_const,?_⟩
  intro w hw n
  rw [(cleanPath d x w hw n).1,(cleanPath d x w hw n).2]
  exact hx.2 w hw n

theorem padOk (z : Fin n → ℝ) (hz : ∀ j, 0 ≤ z j) (i : Nat) : 0 ≤ pad z i := by
  unfold pad;split
  · exact hz _
  · exact le_rfl

theorem actPad (x : Policy) (z : Fin n → ℝ) : act x (pad z) n = x.action n z := by
  unfold act
  congr 1
  funext j
  exact dif_pos j.isLt

theorem closed (x : Policy) (z : Fin n → ℝ) (hz : ¬ ∀ j, 0 ≤ z j) :
    (clean x).action n z = (false,0) := if_neg hz

theorem accepted (hx : original d x) (w : Path) (hw : ∀ n, 0 ≤ w n) (n : Nat) :
    admissible d (report d x w n) :=
  ⟨(hx.2 w hw n).1,fun j => ⟨(hx.2 w hw j.val).1,(hx.2 w hw j.val).2.1,hw j.val⟩⟩

theorem encodeFeasible (hx : original d x) :
    (submitted ()).feasible d (encode d (clean x)) := by
  have h := cleanOriginal hx
  refine ⟨?_,canRead d h.1,fun _ => closed x,?_,?_,?_,?_⟩
  · intro n z
    change (∀ b, 0 ≤ if admissible d z then order (clean x) n z b else 0) ∧
      (¬ admissible d z → (if admissible d z then flush (clean x) n z else false) = false ∧
        ∀ b, (if admissible d z then order (clean x) n z b else 0) = 0)
    by_cases use : admissible d z
    · have pos := (h.2 (pad (demands z)) (padOk _ (fun j => (use.2 j).2.2)) n).2.1
      rw [actPad] at pos
      exact ⟨fun b => (if_pos use).symm ▸ pos,fun e => (e use).elim⟩
    · simp [use]
  · intro w hw _ _ n
    let r : Hist n := (fun j => (history d (clean x) w j.val,act (clean x) w j.val,w j.val),
                        history d (clean x) w n)
    change (act (clean x) w n).1 = (encode d (clean x)).2.1 n r ∧
      (act (clean x) w n).2 = (encode d (clean x)).2.2 n r (act (clean x) w n).1
    have leg : admissible d r := by dsimp only [r];rw [same];exact accepted h w hw n
    simp only [encode,if_pos leg]
    exact ⟨rfl,rfl⟩
  · intro w hw _ _ n
    let a := act (clean x) w n
    let s := history d (clean x) w n
    change 0 ≤ a.2 ∧ a.2 ≤ d.capacity-water s a ∧ 0 ≤ water s a+a.2 ∧ water s a+a.2 ≤ d.capacity
    dsimp only [s,a]
    rw [same]
    obtain ⟨u,v⟩ := h.2 w hw n
    have b := bounds d _ _ _ (hw n) u v
    exact ⟨v.1,v.2.1,b.2.1,b.2.2.1⟩
  · intro w hw _ _ n
    change 0 ≤ (history d (clean x) w (n+1)).1 ∧ (history d (clean x) w (n+1)).1 ≤ d.capacity
    rw [same,stockStep]
    obtain ⟨u,v⟩ := h.2 w hw n
    exact ⟨le_max_right _ _,(bounds d _ _ _ (hw n) u v).2.2.2⟩
  · intro w hw _ _ n
    change (history d (clean x) w n).2 ≤ d.gapLimit ∧
      ((history d (clean x) w n).2 = d.gapLimit → (act (clean x) w n).1 = true)
    rw [same]
    obtain ⟨u,v⟩ := h.2 w hw n
    exact ⟨u.2,(bounds d _ _ _ (hw n) u v).1⟩

-- Conversely, the adapted controller induces a measurable public policy
-- by induction on the history length, with no new measurability premise.
theorem implements (y : (submitted ()).Raw d) (hy : (submitted ()).feasible d y)
    (w : Path) (hw : ∀ j, 0 ≤ w j) (n : Nat) :
    (act y.1 w n).1 = y.2.1 n (report d y.1 w n) ∧
    (act y.1 w n).2 = y.2.2 n (report d y.1 w n) (act y.1 w n).1 := by
  let r : Hist n := (fun j => (history d y.1 w j.val,act y.1 w j.val,w j.val),history d y.1 w n)
  have eq : r = report d y.1 w n := by dsimp only [r];rw [same];rfl
  rw [← eq]
  exact hy.2.2.2.1 w hw n

theorem reportM (d : Data) (n : Nat) (hx : ∀ j < n, Measurable (x.action j)) :
    Measurable (fun z => report d x (pad z) n : (Fin n → ℝ) → Hist n) := by
  have mA (j : Nat) (hj : j < n) : Measurable (fun w => act x w j) :=
    (hx j hj).comp (measurable_pi_lambda _ (fun i => measurable_pi_apply i.val))
  have mS (j : Nat) (hj : j ≤ n) : Measurable (fun w => stock d x w j) := by
    induction j with
    | zero => exact measurable_const
    | succ j ih =>
      simp only [stockStep]
      exact changeM (ih (by omega)) (mA j hj) (measurable_pi_apply j)
  have m : Measurable (fun w => report d x w n) :=
    (measurable_pi_lambda _ (fun j : Fin n => (mS j.val j.isLt.le).prod_mk
      ((mA j.val j.isLt).prod_mk (measurable_pi_apply j.val)))).prod_mk (mS n le_rfl)
  apply m.comp
  apply measurable_pi_lambda
  intro j
  by_cases h : j<n
  · simp only [pad,dif_pos h]
    exact measurable_pi_apply _
  · simp only [pad,dif_neg h]
    exact measurable_const

theorem actionM (y : (submitted ()).Raw d) (hy : (submitted ()).feasible d y) (n : Nat) :
    Measurable (y.1.action n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have m := reportM d n ih
    obtain ⟨f,g⟩ := controllers y hy n
    let a (z : Fin n → ℝ) := y.2.1 n (report d y.1 (pad z) n)
    let b (r : Bool) (z : Fin n → ℝ) := y.2.2 n (report d y.1 (pad z) n) r
    have ma : Measurable a := f.comp m
    have mb (r : Bool) : Measurable (b r) := (g r).comp m
    have eq : y.1.action n = fun z =>
        if ∀ j, 0 ≤ z j then (a z,if a z then b true z else b false z) else (false,0) := by
      funext z
      by_cases h : ∀ j, 0 ≤ z j
      · rw [if_pos h]
        have ea := implements y hy (pad z) (padOk z h) n
        rw [actPad] at ea
        change (y.1.action n z).1 = a z ∧ (y.1.action n z).2 = b (y.1.action n z).1 z at ea
        apply Prod.ext
        · exact ea.1
        · dsimp only
          rw [ea.2,ea.1]
          cases a z <;> rfl
      · rw [if_neg h]
        exact hy.2.2.1 n z h
    rw [eq]
    exact Measurable.ite (nonneg n) (ma.prod_mk
      (Measurable.ite (ma (measurableSet_singleton true)) (mb true) (mb false))) measurable_const

theorem feedback (hd : valid d) (y : (submitted ()).Raw d) (hy : (submitted ()).feasible d y) :
    (gold ()).feasible d y.1 := by
  refine ⟨actionM y hy,?_⟩
  intro n
  filter_upwards [positive hd] with w hw
  have ages : (history d y.1 w n).2 ≤ d.gapLimit := (hy.2.2.2.2.2.2 w hw n).1
  have a : (act y.1 w n).2 ≤ d.capacity - water (history d y.1 w n) (act y.1 w n) :=
    (hy.2.2.2.2.1 w hw n).2.1
  rw [same] at ages a
  refine ⟨?_,ages,(hy.2.2.2.2.1 w hw n).1,a⟩
  cases n with
  | zero => exact hd.2.2.2.2.2.2.1
  | succ n => rw [stockStep];exact le_max_right _ _

theorem transform (hd : valid d) (hx : (gold ()).feasible d x) :
    ∃ y, (submitted ()).feasible d y ∧
      (∀ᵐ w ∂d.paths, ∀ n, stock d y.1 w n = stock d x w n ∧ act y.1 w n = act x w n) ∧
      (submitted ()).value d y = (gold ()).value d x := by
  obtain ⟨good,agree,_⟩ := toOriginal hd hx
  let y := encode d (clean (normalized d x))
  have samePath : ∀ᵐ w ∂d.paths, ∀ n,
      stock d y.1 w n = stock d x w n ∧ act y.1 w n = act x w n := by
    filter_upwards [positive hd,agree] with w hw a n
    have b := cleanPath d (normalized d x) w hw n
    exact ⟨b.1.trans (a n).1,b.2.trans (a n).2⟩
  refine ⟨y,encodeFeasible good,samePath,?_⟩
  rw [value hd]
  apply lintegral_congr_ae
  filter_upwards [samePath] with w hw
  apply tsum_congr
  intro n
  unfold stage
  rw [(hw n).1,(hw n).2]
end Spring

open WholeReference MeasureTheory
open scoped ENNReal
theorem threshold31 (p : GParam) :
    (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d →
      (∀ x, (WholeReference.model p).feasible d x → ∃ y, (submitted p).feasible d y ∧
        (∀ᵐ w ∂d.paths, ∀ n,
          stock d ((submitted p).observe d y) w n = stock d ((WholeReference.model p).observe d x) w n ∧
          act ((submitted p).observe d y) w n = act ((WholeReference.model p).observe d x) w n) ∧
        (submitted p).value d y = (WholeReference.model p).value d x) ∧
      (∀ y, (submitted p).feasible d y →
        (WholeReference.model p).feasible d ((submitted p).observe d y) ∧
        (WholeReference.model p).value d ((submitted p).observe d y) = (submitted p).value d y) ∧
      ∀ b : ℝ≥0∞, (∃ x, (WholeReference.model p).feasible d x ∧ (WholeReference.model p).value d x = b) ↔
        ∃ y, (submitted p).feasible d y ∧ (submitted p).value d y = b := by
  cases p
  refine ⟨rfl,?_⟩
  intro d hd
  refine ⟨fun _ hx => Spring.transform hd hx,fun y hy => ⟨Spring.feedback hd y hy,(Spring.value hd y).symm⟩,?_⟩
  intro b
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨y,hy,_,v⟩ := Spring.transform hd hx
    exact ⟨y,hy,v.trans e⟩
  · rintro ⟨y,hy,e⟩
    exact ⟨y.1,Spring.feedback hd y hy,(Spring.value hd y).symm.trans e⟩
end

theorem graph31 : ¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := R14result
