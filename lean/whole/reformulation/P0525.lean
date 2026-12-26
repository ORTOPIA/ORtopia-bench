namespace Refuel
open WholeReference
variable {p : GParam}
def shift (d : GInput p) : GInput p :=
  {d with
    lowerPrice := fun i => d.lowerPrice (i-1)
    upperPrice := fun i => d.upperPrice (i-1)
    priceMean := fun i => d.priceMean (i-1)
    minUse := fun i => d.minUse (i-1)
    maxUse := fun i => d.maxUse (i-1)
    price := fun w i => d.price w (i-1)
    use := fun w i => d.use w (i-1)}
def decode (d : GInput p) (x : GPlan p) : GPlan p :=
  ⟨fun i => ((submitted p).observe (shift d) x).purchase (i+1)⟩
def encode (x : GPlan p) : GPlan p := ⟨fun i => x.purchase (i-1)⟩
abbrev state (d : GInput p) (i : Nat) (q v : ℝ) :=
  (d.lowerPrice i ≤ q ∧ q ≤ d.upperPrice i) ∧ 0 ≤ v ∧ v ≤ d.capacity
def fuel (d : GInput p) (x : GPlan p) (w : p.World) :=
  d.iterateFuel d.initialFuel (fun i v => (v + x.purchase i (d.price w i) v) - d.use w i)
theorem decoded (d : GInput p) (x : GPlan p) (i : Nat) (q v : ℝ)
    (hi : i+1 < p.nPort) (hv : state d i q v) :
    (decode d x).purchase i q v = x.purchase (i+1) q v := by
  exact if_pos ⟨⟨Nat.succ_pos _, hi⟩,hv⟩
theorem inverse (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) :
    decode d (encode x) = x := by
  have hz := hx.2.1
  cases x with
  | mk f =>
    unfold decode
    apply congrArg Plan.mk
    funext i q v
    simp only [submitted,shift,encode,Nat.add_sub_cancel]
    split
    · rfl
    · rename_i h
      symm
      apply hz
      by_contra hc
      apply h
      refine ⟨⟨Nat.succ_pos _,lt_of_not_ge (fun k => hc (.inl k))⟩,
        Classical.byContradiction (fun k => hc (.inr (.inl k))),?_,?_⟩
      · exact le_of_not_gt (fun k => hc (.inr (.inr (.inl k))))
      · exact le_of_not_gt (fun k => hc (.inr (.inr (.inr k))))
theorem toSubmitted (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) :
    (submitted p).feasible (shift d) (encode x) := by
  have pair : ∀ i, 1 ≤ i ∧ i < p.nPort →
      d.measurablePurchase ((decode d (encode x)).purchase (i-1)) ∧
      ∀ q v, state d (i-1) q v → max 0 (d.maxUse (i-1)-v) ≤ x.purchase (i-1) q v ∧
                                   x.purchase (i-1) q v ≤ d.capacity-v := by
    rw [inverse d x hx]
    intro i hi
    exact hx.1 ⟨i-1,by omega⟩ (by dsimp; omega)
  constructor
  · intro i hi
    have h := (pair i hi).1
    change d.measurablePurchase (((submitted p).observe (shift d) (encode x)).purchase ((i-1)+1)) at h
    rw [Nat.sub_add_cancel hi.1] at h
    exact h
  · exact fun i hi => (pair i hi).2
def support (d : GInput p) (w : p.World) :=
    d.price w 0 = d.firstPrice ∧ ∀ i : Fin p.nPort,
    (d.lowerPrice i.val ≤ d.price w i.val ∧ d.price w i.val ≤ d.upperPrice i.val) ∧
    (i.val+1 < p.nPort → d.minUse i.val ≤ d.use w i.val ∧ d.use w i.val ≤ d.maxUse i.val)
def stable (d : GInput p) :=
    ∀ F : p.World → Prop, (∀ w, support d w → F w) →
      d.almostSureAt d.firstPrice d.initialFuel F
theorem inBounds (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
    (hx : (submitted p).feasible (shift d) x)
    (w : p.World) (hw : support d w) (i : Nat) (hi : i < p.nPort) :
    state d i (d.price w i) (fuel d (decode d x) w i) := by
  induction i with
  | zero =>
    unfold fuel
    rw [(hd.2.2.1 _).1]
    exact ⟨(hw.2 ⟨0,hi⟩).1,hd.1.2.2.1,hd.1.2.2.2.1⟩
  | succ i ih =>
    let t := fuel d (decode d x) w i
    have hi' : i < p.nPort := Nat.lt_of_succ_lt hi
    have hv : state d i (d.price w i) t := ih hi'
    refine ⟨(hw.2 ⟨i+1,hi⟩).1,?_⟩
    have hb : max 0 (d.maxUse i-t) ≤ x.purchase (i+1) (d.price w i) t ∧ x.purchase (i+1) (d.price w i) t ≤ d.capacity-t :=
      hx.2 (i+1) ⟨Nat.succ_pos _,hi⟩ _ _ hv
    have hu : d.minUse i ≤ d.use w i ∧ d.use w i ≤ d.maxUse i := (hw.2 ⟨i,hi'⟩).2 hi
    have low : 0 ≤ d.minUse i := (hd.2.2.2.1 ⟨i,hi'⟩ hi).1
    have hl := (le_max_right _ _).trans hb.1
    unfold fuel
    rw [(hd.2.2.1 _).2 i]
    change 0 ≤ t + (decode d x).purchase i (d.price w i) t - d.use w i ∧
      t + (decode d x).purchase i (d.price w i) t - d.use w i ≤ d.capacity
    rw [decoded d x _ _ _ hi hv]
    change 0 ≤ t + x.purchase (i+1) (d.price w i) t - d.use w i ∧
      t + x.purchase (i+1) (d.price w i) t - d.use w i ≤ d.capacity
    constructor <;> linarith [hb.2,hu.1,hu.2]
theorem toGold (d : GInput p) (hd : (gold p).accepts d) (ha : stable d)
    (x : GPlan p) (hx : (submitted p).feasible (shift d) x) :
    (gold p).feasible d (decode d x) := by
  refine ⟨?_,?_,ha _ ?_⟩
  · intro i hi
    refine ⟨hx.1 (i.val+1) ⟨Nat.succ_pos _,hi⟩, ?_⟩
    intro q v hv
    rw [decoded d x _ _ _ hi hv]
    exact hx.2 (i.val+1) ⟨Nat.succ_pos _,hi⟩ _ _ hv
  · intro i q v h
    simp only [decode,submitted,shift,Nat.add_sub_cancel]
    split
    · rename_i ok
      obtain ⟨⟨_,stop⟩,good,lo,up⟩ := ok
      rcases h with a|a|a|a
      · exact (not_le_of_gt stop a).elim
      · exact (a good).elim
      · exact (not_lt_of_ge lo a).elim
      · exact (not_lt_of_ge up a).elim
    · rfl
  · intro w hw i
    exact (inBounds d hd x hx w hw i.val i.isLt).2
def mean (d : GInput p) (f : p.World → ℝ) := d.expectAt d.firstPrice d.initialFuel f
def transition (d : GInput p) (i : Nat) (v u : ℝ) (F : ℝ → ℝ → ℝ) (z : p.World) :=
  F (d.price z (i+1)) (v+u-d.use z i)
/-- Primitive laws of the finite-scenario expectation and the conditional
    distribution of the next price and consumption given observed price and fuel.
    No objective identity, optimality or equality of values is assumed. -/
structure Laws (d : GInput p) : Prop where
  ae : stable d
  congr : ∀ f g, (∀ w, support d w → f w = g w) → mean d f = mean d g
  const : ∀ a, mean d (fun _ => a) = a
  add : ∀ f g, mean d (fun w => f w + g w) = mean d f + mean d g
  tower : ∀ (a : GPlan p) (i : Nat), i+1 < p.nPort →
    (∀ w, support d w → state d i (d.price w i) (fuel d a w i)) →
    ∀ F : ℝ → ℝ → ℝ,
    mean d (fun w => d.expectAt (d.price w i) (fuel d a w i)
      (transition d i (fuel d a w i) (a.purchase i (d.price w i) (fuel d a w i)) F)) =
    mean d (fun w => F (d.price w (i+1)) (fuel d a w (i+1)))
def bell (d : GInput p) (x : GPlan p) : Nat → ℝ → ℝ → ℝ :=
  Nat.rec (motive:= fun _ => ℝ → ℝ → ℝ) (fun _ _ => 0) (fun k f =>
    let i := p.nPort - 1 - k
    fun q v =>
      let u := x.purchase i q v
      q*u + (shift d).expectAt q v (fun z =>
        if state (shift d) (i+1) ((shift d).price z (i+1)) (v+u-(shift d).use z i) then
          f ((shift d).price z (i+1)) (v+u-(shift d).use z i) else 0))
def rem (d : GInput p) (x : GPlan p) (i : Nat) :=
  mean d (fun w => bell d x (p.nPort - 1 - i) (d.price w i) (fuel d (decode d x) w i))
def paid (d : GInput p) (x : GPlan p) (i : Nat) (w : p.World) :=
  if i+1 < p.nPort then d.price w i *
    (decode d x).purchase i (d.price w i) (fuel d (decode d x) w i) else 0
theorem same (d : GInput p) (x : GPlan p) :
  (submitted p).value (shift d) x = bell d x (p.nPort-1) d.firstPrice d.initialFuel := by rfl
theorem stepCost (d : GInput p) (hd : (gold p).accepts d) (law : Laws d)
    (x : GPlan p) (hx : (submitted p).feasible (shift d) x) (i : Nat) :
    mean d (paid d x i) = rem d x i - rem d x (i+1) := by
  by_cases hi : i+1 < p.nPort
  · let a := decode d x
    let k := p.nPort-1-(i+1)
    let F : ℝ → ℝ → ℝ := fun q v => if state d (i+1) q v then bell d x k q v else 0
    have iv : ∀ w, support d w → state d i (d.price w i) (fuel d a w i) :=
      fun w hw => inBounds d hd x hx w hw i (by omega)
    have tower := law.tower a i hi iv F
    have step : rem d x i = mean d (paid d x i) + rem d x (i+1) := by
      calc
        rem d x i = mean d (fun w => paid d x i w +
            d.expectAt (d.price w i) (fuel d a w i)
              (transition d i (fuel d a w i) (a.purchase i (d.price w i) (fuel d a w i)) F)) := by
          apply law.congr
          intro w hw
          dsimp only [paid,a,transition,F,k]
          rw [if_pos hi,decoded d x i _ _ hi (iv w hw)]
          rw [show p.nPort-1-i = k+1 by dsimp only [k]; omega]
          rw [show ∀ (q v : ℝ), bell d x (k+1) q v =
             (let j := p.nPort-1-k
              let u := x.purchase j q v
              q*u + (shift d).expectAt q v (fun z =>
                if state (shift d) (j+1) ((shift d).price z (j+1)) (v+u-(shift d).use z j) then
                  bell d x k ((shift d).price z (j+1)) (v+u-(shift d).use z j) else 0))
            by intros; rfl]
          rw [show p.nPort - 1 - k = i+1 by dsimp only [k]; omega]
          rfl
        _ = _ := by
          rw [law.add,tower]
          apply congrArg (fun r => mean d (paid d x i) + r)
          apply law.congr
          intro w hw
          exact if_pos (inBounds d hd x hx w hw (i+1) hi)
    rw [step,add_sub_cancel_right]
  · have one : p.nPort-1-i = 0 := by omega
    have two : p.nPort-1-(i+1) = 0 := by omega
    have no : paid d x i = fun _ => 0 := funext (fun w => if_neg hi)
    simp only [rem,one,two,no]
    change mean d (fun _ => 0) = mean d (fun _ => 0) - mean d (fun _ => 0)
    rw [law.const,sub_self]
theorem objective (d : GInput p) (hd : (gold p).accepts d) (law : Laws d)
    (x : GPlan p) (hx : (submitted p).feasible (shift d) x) :
    (gold p).value d (decode d x) = (submitted p).value (shift d) x := by
  have sums : ∀ n, mean d (fun w => ∑ i ∈ Finset.range n, paid d x i w) =
      rem d x 0 - rem d x n := by
    intro n
    induction n with
    | zero => simp only [Finset.range_zero,Finset.sum_empty,sub_self]; exact law.const 0
    | succ n h =>
      simp only [Finset.sum_range_succ]
      rw [law.add,h,stepCost d hd law x hx n]
      ring
  have cost : (gold p).value d (decode d x) =
      mean d (fun w => ∑ i ∈ Finset.range p.nPort, paid d x i w) := by
    apply congrArg (mean d)
    funext w
    exact Fin.sum_univ_eq_sum_range (fun i => paid d x i w) p.nPort
  have last : rem d x p.nPort = 0 := by
    unfold rem
    rw [show p.nPort-1-p.nPort = 0 by omega]
    exact law.const _
  rw [cost,sums,last,sub_zero, same,← law.const (bell d x (p.nPort-1) d.firstPrice d.initialFuel)]
  apply law.congr
  intro w hw
  dsimp only [fuel]
  rw [(hd.2.2.1 _).1, hw.1,Nat.sub_zero]
/-- Every admissible single-scenario instance with point evaluation
    expectation and ordinary probability-one events has these laws. -/
theorem deterministic (d : GInput p) (hd : (gold p).accepts d) (w : p.World)
    (point : ∀ (q v : ℝ) f, d.expectAt q v f = f w)
    (sure : ∀ F, d.almostSureAt d.firstPrice d.initialFuel F ↔ F w) : Laws d := by
  have supportW : support d w := (sure _).mp hd.2.2.2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun F h => (sure F).mpr (h w supportW)
  · intro f g h
    simp only [mean,point]; exact h w supportW
  · intro a
    exact point _ _ _
  · intro f g
    simp only [mean,point]
  · intro a i _ _ F
    simp only [mean,point,transition,fuel]
    rw [(hd.2.2.1 _).2 i]
theorem business (p : GParam) : (gold p).sense = (submitted p).sense ∧
    ∀ (d : GInput p), (gold p).accepts d → Laws d → ∀ (a : GPlan p) (v : GValue p),
      PlanGraph.Reachable (gold p) d a v ↔
      ∃ x : GPlan p, (submitted p).feasible (shift d) x ∧ decode d x = a ∧
        (submitted p).value (shift d) x = v := by
  refine ⟨rfl,?_⟩
  intro d hd law a v
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    have hf := toSubmitted d x hx
    have he := inverse d x hx
    refine ⟨encode x, hf, he.trans hp,?_⟩
    rw [← objective d hd law _ hf, he]
    exact hv
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨decode d x,toGold d hd law.ae x hx,hp,(objective d hd law x hx).trans hv⟩
end Refuel
end
#print axioms Refuel.business
#print axioms Refuel.deterministic
