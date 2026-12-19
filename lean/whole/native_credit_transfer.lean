import WholeReference
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set
open TradeCreditEconomicResponse
open private TradeCreditEconomicResponse.survival TradeCreditEconomicResponse.integrated TradeCreditEconomicResponse.finance TradeCreditEconomicResponse.retailer TradeCreditEconomicResponse.bank TradeCreditEconomicResponse.supplier TradeCreditEconomicResponse.regular TradeCreditEconomicResponse.uniform from SelectedModel
open scoped Interval BigOperators
namespace NativeCredit
local notation "regular" => TradeCreditEconomicResponse.regular
local notation "survival" => TradeCreditEconomicResponse.survival
local notation "integrated" => TradeCreditEconomicResponse.integrated
noncomputable section
def uniformAt (d : Input) (U : ℝ) := 0<U ∧ ∀ x:ℝ,(d.demand (Iic x)).toReal=max 0 (min 1 (x/U))
theorem survivalEq (d : Input) (reg : regular d) {U} (hu : uniformAt d U) (x : ℝ) :
   survival d x=1-max 0 (min 1 (x/U)) := by
  letI : IsProbabilityMeasure d.demand:=reg.2.2.2.1
  have mass : d.demand (Iic x)≤1 := by simpa using (measure_mono (μ:=d.demand) (Set.subset_univ (Iic x)))
  unfold TradeCreditEconomicResponse.survival
  rw [←Set.compl_Iic,prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le mass (by norm_num),hu.2]
  norm_num
def A (U q : ℝ) := q-q^2/(2*U)
theorem within {d : Input} (reg : regular d) {U} (h : uniformAt d U) {x : ℝ} (x0 : 0≤x) (x1 : x≤U) :
    survival d x=1-x/U := by
  rw [survivalEq d reg h,min_eq_right ((div_le_one h.1).mpr x1),max_eq_right (div_nonneg x0 h.1.le)]
theorem intAsInterval (d : Input) (a b : ℝ) : integrated d a b=∫ x in a..b,survival d x := by
  unfold TradeCreditEconomicResponse.integrated
  rw [←Real.volume_eq_stieltjes_id];rfl
theorem primitive {d : Input} (reg : regular d) {U} (h : uniformAt d U) {a b : ℝ}
    (a0 : 0≤a) (au : a≤U) (b0 : 0≤b) (bu : b≤U) :
    integrated d a b=A U b-A U a := by
  rw [intAsInterval]
  have eqn : (∫ x in a..b,survival d x)=∫ x in a..b,(1-(1/U)*x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have l:=hx.1;have u:=hx.2
    have min0 : 0≤min a b:=le_min a0 b0
    have maxU : max a b≤U:=max_le au bu
    change survival d x=1-1/U*x
    rw [within reg h (min0.trans l) (u.trans maxU)]
    ring
  have lin : IntervalIntegrable (fun x : ℝ=>1/U*x) volume a b := (continuous_const.mul continuous_id).intervalIntegrable ..
  have one : IntervalIntegrable (fun _ : ℝ=>(1:ℝ)) volume a b := continuous_const.intervalIntegrable ..
  rw [eqn,intervalIntegral.integral_sub one lin,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  unfold A
  simp only [smul_eq_mul,mul_one]
  ring
theorem continuousSurvival (d : Input) (reg : regular d) {U} (hu : uniformAt d U) : Continuous (survival d) := by
  have eqn : survival d=fun x=>1-max 0 (min 1 (x/U)) := funext (survivalEq d reg hu)
  rw [eqn];exact continuous_const.sub (continuous_const.max (continuous_const.min (continuous_id.div_const _)))
theorem flatTail (d : Input) (reg : regular d) {U} (hu : uniformAt d U) {a b : ℝ} (lo : U≤a) (hi : U≤b) :
    integrated d a b=0 := by
  rw [intAsInterval]
  calc _ = ∫ _ in a..b,(0:ℝ) := by
             apply intervalIntegral.integral_congr;intro x hx
             change survival d x=0
             rw [survivalEq d reg hu,min_eq_left ((one_le_div hu.1).mpr ((le_min lo hi).trans hx.1))]
             norm_num
       _ = _ := by simp
def capped (U x : ℝ) := A U (min x U)
theorem allPrimitive (d : Input) (reg : regular d) {U} (hu : uniformAt d U) {x : ℝ} (hx : 0≤x) :
    integrated d 0 x=capped U x := by
  by_cases le:x≤U
  · rw [primitive reg hu le_rfl hu.1.le hx le]
    simp [capped,A,min_eq_left le]
  · have ux : U≤x:=le_of_not_ge le
    have add:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
                ((continuousSurvival d reg hu).intervalIntegrable (0:ℝ) U)
                ((continuousSurvival d reg hu).intervalIntegrable U x)
    simp only [←intAsInterval] at add
    rw [←add,flatTail d reg hu le_rfl ux,add_zero,primitive reg hu le_rfl hu.1.le hu.1.le le_rfl]
    simp [capped,A,min_eq_right ux]
theorem span (d : Input) (reg : regular d) {U} (hu : uniformAt d U) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    integrated d a b = capped U b-capped U a := by
  have h:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((continuousSurvival d reg hu).intervalIntegrable (0:ℝ) a) ((continuousSurvival d reg hu).intervalIntegrable a b)
  simp only [←intAsInterval] at h
  rw [allPrimitive d reg hu ha,allPrimitive d reg hu hb] at h;linarith
theorem capBounds {U x : ℝ} (u : 0<U) (x0 : 0≤x) : 0≤capped U x ∧ capped U x≤U/2 := by
  let t:=min x U
  have t0 : 0≤t:=le_min x0 u.le
  have top : t≤U:=min_le_right _ _
  change 0≤t-t^2/(2*U) ∧ t-t^2/(2*U)≤U/2
  constructor
  · rw [sub_nonneg,div_le_iff (by linarith : 0<2*U)]
    nlinarith only [mul_nonneg t0 (sub_nonneg.mpr top),mul_nonneg t0 u.le]
  · rw [sub_le_iff_le_add,←sub_le_iff_le_add',le_div_iff (by linarith : 0<2*U)]
    nlinarith only [sq_nonneg (U-t)]
def law (U : ℝ) : Measure ℝ := ENNReal.ofReal (1/U) • volume.restrict (Ioc (0:ℝ) U)
theorem lawEq (d : Input) (reg : regular d) {U} (hu : uniformAt d U) : d.demand=law U := by
  letI : IsProbabilityMeasure d.demand:=reg.2.2.2.1
  apply Measure.ext_of_Iic
  intro x
  have inter : Iic x ∩ Ioc (0:ℝ) U=Ioc 0 (min x U) := by ext t;simp [le_min_iff,and_assoc,and_comm,and_left_comm]
  rw [law,Measure.smul_apply,Measure.restrict_apply measurableSet_Iic,inter,Real.volume_Ioc,sub_zero]
  change d.demand (Iic x)=ENNReal.ofReal (1/U)*ENNReal.ofReal (min x U)
  rw [←ENNReal.ofReal_mul (by exact div_nonneg zero_le_one hu.1.le : 0≤1/U),←ENNReal.ofReal_toReal (measure_ne_top d.demand (Iic x)),hu.2]
  by_cases h0:x≤0
  · rw [min_eq_left (h0.trans hu.1.le),min_eq_right ((div_le_one hu.1).mpr (h0.trans hu.1.le)),
        max_eq_left (div_nonpos_of_nonpos_of_nonneg h0 hu.1.le)]
    simp only [ENNReal.ofReal_zero]
    symm;exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hu.1.le) h0)
  · have x0:0≤x:=le_of_not_ge h0
    by_cases hx:x≤U
    · rw [min_eq_left hx,min_eq_right ((div_le_one hu.1).mpr hx),max_eq_right (div_nonneg x0 hu.1.le)]
      congr 1;ring
    · have ux:=le_of_not_ge hx
      rw [min_eq_right ux,min_eq_left ((one_le_div hu.1).mpr ux)]
      simp [hu.1.ne']
theorem layer {d : Input} (reg : regular d) {U} (hu : uniformAt d U) {a b : ℝ} (a0 : 0≤a) (ab : a≤b) (bu : b≤U) :
    (∫ x in Ioc a b,(x-a) ∂d.demand)=(b-a)^2/(2*U) := by
  have inter : Ioc a b∩Ioc (0:ℝ) U=Ioc a b := inter_eq_left.mpr (fun _ h=>⟨a0.trans_lt h.1,h.2.trans bu⟩)
  rw [lawEq d reg hu,law]
  change (∫ x,(x-a) ∂(ENNReal.ofReal (1/U) • volume.restrict (Ioc (0:ℝ) U)).restrict (Ioc a b))=_
  rw [Measure.restrict_smul,integral_smul_measure,Measure.restrict_restrict measurableSet_Ioc,inter,
      ENNReal.toReal_ofReal (by exact div_nonneg zero_le_one hu.1.le : 0≤1/U)]
  rw [←intervalIntegral.integral_of_le ab]
  have iid : IntervalIntegrable (fun x : ℝ=>x) volume a b := continuous_id.intervalIntegrable ..
  have ia : IntervalIntegrable (fun _ : ℝ=>a) volume a b := continuous_const.intervalIntegrable ..
  rw [intervalIntegral.integral_sub iid ia,integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring
def recovery (U α b : ℝ) := b-(1+α)*b^2/(2*U)
def slope (U α b : ℝ) := 1-(1+α)*b/U
theorem bankPoly (d : Input) (reg : regular d) {U} (hu : uniformAt d U) {z : ℝ} (z0 : 0≤z) (uz : z≤U) :
    TradeCreditEconomicResponse.bank d z=recovery U d.bankLoss z := by
  unfold TradeCreditEconomicResponse.bank recovery
  have e:=layer reg hu (a:=0) (b:=z) le_rfl z0 uz
  simp only [sub_zero] at e
  rw [e,within reg hu z0 uz];ring
theorem supplierPoly (d : Input) (reg : regular d) {U} (hu : uniformAt d U) (w : Prices) (y : Response)
    (b0 : 0≤y.bankThreshold) (bt : y.bankThreshold≤y.totalThreshold) (top : y.totalThreshold≤U) :
    TradeCreditEconomicResponse.supplier d w y=
      w.cash*y.cashQuantity-d.cost*y.quantity+
      ((1-d.creditLoss)*(y.totalThreshold-y.bankThreshold)^2/(2*U)+
       (y.totalThreshold-y.bankThreshold)*(1-y.totalThreshold/U)) := by
  unfold TradeCreditEconomicResponse.supplier
  rw [layer reg hu b0 bt top,within reg hu (b0.trans bt) top];ring
theorem cashPeak {U w : ℝ} (hu : 0<U) (hw : 0<w) (q : ℝ) :
    let peak:=U*(1-w)
    capped U q-w*q≤capped U peak-w*peak ∧
    (capped U q-w*q=capped U peak-w*peak ↔ q=peak) := by
  dsimp
  have pU : U*(1-w)≤U := by nlinarith [mul_nonneg hu.le hw.le]
  by_cases top:q≤U
  · simp only [capped,min_eq_left top,min_eq_left pU]
    have iden : (A U (U*(1-w))-w*(U*(1-w)))-(A U q-w*q)=(q-U*(1-w))^2/(2*U) := by
      unfold A;field_simp;ring
    have den : 0<2*U := by linarith
    constructor
    · linarith [div_nonneg (sq_nonneg (q-U*(1-w))) den.le]
    · constructor
      · intro eqn
        have z : (q-U*(1-w))^2/(2*U)=0 := by linarith
        have sq : (q-U*(1-w))^2=0 := (div_eq_zero_iff.mp z).resolve_right den.ne'
        nlinarith [sq]
      · rintro rfl;rfl
  · have lt:U<q:=lt_of_not_ge top
    have atU : capped U U-w*U≤capped U (U*(1-w))-w*(U*(1-w)) := by
      simp only [capped,min_self,min_eq_left pU,A]
      have iden : (U*(1-w)-(U*(1-w))^2/(2*U)-w*(U*(1-w)))-(U-U^2/(2*U)-w*U)=(U*w)^2/(2*U) := by field_simp;ring
      linarith [div_nonneg (sq_nonneg (U*w)) (show 0≤2*U by linarith)]
    have strict : capped U q-w*q<capped U U-w*U := by
      simp only [capped,min_eq_right lt.le,min_self]
      linarith [mul_lt_mul_of_pos_left lt hw]
    exact ⟨strict.le.trans atU,⟨fun eqn=>False.elim (not_lt_of_ge (eqn ▸ atU) strict),fun eqn=>False.elim (not_lt_of_ge (eqn ▸ pU) lt)⟩⟩
def pivot (U α w t : ℝ) := U*(1-w/t)/(1+α)
def shift (U α w t K : ℝ) := (K+recovery U α (pivot U α w t))/w
def cutoff (U α w t : ℝ) := w*(U*(1-t)+t*pivot U α w t)-recovery U α (pivot U α w t)
def total (U α w t K b q : ℝ) := b+t*(q-(K+recovery U α b)/w)
theorem pivotSlope {U w t α : ℝ} (hu : 0<U) (tw : 0<t) (α0 : 0≤α) :
    slope U α (pivot U α w t)=w/t := by
  unfold slope pivot;field_simp;ring
theorem leastThreshold {U α w t K b q : ℝ} (hu : 0<U) (hw : 0<w) (ht : 0<t) (ha : 0≤α) :
    total U α w t K b q-total U α w t K (pivot U α w t) q=
        t*(1+α)/(2*U*w)*(b-pivot U α w t)^2 := by
  unfold total pivot recovery;field_simp;ring
theorem bankSecant {U α : ℝ} (hu : 0<U) (a b : ℝ) :
    recovery U α b-recovery U α a=(b-a)*(slope U α a+slope U α b)/2 := by
  unfold recovery slope;field_simp;ring
theorem repaymentRatio {U α a b : ℝ} (hu : 0<U) (ha : 0≤α) (ab : a≤b)
    (pa : 0<slope U α a) (pb : 0<slope U α b) :
    (1-a/U)/slope U α a≤(1-b/U)/slope U α b := by
  apply (div_le_div_iff pa pb).mpr
  have e : (1-b/U)*slope U α a-(1-a/U)*slope U α b=α*(b-a)/U := by
    unfold slope;field_simp;ring
  linarith [div_nonneg (mul_nonneg ha (sub_nonneg.mpr ab)) hu.le]
theorem bankMarginal {U α a b w q1 q2 : ℝ} (hu : 0<U) (ha : 0≤α) (ab : a≤b)
    (pa : 0<slope U α a) (pb : 0<slope U α b) (hw : 0<w) (lt : q1<q2) :
    (1-q2/U)-w*((1-b/U)/slope U α b)<(1-q1/U)-w*((1-a/U)/slope U α a) := by
  linarith only [div_lt_div_of_pos_right lt hu,
    mul_le_mul_of_nonneg_left (repaymentRatio hu ha ab pa pb) hw.le]
def tradeMarginal (U t z c q : ℝ) := (1-q/U)-t*(1-(z+t*(q-c))/U)
theorem tradeDrop {U t : ℝ} (hu : 0<U) (a b z c : ℝ) :
    tradeMarginal U t z c b-tradeMarginal U t z c a=(t^2-1)*(b-a)/U := by
  unfold tradeMarginal;field_simp;ring
theorem thresholdSwitch {U w t α K : ℝ} (hu : 0<U) (hw : 0<w) :
    tradeMarginal U t (pivot U α w t) (shift U α w t K) (shift U α w t K)=
      (cutoff U α w t-K)/(w*U) := by
  unfold tradeMarginal shift cutoff;field_simp;ring
theorem equalitiesInCredit {U α w t K q z : ℝ} (hu : 0<U) (hw : 0<w) (ht : 0<t) (ha : 0≤α)
    (hz : z=pivot U α w t) :
    total U α w t K z q + ((K+recovery U α z)/slope U α z-z)=t*q := by
  rw [hz,pivotSlope hu ht ha];unfold total;field_simp;ring
theorem positiveSwitchPrincipalGap {U α w t K : ℝ} (hu : 0<U) (hw : 0<w) (wt : w≤t)
    (t1 : t≤1) (ha : 0≤α) (cash : 0<K) : pivot U α w t<shift U α w t K := by
  have ht:=hw.trans_le wt
  let z:=pivot U α w t
  have nz : 0≤z := div_nonneg (mul_nonneg hu.le (sub_nonneg.mpr ((div_le_one ht).mpr wt))) (by linarith)
  have sl:=pivotSlope (w:=w) hu ht ha
  have ratio : w≤w/t := (le_div_iff ht).mpr (by nlinarith [mul_nonneg hw.le (sub_nonneg.mpr t1)])
  have identity : recovery U α z = z*((1+w/t)/2) := by
    change slope U α z=w/t at sl;unfold slope at sl
    unfold recovery
    nlinarith only [congrArg (fun y : ℝ=>z*y) sl,show (1+α)*z^2/(2*U)=z*((1+α)*z/U)/2 by ring]
  change z<(K+recovery U α z)/w
  rw [lt_div_iff hw,identity]
  nlinarith only [cash,mul_nonneg nz (show 0≤(1+w/t)/2-w by linarith)]
theorem highCashCharacterization {d : Input} (reg : regular d) {U} (hu : uniformAt d U)
    (w : Prices) (wc : 0<w.cash) (wt : w.cash≤w.credit) (t1 : w.credit≤1) (cash : U≤d.cash) :
    let peak:=U*(1-w.cash)
    let chosen:Response:=⟨peak,peak,0,0⟩
    (TradeCreditEconomicResponse.finance d w chosen ∧
      ∀ y,TradeCreditEconomicResponse.finance d w y →
         TradeCreditEconomicResponse.retailer d w y≤TradeCreditEconomicResponse.retailer d w chosen) ∧
    ∀ y,TradeCreditEconomicResponse.finance d w y →
        (TradeCreditEconomicResponse.retailer d w y=TradeCreditEconomicResponse.retailer d w chosen ↔ y=chosen) := by
  dsimp only
  let q:=U*(1-w.cash)
  let ans : Response:=⟨q,q,0,0⟩
  have w1:=wt.trans t1
  have q0 : 0≤q:=mul_nonneg hu.1.le (sub_nonneg.mpr w1)
  have qlt : q<U := by dsimp [q];nlinarith only [mul_pos hu.1 wc]
  have funds : w.cash*q<d.cash := by nlinarith only [cash,qlt,mul_nonneg q0 (sub_nonneg.mpr w1)]
  have fa : TradeCreditEconomicResponse.finance d w ans := by
    simp [TradeCreditEconomicResponse.finance,ans,q0,funds]
  have pay : TradeCreditEconomicResponse.retailer d w ans=capped U q-w.cash*q := by
    simp only [TradeCreditEconomicResponse.retailer,ans,if_pos funds,allPrimitive d reg hu q0]
  have gain : 0≤TradeCreditEconomicResponse.retailer d w ans := by
    rw [pay]
    have e:=(cashPeak hu.1 wc 0).1
    simpa [capped,A,min_eq_left hu.1.le,q] using e
  have best (y : Response) (fy : TradeCreditEconomicResponse.finance d w y) :
      TradeCreditEconomicResponse.retailer d w y≤TradeCreditEconomicResponse.retailer d w ans ∧
      (TradeCreditEconomicResponse.retailer d w y=TradeCreditEconomicResponse.retailer d w ans → y=ans) := by
    obtain ⟨yc,yq,bb,th,fn⟩:=fy
    by_cases e:w.cash*y.cashQuantity<d.cash
    · rw [if_pos e] at fn
      obtain ⟨qr,bz⟩:=fn
      have tz : y.totalThreshold=0 := by rw [th,qr,bz];ring
      have yp : TradeCreditEconomicResponse.retailer d w y=capped U y.quantity-w.cash*y.quantity := by
        simp only [TradeCreditEconomicResponse.retailer,if_pos e,allPrimitive d reg hu (yc.trans yq)]
      rw [yp,pay]
      refine ⟨(cashPeak hu.1 wc _).1,fun h=>?_⟩
      have eqn:=(cashPeak hu.1 wc _).2.mp h
      cases y;congr; simp_all [ans,q]
    · have z0:0≤y.totalThreshold := by rw [th];exact add_nonneg bb (mul_nonneg (wc.le.trans wt) (sub_nonneg.mpr yq))
      have lowr:= (capBounds hu.1 z0).1
      have highr:=(capBounds hu.1 (yc.trans yq)).2
      have yp : TradeCreditEconomicResponse.retailer d w y=capped U y.quantity-capped U y.totalThreshold-d.cash := by
        simp only [TradeCreditEconomicResponse.retailer,if_neg e,span d reg hu z0 (yc.trans yq)]
      have lt : TradeCreditEconomicResponse.retailer d w y<0 := by rw [yp];linarith [hu.1]
      exact ⟨lt.le.trans gain,fun eqn=>False.elim ((not_lt_of_ge gain) (eqn ▸ lt))⟩
  exact ⟨⟨fa,fun y fy=>(best y fy).1⟩,fun y fy=>⟨(best y fy).2,fun eqn=>eqn ▸ rfl⟩⟩
/- A stationarity certificate bounds every competing funded order, including those
whose own financing choice is not the best at their order quantity. -/
theorem supportingGain {U q b g q' b' : ℝ} (hu : 0<U) (g0 : 0≤g) (g1 : g≤1)
    (bU : b'≤U) (support : b+g*(q'-q)≤b')
    (stationary : 1-q/U=g*(1-b/U)) :
    A U q'-A U b'≤A U q-A U b := by
  let a:=b+g*(q'-q)
  have le : a≤b' := support
  have area : A U a≤A U b' := by
    have ident : A U b'-A U a=(b'-a)*(2*U-b'-a)/(2*U) := by unfold A;field_simp;ring
    linarith only [ident,div_nonneg (mul_nonneg (sub_nonneg.mpr le) (show 0≤2*U-b'-a by linarith)) (show 0≤2*U by linarith)]
  have iden : A U q'-A U a-(A U q-A U b)=
      (1-q/U-g*(1-b/U))*(q'-q)-(1-g^2)*(q'-q)^2/(2*U) := by
    unfold A;dsimp [a];field_simp;ring
  have nn : 0≤1-g^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr g1) (show 0≤1+g by linarith)]
  rw [stationary,sub_self,zero_mul,zero_sub] at iden
  linarith only [area,iden,div_nonneg (mul_nonneg nn (sq_nonneg (q'-q))) (show 0≤2*U by linarith)]
theorem fundedCompetitor {U α w t K q b q' b' : ℝ} (hu : 0<U) (ha : 0≤α)
    (hw : 0<w) (t1 : t≤1) (m : 0<slope U α b)
    (marginal : w≤t*slope U α b)
    (comp : 0≤q'-(K+recovery U α b')/w)
    (active : (t*slope U α b-w)*(q-(K+recovery U α b)/w)=0)
    (tailBound : total U α w t K b' q'≤U)
    (stationary : 1-q/U=(w/slope U α b)*(1-total U α w t K b q/U)) :
    A U q'-A U (total U α w t K b' q')≤A U q-A U (total U α w t K b q) := by
  let m0:=slope U α b
  have ident : m0*(total U α w t K b' q'-total U α w t K b q)-w*(q'-q)=
      (1+α)*(b'-b)^2/(2*U)+(t*m0-w)*(q'-(K+recovery U α b')/w)-
      (t*m0-w)*(q-(K+recovery U α b)/w) := by
    dsimp [m0,total,slope,recovery];field_simp;ring
  change (t*m0-w)*(q-(K+recovery U α b)/w)=0 at active
  rw [active,sub_zero] at ident
  have lhs : 0≤m0*(total U α w t K b' q'-total U α w t K b q)-w*(q'-q) := by
    rw [ident];exact add_nonneg
      (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith))
      (mul_nonneg (sub_nonneg.mpr marginal) comp)
  apply supportingGain hu (div_nonneg hw.le m.le) ((div_le_iff m).mpr (marginal.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr t1) m.le]))) tailBound _ stationary
  rw [←le_sub_iff_add_le',div_mul_eq_mul_div,(div_le_iff m)];dsimp [m0] at lhs;linarith only [lhs]
def bankResidual (U α w K b : ℝ) :=
    (1-((K+recovery U α b)/w)/U)*slope U α b-w*(1-b/U)
theorem bankResponseExists {U α w t K : ℝ} (hu : 0<U) (hw : 0<w) (wt : w≤t) (ha : 0≤α)
    (low : cutoff U α w t≤K) (high : K≤w*(U*(1-w))) :
    ∃ b∈Icc 0 (pivot U α w t),bankResidual U α w K b=0 ∧ w/t≤slope U α b := by
  have ht:=hw.trans_le wt
  let z:=pivot U α w t
  have z0 : 0≤z := div_nonneg (mul_nonneg hu.le (sub_nonneg.mpr ((div_le_one ht).mpr wt))) (by linarith)
  have zero : bankResidual U α w K 0=(w*(U*(1-w))-K)/(w*U) := by
    unfold bankResidual recovery slope;field_simp;ring
  have zp : bankResidual U α w K z=(w/t)*((cutoff U α w t-K)/(w*U)) := by
    have step:=thresholdSwitch (α:=α) (t:=t) (K:=K) hu hw
    rw [←step];unfold bankResidual;rw [show slope U α z=w/t from pivotSlope hu ht ha]
    dsimp only [tradeMarginal,shift,z];field_simp;ring
  have cc : Continuous (bankResidual U α w K) := by unfold bankResidual recovery slope;simp only [div_eq_mul_inv];fun_prop
  have pos : 0<w*U := mul_pos hw hu
  have l : bankResidual U α w K z≤0 := by rw [zp];exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hw.le ht.le) (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr low) pos.le)
  have h : 0≤bankResidual U α w K 0 := by rw [zero];exact div_nonneg (sub_nonneg.mpr high) pos.le
  obtain ⟨b,hb,root⟩:=intermediate_value_Icc' z0 cc.continuousOn (show (0:ℝ)∈Icc _ _ from ⟨l,h⟩)
  refine ⟨b,hb,root,?_⟩
  rw [←pivotSlope (w:=w) hu ht ha]
  change 1-(1+α)*z/U≤1-(1+α)*b/U
  linarith only [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb.2 (show 0≤1+α by linarith)) hu.le]
end
end NativeCredit
#print axioms NativeCredit.highCashCharacterization
#print axioms NativeCredit.lawEq
#print axioms NativeCredit.span
#print axioms NativeCredit.bankPoly
#print axioms NativeCredit.supplierPoly
#print axioms NativeCredit.cashPeak
#print axioms NativeCredit.leastThreshold
#print axioms NativeCredit.bankSecant
#print axioms NativeCredit.repaymentRatio
#print axioms NativeCredit.bankMarginal
#print axioms NativeCredit.tradeDrop
#print axioms NativeCredit.thresholdSwitch
#print axioms NativeCredit.equalitiesInCredit
#print axioms NativeCredit.positiveSwitchPrincipalGap
#print axioms NativeCredit.supportingGain
#print axioms NativeCredit.fundedCompetitor
#print axioms NativeCredit.bankResponseExists
