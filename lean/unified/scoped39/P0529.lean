/- On ordinary measured data, determine exactly which reference
   designs transfer. No workload bound is inferred from the artificial
   fixed-width predicate in the public counterexample. -/
namespace Scope39
open Loop
theorem valid (p : GParam) :
    (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d : GInput p, (WholeReference.model p).accepts d → measured d →
      ∀ x : GPlan p,
        ((∃ y : Bool → ℝ, (submitted p).feasible d (x,y)) ↔
          (WholeReference.model p).feasible d x ∧ bays d x ∧
            F d (waitFix d x) ∧ F d (waitReturn d x)) ∧
        (∀ y : Bool → ℝ, (submitted p).feasible d (x,y) →
          (WholeReference.model p).value d x = (submitted p).value d (x,y)) := by
  refine ⟨rfl,?_⟩
  intro d hd hm x
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨y,h⟩
    obtain ⟨ok,w,peak,fin⟩ := (subShape d hd hm x y).mp h
    have g := ok.2.2.2.2
    obtain ⟨c,a⟩ := (maxima d x).mp ⟨y,peak⟩
    obtain ⟨z,f,r⟩ := (finiteEq d hm x g).mp fin
    exact ⟨(goldShape d x).mpr ⟨ok,c,a,z⟩,(windowEq d hd x g).mp w,f,r⟩
  · rintro ⟨hx,bay,f,r⟩
    obtain ⟨ok,c,a,fin⟩ := (goldShape d x).mp hx
    have g := ok.2.2.2.2
    obtain ⟨y,peak⟩ := (maxima d x).mpr ⟨c,a⟩
    exact ⟨y,(subShape d hd hm x y).mpr
      ⟨ok,(windowEq d hd x g).mpr bay,peak,(finiteEq d hm x g).mpr ⟨fin,f,r⟩⟩⟩
  · intro y h
    obtain ⟨ok,_,_,fin⟩ := (subShape d hd hm x y).mp h
    have g := ok.2.2.2.2
    obtain ⟨_,f,r⟩ := (finiteEq d hm x g).mp fin
    exact equalCost d hd hm x g f r y
end Scope39
#print axioms Scope39.valid

/- A fully periodic mathematical input. No width-dependent regularity
   predicate is used. The reference states only positivity of spacing and
   a bay-size lower bound. Its all-stop mode has no transfer terms. -/
noncomputable section
namespace Ring39
open Loop MeasureTheory Set
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
def d : GInput () := ⟨1,1,1,1,1,1,0,1,0,0,0,200,fun _ _ => 8,
  fun _ f => Continuous (fun p : ℝ × ℝ => f p.1 p.2),
  fun _ f => Continuous f,
  fun l f => Integrable f (volume.restrict (Ico 0 l)),
  fun a b f => ∫ z in a..b, f z⟩

def wide : GPlan () := ⟨1,1,1,1,fun _ => 4,fun _ => 1⟩

theorem accept : (gold ()).accepts d := by
  norm_num [gold,WholeReference.model,d,continuous_const]

theorem zones (cw : Bool) : P d cw = (fun _ => 4) ∧ Q d cw = (fun _ => 4) := by
  cases cw <;> constructor <;> funext u <;>
    simp [P,Q,d,intervalIntegral.integral_const,smul_eq_mul] <;> ring

theorem count (k : ℝ) : A d (fun _ => k) = k := by
  simp [A,d,intervalIntegral.integral_const]

theorem regular : measured d := by
  refine ⟨?_,fun _ => Iff.rfl,?_⟩
  · intro f
    change (∫ u in (0:ℝ)..1, f u) = ∫ u in Ico (0:ℝ) 1, f u
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ico]
  · intro cw
    rw [(zones cw).1,(zones cw).2,count]
    norm_num

theorem stream (cw : Bool) (u : ℝ) : base d cw u = 1 := by
  have straight : Continuous (fun x : ℝ => x) := continuous_id
  cases cw
  · change (∫ a in u..u+1/2, ∫ _ in (a-1/2)..u, (8:ℝ)) = 1
    simp only [intervalIntegral.integral_const,smul_eq_mul]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
       intervalIntegrable_const ((straight.sub continuous_const).intervalIntegrable _ _),
       intervalIntegral.integral_sub (straight.intervalIntegrable _ _) intervalIntegrable_const,
       integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  · change (∫ a in (u-1/2)..u, ∫ _ in u..(a+1/2), (8:ℝ)) = 1
    simp only [intervalIntegral.integral_const,smul_eq_mul]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
       ((straight.add continuous_const).intervalIntegrable _ _) intervalIntegrable_const,
       intervalIntegral.integral_add (straight.intervalIntegrable _ _) intervalIntegrable_const,
       integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring

theorem departs (cw : Bool) (u : ℝ) : flow d wide cw u = 1 := by
  simp [flow,wide,stream]

theorem peakWide (cw : Bool) : peak d wide cw := by
  refine ⟨0,⟨le_rfl,zero_lt_one⟩,?_,?_,?_⟩ <;> simp only [departs] <;> simp [wide,d]

theorem amounts :
    access d wide = (fun _ => 16) ∧ waitGold d wide = (fun _ => 0) ∧
    rideGold d wide = (fun _ => 5/2) ∧ transfers d wide = (fun _ => 0) ∧
    labor d wide = (fun _ => 5/2) ∧ stops wide = (fun _ => 1/4) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    funext u
    simp only [access,density,(zones true).1,(zones false).1,
      (zones true).2,(zones false).2,rideGold,stream,transfers,labor,stops,
      waitGold,v,b,amount,m,wide,Bool.false_eq_true,if_false,if_true,Nat.cast_one,
      sub_self,zero_mul,zero_div,mul_zero,zero_add,add_zero]
    all_goals norm_num [d]

theorem standard : (gold ()).feasible d wide := by
  apply (goldShape d wide).mpr
  refine ⟨?_,peakWide _,peakWide _,?_⟩
  · norm_num [rangeOk,d,wide,good,continuous_const]
  · have fin (c : ℝ) : F d (fun _ => c) := by
      exact integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
    obtain ⟨s,w,r,t,l,o⟩ := amounts
    rw [finiteGold,s,w,r,t,l,o]
    exact ⟨fin _,fin _,fin _,fin _,fin _,fin _⟩

theorem wideCost : (gold ()).value d wide = 145/2 := by
  obtain ⟨s,w,r,t,l,o⟩ := amounts
  rw [goldCost,s,w,r,o,l]
  simp only [boarded,(zones true).1,(zones false).1,count,transferCost,busKm]
  norm_num [d,h,m,wide]
theorem startFlow (x : GPlan ()) (ok : rangeOk d x) (cw : Bool) :
    1 ≤ flow d x cw 0 := by
  obtain ⟨⟨lc,_,la,_⟩,_,_,_,ok⟩ := ok
  obtain ⟨hs,hn⟩ := ok 0 ⟨le_rfl,zero_lt_one⟩
  have c : (1:ℝ) ≤ x.linesC := by exact_mod_cast lc
  have a : (1:ℝ) ≤ x.linesA := by exact_mod_cast la
  have j : 0 ≤ d.integral (0-x.bay 0*x.spacing 0/2) (0+x.bay 0*x.spacing 0/2)
      (fun v => d.integral v (0+x.bay 0*x.spacing 0/2) (d.demand v)) := by
    apply intervalIntegral.integral_nonneg (by nlinarith)
    intro u hu
    exact intervalIntegral.integral_nonneg hu.2 (fun _ _ => by norm_num [d])
  have pos : 0 < x.bay 0 := zero_lt_one.trans_le hn
  have c' := sub_nonneg.mpr c
  have a' := sub_nonneg.mpr a
  unfold flow
  rw [stream]
  dsimp only
  apply le_add_of_nonneg_right
  positivity

theorem locks (x : GPlan ()) (y : Bool → ℝ) (ok : rangeOk d x) (peak : maxed d x y) :
    x.linesC = 1 ∧ x.linesA = 1 := by
  have head (cw : Bool) : h x cw ≤ 1 := by
    have lo := (startFlow x ok cw).trans ((peak cw).1.2.2 0 ⟨le_rfl,zero_lt_one⟩)
    exact (peak cw).2.trans ((div_le_iff (zero_lt_one.trans_le lo)).mpr (by
      rw [one_mul]
      exact lo))
  have hc : x.headC ≤ 1 := head true
  have ha : x.headA ≤ 1 := head false
  obtain ⟨⟨lc,_,la,_⟩,⟨_,_,c,a⟩,_⟩ := ok
  constructor
  · by_contra ne
    rw [if_pos (by omega : x.linesC > 1)] at c
    change 1 + 1 ≤ x.headC at c
    linarith
  · by_contra ne
    rw [if_pos (by omega : x.linesA > 1)] at a
    change 1 + 1 ≤ x.headA at a
    linarith

theorem stopCost (x : GPlan ()) (g : good d x) (w : simple d x) (f : F d (stops x)) :
    1/2 ≤ A d (stops x) := by
  rw [← count (1/2),(regular.1 _),(regular.1 _)]
  have c : IntegrableOn (fun _ : ℝ => (1:ℝ)/2) (onRing d) :=
    integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
  apply setIntegral_mono_on c ((regular.2.1 _).mp f) measurableSet_Ico
  intro u hu
  obtain ⟨s,t⟩ := g u hu
  have prod : x.bay u*x.spacing u ≤ 2 := by
    obtain ⟨l,r,a⟩ := w u hu
    unfold low high at *
    simp only [show d.circumference = 1 from rfl] at l r a
    rcases a with a|a <;> linarith
  apply one_div_le_one_div_of_le s
  nlinarith

theorem nonneg (f : ℝ → ℝ) (hf : ∀ u, inside d u → 0 ≤ f u) : 0 ≤ A d f := by
  rw [regular.1]
  exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ico).mono hf)

theorem lower (x : GPlan ()) (y : Bool → ℝ) (hy : (submitted ()).feasible d (x,y)) :
    100 ≤ (submitted ()).value d (x,y) := by
  obtain ⟨ok,w,peak,_,fw,fr,_,_,_,fs⟩ := (subShape d accept regular x y).mp hy
  obtain ⟨lc,la⟩ := locks x y ok peak
  have g := ok.2.2.2.2
  have hstop := stopCost x g w fs
  have hac : 0 ≤ A d (access d x) := by
    apply nonneg
    intro u hu
    have sp := (g u hu).1
    simp only [access,density,(zones true).1,(zones false).1,(zones true).2,(zones false).2,
      show d.walkSpeed = 1 from rfl]
    positivity
  have hr : 0 ≤ A d (rideGold d x) := by
    apply nonneg
    intro u hu
    obtain ⟨sp,ba⟩ := g u hu
    have pos := zero_lt_one.trans_le ba
    have bn := sub_nonneg.mpr ba
    simp only [rideGold,stream,v,b,amount,m,lc,la,Bool.false_eq_true,if_false,if_true,
      Nat.cast_one,sub_self,zero_mul,zero_div,mul_zero,zero_add,add_zero,
      show d.cruise = 1 from rfl,show d.stopLoss = 1 from rfl]
    positivity
  have wait : A d (waitGold d x) = 0 := by
    have eq : waitGold d x = fun _ => 0 := by
      funext u
      simp [waitGold,b,amount,m,lc,la]
    rw [eq,count]
  have boarding (cw : Bool) : 0 ≤ boarded d x cw := by
    have hc := ok.2.1.1
    have ha := ok.2.1.2.1
    cases cw <;> simp only [boarded,h,m,(zones true).1,(zones false).1,count,
      Bool.false_eq_true,if_false,if_true,lc,la,Nat.cast_one] <;>
      norm_num <;> positivity
  rw [← equalCost d accept regular x g fw fr y,goldCost,wait]
  simp only [transferCost,busKm,show d.transferPenalty = 0 from rfl,show d.kmRate = 0 from rfl,
    show d.lineRate = 0 from rfl,show d.hourRate = 0 from rfl,show d.stopRate = 200 from rfl,
    show d.timeValue = 1 from rfl,zero_mul,zero_div,div_one,add_zero]
  linarith only [boarding true,boarding false,hr,hac,hstop]

theorem strict :
    (WholeReference.model ()).accepts d ∧
    (WholeReference.model ()).sense = .min ∧ (submitted ()).sense = .min ∧
    (WholeReference.model ()).feasible d wide ∧
    (WholeReference.model ()).value d wide = 145/2 ∧
    (∀ z, (submitted ()).feasible d z → 100 ≤ (submitted ()).value d z) :=
  ⟨accept,rfl,rfl,standard,wideCost,fun ⟨x,y⟩ h => lower x y h⟩
end Ring39
end
#print axioms Ring39.strict
