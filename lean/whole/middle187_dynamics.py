"""Supplemental Lean proofs of the public plan-and-value obligations.

The goal contains the actual submission and the pinned reference. Nothing
here can certify a result without type checking both and replaying the proof.
"""

_P0480 = (r"""
namespace RowWidths
open WholeReference
variable {p : Parameter}
def width (d : Input p) (x : Plan p) (t : Fin (p.horizon+1)) := previousWidth d x t.val
def half (i : Coord p) : Fin (p.followers+1) := ⟨i.val/2, by omega⟩
theorem owner (i : Coord p) : i.val = 2*(half i).val ∨ i.val = 2*(half i).val+1 := by
  unfold half; dsimp; omega
theorem parity (i : Coord p) (j : Fin (p.followers+1))
    (h : i.val=2*j.val ∨ i.val=2*j.val+1) : (i.val = 2*j.val) = (i.val%2=0) := by
  apply propext; omega
theorem recur (d : Input p) (x : Plan p) (t : Step p) :
    width d x t.succ = (d.featureRadius + (↑(2*(p.followers+1) : Nat) : ℝ) - 1) *
    (width d x t.castSucc + |x.command t| + 1 + d.disturbanceRadius + d.inputErrorRadius) := by
  simp only [width,show t.castSucc.val = t.val by rfl,Fin.val_succ,previousWidth,commandAt,dif_pos t.isLt,
     commonWidth,Nat.cast_sub (show 1 ≤ 2*(p.followers+1) by omega),Nat.cast_one]
  rw [show (⟨t.val,t.isLt⟩ : Step p) = t by rfl]
  ring
theorem rad (d : Input p) (x : Plan p) (t : Step p) :
    width d x t.castSucc + |x.command t| + 1 + d.disturbanceRadius + d.inputErrorRadius +
      width d x t.succ + 1 = radius d x t := by
  simp only [width,show t.castSucc.val = t.val by rfl,Fin.val_succ,radius,commonWidth]; ring
theorem interval (c b r a : ℝ) : |c-b|+r ≤ a ↔ b-a ≤ c-r ∧ c+r ≤ b+a := by
  rw [← le_sub_iff_add_le,abs_le]; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
theorem band (s c r : ℝ) : |s-c| ≤ r ↔ c-r ≤ s ∧ s ≤ c+r := by
  rw [abs_le]; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
theorem val (d : Input p) (x : Plan p) :
    (submitted p).value d (x,width d x) = (gold p).value d x := by
  simp only [gold,submitted,WholeReference.model]
  apply Finset.sum_congr rfl
  intro t _
  rw [add_comm]
  simp only [pow_two]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (half (p:=p) i)]
  · rw [if_pos (owner i)]
    simp only [parity i _ (owner i)]
    simp only [weight,half,target,pow_two]; ring
  · intro j _ hj
    apply if_neg
    intro h
    exact hj (Fin.ext (show j.val = i.val / 2 by omega))
  · simp
end RowWidths
open RowWidths
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d _ x hx
      refine ⟨(x,width d x),⟨rfl,recur d x,?_,?_,fun t => abs_le.mpr (hx t).1⟩,rfl,val d x⟩
      · intro t i j h
        simp only [parity i j h,rad,interval]
        exact ⟨((hx t).2 i).1,((hx t).2 i).2.1⟩
      · intro t i
        rw [rad,band]
        exact ((hx t).2 i).2.2
    · intro d _ y hy
      rcases y with ⟨x,w⟩
      simp only [submitted] at hy
      obtain ⟨init,step,box,state,cmd⟩ := hy
      have hw : w = width d x := by
        funext i
        induction i using Fin.induction with
        | zero => exact init
        | succ i ih => rw [step i,recur d x i,ih]
      subst w
      refine ⟨x,fun t => ⟨abs_le.mp (cmd t),?_⟩,rfl,(val d x).symm⟩
      intro i
      have a := box t i (half i) (owner i)
      have b := state t i
      simp only [parity i _ (owner i),rad,interval] at a
      simp only [rad,band] at b
      exact ⟨a.1,a.2,b⟩
""")

_P0482 = (r"""
namespace Sliding
open WholeReference
variable {p : GParam}
def surface (d : GInput p) (x : Decision p) (t : Date p) :=
  error d x t + d.gain*d.dt*((∑ u, d.previous u)+(∑ u : Date p, if u ≤ t then error d x u else 0))
theorem slide (d : GInput p) (x : Decision p) (t : Date p) (hb : 0 < d.beta) :
    coupled d x t = (d.beta^d.vehicle.val / d.beta^d.nearest.val)*d.sentSliding d.nearest t - surface d x t := by
  unfold coupled surface
  simp only [zpow_sub₀ hb.ne', zpow_natCast]
theorem val (d : GInput p) (x : Decision p) (hd : (gold p).accepts d) :
    (submitted p).value d (x.u, x.state, error d x, surface d x, coupled d x) = (gold p).value d x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hf,hs,_⟩ := hd
  simp only [submitted,gold,WholeReference.model,Real.sqrt_mul hf.le,Real.sqrt_mul hs.le,Real.sqrt_sq_eq_abs]
  <;> rfl
end Sliding
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      have hb := hd.2.2.2.2.2.2.2.2.1
      obtain ⟨initial,motion,state,last⟩ := hx
      refine ⟨(x.u,x.state,WholeReference.error d x,Sliding.surface d x,WholeReference.coupled d x),
        ⟨initial,fun t => ⟨(motion t).1,(motion t).2.1⟩,fun _ => rfl,
        fun t => ⟨rfl, Sliding.slide d x t hb⟩,?_,state,last⟩,rfl,Sliding.val d x hd⟩
      rintro t w z ⟨a,b,c⟩
      rw [add_right_comm]
      exact (motion t).2.2 z c w a b
    · intro d hd y hy
      have hb := hd.2.2.2.2.2.2.2.2.1
      change WholeReference.Input p at d
      rcases y with ⟨u,v,e,s,r⟩
      obtain ⟨initial,motion,err,surf,ctl,state,last⟩ := hy
      let x : WholeReference.Decision p := ⟨u,v⟩
      have he : e = WholeReference.error d x := funext err
      subst e
      have hs : s = Sliding.surface d x := funext (fun t => (surf t).1)
      subst s
      have hr : r = WholeReference.coupled d x := funext (fun t => (surf t).2.trans (Sliding.slide d x t hb).symm)
      subst r
      refine ⟨x,⟨initial,fun t => ⟨(motion t).1,(motion t).2,?_⟩,state,last⟩,rfl,(Sliding.val d x hd).symm⟩
      intro z hz w a b
      rw [add_right_comm]
      exact ctl t w z ⟨a,b,hz⟩
""")

_PROOFS = {
    "P0480": _P0480,
    "P0482": _P0482,
}


def alternatives(pid):
    helpers, tactic = _PROOFS.get(pid, ("", ""))
    return (), helpers, tactic

