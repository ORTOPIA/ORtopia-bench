noncomputable section
open WholeReference
namespace Reform38

open Probe Classical
attribute [local instance] Classical.propDecidable
variable {p : GParam}

-- The printed reference records overspending as 'none'. A run returning
-- an amount therefore pays for its first action and has a defined suffix.
theorem stepPossible (d : Input p) (u : ChoicesAt p) (a : Step p)
    (l : List (Step p)) (H B : ℕ) (ok : run d u (a::l) H B ≠ none) :
    let c := u (l.length+1) H B
    (yes c a → 0 < H) ∧ (c.first a.1 = .probe → 0 < B) ∧
    run d u l (if yes c a then H-1 else H)
              (if c.first a.1 = .probe then B-1 else B) ≠ none := by
  obtain ⟨j,k⟩ := a
  dsimp only
  have actions (f : First) : f = .reject ∨ f = .accept ∨ f = .probe := by
    cases f <;> simp
  rcases actions ((u (l.length+1) H B).first j) with ha | ha | ha
  · refine ⟨by simp [yes,ha], by simp [ha], ?_⟩
    intro bad
    simp [yes,ha] at bad
    apply ok
    simp [run,ha,bad]
  · have hh : H ≠ 0 := by
      intro e
      apply ok
      subst H
      simp [run,ha]
    refine ⟨fun _ => Nat.pos_of_ne_zero hh, by simp [ha], ?_⟩
    intro bad
    simp [yes,ha] at bad
    apply ok
    simp [run,ha,hh,bad]
  · have hb : B ≠ 0 := by
      intro e
      apply ok
      subst B
      simp [run,ha]
    have outcomes (v : Bool) : v = false ∨ v = true := by cases v <;> simp
    rcases outcomes ((u (l.length+1) H B).second j k) with hk | hk
    · refine ⟨by simp [yes,ha,hk], fun _ => Nat.pos_of_ne_zero hb, ?_⟩
      intro bad
      simp [yes,ha,hk] at bad
      apply ok
      simp [run,ha,hb,hk,bad]
    · have hh : H ≠ 0 := by
        intro e
        apply ok
        subst H
        simp [run,ha,hb,hk]
      refine ⟨fun _ => Nat.pos_of_ne_zero hh, fun _ => Nat.pos_of_ne_zero hb, ?_⟩
      intro bad
      simp [yes,ha,hk] at bad
      apply ok
      simp [run,ha,hb,hk,hh,bad]

theorem tracked {d : Input p} {x : Decision p} (hf : full d x) (l : List (Step p))
    (ht : l.length ≤ d.realized.length) (H B : ℕ)
    (hh : H ≤ d.resource) (hb : B ≤ d.probes) (ok : run d x.policy l H B ≠ none) :
    ∃ h b, h l.length = H ∧ b l.length = B ∧ track d x.policy x.solution l h b := by
  induction l generalizing H B with
  | nil => exact ⟨fun _ => H,fun _ => B,rfl,rfl,fun i => Fin.elim0 i⟩
  | cons a l ih =>
    let n := l.length+1
    obtain ⟨hy,hc⟩ := hf n H B (Nat.succ_pos _) ht hh hb
    have hm := stepPossible d x.policy a l H B ok
    let h' := if yes (x.policy n H B) a then H-1 else H
    let b' := if (x.policy n H B).first a.1=.probe then B-1 else B
    have h0 : (h':ℝ) + (if yes (x.policy n H B) a then 1 else 0) = H := by
      by_cases e : yes (x.policy n H B) a
      · rw [if_pos e,show h'=H-1 from if_pos e,Nat.cast_sub (hm.1 e),Nat.cast_one,sub_add_cancel]
      · rw [if_neg e,show h'=H from if_neg e,add_zero]
    have b0 : (b':ℝ) + (if (x.policy n H B).first a.1=.probe then 1 else 0) = B := by
      by_cases e : (x.policy n H B).first a.1=.probe
      · rw [if_pos e,show b'=B-1 from if_pos e,Nat.cast_sub (hm.2.1 e),Nat.cast_one,sub_add_cancel]
      · rw [if_neg e,show b'=B from if_neg e,add_zero]
    obtain ⟨h,b,h1,b1,tr⟩ := ih
      (by simp at ht; omega) h' b' (by dsimp only [h'];split <;> omega) (by dsimp only [b'];split <;> omega) hm.2.2
    let hh' := setTop h n H
    let bb' := setTop b n B
    have hu : hh' n=H := if_pos rfl
    have bu : bb' n=B := if_pos rfl
    refine ⟨hh',bb',hu,bu,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      change solved d n (hh' n) (bb' n) (x.solution n (hh' n) (bb' n)) ∧
        localRule (x.solution n (hh' n) (bb' n)) (x.policy n (hh' n) (bb' n)) a ∧
        budget hh' bb' n (x.policy n (hh' n) (bb' n)) a
      have hu' : hh' (n-1)=h' := (keep h H (show l.length ≤ l.length from le_rfl)).trans h1
      have bu' : bb' (n-1)=b' := (keep b B (show l.length ≤ l.length from le_rfl)).trans b1
      rw [budget,hu,bu,hu',bu']
      exact ⟨hy,hc a,h0,b0⟩
    | succ i =>
      dsimp only
      rw [tail_time]
      exact appendTrack tr H B i

theorem fromDefined {d : Input p} (hd : (gold p).accepts d)
    (x : Decision p) (hx : (gold p).feasible d x)
    (ok : ((gold p).observe d x).collected ≠ none) :
    ∃ (h b : Book) (z : Oracle),
      (submitted p).feasible d ((gold p).observe d x,x.solution,h,b,z) ∧
      (submitted p).value d ((gold p).observe d x,x.solution,h,b,z) = (gold p).value d x := by
  obtain ⟨hl,hf⟩ := (full_iff d x).mp hx
  obtain ⟨h,b,hh,hb,tr⟩ := tracked hf d.realized le_rfl d.resource d.probes le_rfl le_rfl ok
  have ag : agreement x.policy x.policy h b d.realized := fun _ => ⟨rfl,fun _ => rfl⟩
  have he := rollout tr ag
  rw [hh,hb] at he
  have o := oracleRec hd d.realized
  refine ⟨h,b,oracle d d.realized,(verbatim _ _).mpr ?_,score_eq d x.volume⟩
  exact ⟨hl,⟨hh,hb⟩,fun i => (tr i).1,fun i => (tr i).2.1.1,fun i => (tr i).2.1.2,
    fun i => (tr i).2.2,he,o.1,fun i H B => ⟨o.2 i H B,(oracleValue hd _ _ o _ _).symm⟩⟩

-- Every feasible volume can be implemented, even on a supplied trace
-- containing a zero-mass type. Conversely we recover a complete feasible
-- policy from each submission. The optional conditional relaxation is
-- computed from the instance, never trusted as an unconstrained report.
-- Each policy with a defined rollout transfers exactly, including those on
-- zero-mass traces. The only fallback is an undefined off-support rollout.
theorem valid : ∀ p : WholeReference.Parameter,
    (WholeReference.model p).sense = (_root_.submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d →
      (∀ x, (WholeReference.model p).feasible d x →
        ∃ y, (_root_.submitted p).feasible d y ∧
          ((_root_.submitted p).observe d y).volume = x.volume ∧
          (_root_.submitted p).value d y = (WholeReference.model p).value d x ∧
          ((((WholeReference.model p).observe d x).collected ≠ none ∨ Probe.supported d d.realized) →
            (_root_.submitted p).observe d y = (WholeReference.model p).observe d x)) ∧
      (∀ y, (_root_.submitted p).feasible d y →
        ∃ x, (WholeReference.model p).feasible d x ∧
          x.volume = ((_root_.submitted p).observe d y).volume ∧
          (WholeReference.model p).value d x = (_root_.submitted p).value d y ∧
          ((WholeReference.model p).observe d x).collected =
            ((_root_.submitted p).observe d y).collected ∧
          ((WholeReference.model p).observe d x).benchmark =
            ((_root_.submitted p).observe d y).benchmark ∧
          ((WholeReference.model p).observe d x).conditionalRelaxation = Probe.conditional d ∧
          Probe.agreement ((_root_.submitted p).observe d y).policy x.policy
            y.2.2.1 y.2.2.2.1 d.realized ∧
          ∀ i : Fin d.realized.length, let t := d.realized.length - i.val
                                       x.solution t (y.2.2.1 t) (y.2.2.2.1 t) =
                                         y.2.1 t (y.2.2.1 t) (y.2.2.2.1 t)) ∧
      Probe.conditional d = WholeReference.halfValue d := by
  intro p
  refine ⟨(ortopiaTransfer p).1, ?_⟩
  intro d hd
  refine ⟨?_, ?_, Probe.half d⟩
  · intro x hx
    by_cases hs : ((WholeReference.model p).observe d x).collected ≠ none ∨
        Probe.supported d d.realized
    · have step := hs.elim (fun h => fromDefined hd x hx h)
          (fun h => Probe.fromGold hd h x hx)
      obtain ⟨h,b,z,hy,hv⟩ := step
      exact ⟨((WholeReference.model p).observe d x,x.solution,h,b,z),hy,rfl,hv,fun _ => rfl⟩
    · obtain ⟨y,hy,hm,hv⟩ := ((ortopiaTransfer p).2 d hd x.volume
        ((WholeReference.model p).value d x)).mp ⟨x,hx,rfl,rfl⟩
      exact ⟨y,hy,hm,hv,fun h => (hs h).elim⟩
  · rintro ⟨a,u,h,b,z⟩ hy
    exact Probe.toGold hd a u h b z hy

end Reform38
end
#print axioms Reform38.stepPossible
#print axioms Reform38.tracked
#print axioms Reform38.fromDefined
#print axioms Reform38.valid
