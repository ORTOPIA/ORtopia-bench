import Upgrade
set_option autoImplicit false
namespace R17
open ChargerRing
variable {p : GParam}

/- 原稿 walk、designSet、equilibrium 允许一般网络、每站给定上限和
   可替换的流。核验实际转写中一切可行决策的站点、设备和流。 -/
theorem fixed (d : GInput p) (x : GPlan p) (hx : (submitted p).feasible d x)
    (i : Site p) :
    (d.next i).val = (i.val + 1) % p.n ∧ x.built i = true ∧
    (x.chargers i = 1 ∨ x.chargers i = 2) ∧
    x.evFlow i = d.ev i ∧ x.gasFlow i = d.gas i := by
  have h := (Charge.legal d x).mp hx
  exact ⟨d.next_eq i, every_station_opens d x h i,
         (Charge.stable h i).2.2, (h i).1, (h i).2.1⟩

def equip (d : GInput p) (n : Nat) : GPlan p :=
  ⟨fun _ => true, fun _ => n, d.ev, d.gas⟩

/- 固定同一个输入和流。两台设备总可行，三台总被拒绝。
   原稿允许调节设备上限，这里没有假定其通用目标的任何数值。 -/
theorem result (p : GParam) (d : GInput p) :
    (submitted p).feasible d (equip d 2) ∧
    ¬ (submitted p).feasible d (equip d 3) := by
  constructor
  · apply (Charge.legal d _).mpr
    intro i
    refine ⟨rfl,rfl,iff_of_true rfl (by change (0 : Nat) < 2; decide),le_rfl,?_⟩
    simpa only [depletion,equip,if_true] using (d.riskGap i).1.le
  · intro bad
    have pos : 0 < p.n := lt_of_lt_of_le (by decide : 0 < 3) p.ringSize
    have cap := (fixed d _ bad ⟨0,pos⟩).2.2.1
    change (3 : Nat) = 1 ∨ (3 : Nat) = 2 at cap
    exact (by decide : ¬ ((3 : Nat) = 1 ∨ (3 : Nat) = 2)) cap

end R17
#check R17.fixed
#print axioms R17.fixed
#check R17.result
#print axioms R17.result
