import Upgrade
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option linter.unusedVariables false
noncomputable section
open WholeReference Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace R15
-- 题面只对乘客组限定后方目的站，直达按每个出发站、目的站及分钟给定。原稿 directSize、tripData 遍历全部站对，run 显式声明为非负实数。
variable {p : GParam}
def responseByRecord {p : Parameter} (d : Input p) (x : Plan p) (w : Scenario p) : Prop :=
  let r := x.response w
  (∀ u v t, (r.direct u v t).isSome = true → d.directArc u v t = true) ∧
  (∀ g, available d x w g (r.service g) ∧ ∀ a, available d x w g a → a ≠ r.service g →
    departs x.shared (d.origin w g) (r.service g) < departs x.shared (d.origin w g) a) ∧
  (∀ i u, (∑ g, if r.service g = .inl i ∧ d.origin w g ≤ u ∧ u < d.destination w g then d.riders w g else 0)
    ≤ d.capacity * modules (r.consist i u)) ∧
  (∀ u v t, (∑ g, if r.service g = .inr t ∧ d.origin w g = u ∧ d.destination w g = v then d.riders w g else 0)
    ≤ d.capacity * directModules r u v t) ∧
  (∀ (u v : Station p) t, u.val+1 = v.val → v.val < p.extraStations+1 → 0 ≤ stock d x w u v t ∧
    stock d x w u v t ≤ d.inventoryLimit v)


def corridor (p : GParam) :=
  { gold p with feasible := fun d x =>
      (timetableOk d x.shared ∧ ∀ w, responseByRecord d x w) ∧ chronological x }
theorem byRecordForward (d : GInput p) (x : GPlan p) (hc : chronological x) (h : (timetableOk d x.shared ∧ ∀ w, responseByRecord d x w)) :
    (submitted p).feasible d (x,level d x) := by
  obtain ⟨⟨start,dwell,journey,gap⟩,ok⟩ := h
  dsimp only [submitted]
  simp only [waitCalc]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun w i u => (fixedCapacity d x w i u).mp ((ok w).2.2.1 i u),
     fun w u v t => (directCapacity d x w u v t).mp ((ok w).2.2.2.1 u v t),
     fun w v _ => beginLevel d x w v,?_⟩
  · intro i v
    obtain ⟨a,b,c,e⟩ := start i
    constructor
    · rintro (z|z)
      · exact (show (0:Station p) = v from Fin.ext z.symm) ▸ c
      · exact (show Fin.last (p.extraStations+1) = v from Fin.ext z.symm) ▸ e
    · intro z
      have eq : v = 0 := Fin.ext z
      subst v
      exact (startTime d x i).mp ⟨a,b⟩
  · intro i v
    obtain ⟨a,b,c⟩ := dwell i v
    simpa only [clockEq,ge_iff_le,bit] using And.intro (And.intro b c) a
  · intro i j v e
    have z := gap i j v e.symm
    rw [clockEq,clockEq] at z
    linarith
  · intro i u v e
    have z := journey i u v e.symm
    simp only [clockEq,bit] at z
    have nz := hc i u v e.symm
    rw [clockEq,clockEq] at nz
    constructor <;> linarith
  · intro w u v t q
    exact (ok w).1 u v t ((optionActive _).mpr q)
  · intro w g i
    have c := (eligible d x w g).mp ((ok w).2.1 g) (.inl i)
    simpa only [available,arrives,departs,clockEq] using c
  · intro w g t
    have c := (eligible d x w g).mp ((ok w).2.1 g) (.inr t)
    simpa only [available,arrives,departs,clockEq,optionActive] using c
  · intro w v t hv
    let u : Station p := ⟨v.val-1,by omega⟩
    have e : u.val+1=v.val := by dsimp [u];omega
    exact ⟨levelStep d x w v t,(stockEq d x w u v e t).mp ((ok w).2.2.2.2 u v t e (by omega))⟩

theorem byRecordBackward (d : GInput p) (x : GPlan p) (y : Levels p)
    (h : (submitted p).feasible d (x,y)) : (timetableOk d x.shared ∧ ∀ w, responseByRecord d x w) := by
  dsimp only [submitted] at h
  simp only [waitCalc] at h
  obtain ⟨start,dwell,gap,journey,arcs,fixed,direct,cap,dCap,init,steps⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨a,b⟩ := (startTime d x i).mpr ((start i 0).2 rfl)
    exact ⟨a,b,(start i 0).1 (.inl rfl),(start i _).1 (.inr rfl)⟩
  · intro i v
    obtain ⟨⟨a,b⟩,c⟩ := dwell i v
    simpa only [clockEq,ge_iff_le,bit] using And.intro c (And.intro a b)
  · intro i u v e
    have z := (journey i u v e.symm).2
    simp only [clockEq,bit]
    linarith
  · intro i j v e
    have z := gap i j v e.symm
    rw [clockEq,clockEq]
    linarith
  · intro w
    refine ⟨?_,?_,fun i u => (fixedCapacity d x w i u).mpr (cap w i u),
      fun u v t => (directCapacity d x w u v t).mpr (dCap w u v t),?_⟩
    · intro u v t e
      have a := arcs w u v t ((optionActive _).mp e)
      exact a
    · intro g
      apply (eligible d x w g).mpr
      intro a
      cases a with
      | inl i => simpa only [available,arrives,departs,clockEq] using fixed w g i
      | inr t => simpa only [available,arrives,departs,clockEq,optionActive] using direct w g t
    · intro u v t e hv
      have m : v.val>0 ∧ v.val ≤ p.extraStations := by omega
      have s := tracing d x w v (y w v) (init w v m) (fun i => (steps w v i m).1)
      apply (stockEq d x w u v e t).mpr
      rw [← s _ t.isLt]
      exact (steps w v t m).2



theorem result (p : GParam) : PlanGraph.Equivalent (corridor p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨(x,level d x),byRecordForward d x h.2 h.1,rfl,(costEq d x _).symm⟩
  · intro d hd x h
    refine ⟨x.1,⟨byRecordBackward d x.1 x.2 h,?_⟩,rfl,costEq d x.1 x.2⟩
    intro i u v e
    have hq := h.2.2.2.1 i u v e.symm
    rw [clockEq,clockEq]
    linarith only [hq.1,hq.2]



end R15
end
#check R15.result
#print axioms R15.result

