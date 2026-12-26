import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
open FleetContinuationScopes Dispatch
abbrev p : Parameter := ⟨1,1,1,1⟩
def z : Demand p := fun _ _ _ => 0
def d : Input p := ⟨fun _ => 1,fun _ => true,fun _ _ _ _ => 0,fun _ _ _ => 0,fun _ _ v => if v=z then 1 else 0⟩
def f : MapRule p := fun _ _ v _ _ o => if v=z ∧ o=none then 1 else 0
def w : Forecast p := fun _ _ => 0
theorem forced {s : State p} (a : Send p) (h : Move s z a) (i : I p) (j : I p) (o : Mode p) :
    a i j o = if o = none then s i else 0 := by
  have l : ∀ u : L p, a i j (some u) = 0 := fun u => Nat.eq_zero_of_le_zero (h.2 i j u)
  cases o with
  | some u => simp [l]
  | none =>
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    have hn := h.1 i
    simp only [I,p,Mode,L,Fin.sum_univ_one,Fintype.sum_option] at hn
    simpa [l] using hn
theorem legal : Legal d := by
  refine ⟨⟨by decide,by decide,by simp [d,I,p],fun _ _ _ _ _ _ => le_rfl,?_⟩,fun _ => rfl⟩
  intro t _ s _
  refine ⟨fun v => ?_,?_,?_,?_⟩
  · change (0:ℝ) ≤ if v=z then 1 else 0
    split <;> norm_num
  · apply summable_of_ne_finset_zero (s:={z})
    intro v hv
    simp [d,show v≠z by simpa using hv]
  · simp [d]
  · intro v hv x y hx hy
    have e : v=z := by by_contra h; simp [d,h] at hv
    subst v
    funext i j o
    exact (forced x.send ⟨hx.1.1,hx.1.2.2⟩ i j o).trans
      (forced y.send ⟨hy.1.1,hy.1.2.2⟩ i j o).symm
theorem run : certificate d f w 1 0 d.initial := by
  rw [certificate]
  constructor
  · intro v hv
    have e : v=z := by by_contra h; simp [d,h] at hv
    subst v
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · constructor
      · intro i
        simp [d,f,p,I,Mode,L,Fintype.sum_option]
      · intro _ _ l
        simp [f,z]
    · intro b _
      simp [total,actual,d]
    · intro b hb
      funext i j o
      rw [forced b hb.1]
      simp [f,d]
    · rw [certificate]; rfl
  · simp [w,actual,d]
theorem different : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro eq
  let u : GInput p := .inr d
  let c : (faithful p).Raw u := (Sum.inr f,w)
  have ok : (gold p).accepts u := legal
  have cf : (faithful p).feasible u c := ⟨f,rfl,run⟩
  obtain ⟨y,hy,ey,_⟩ := ((eq p).2 u ok (Sum.inr f) _).mp (((effective p).2 u ok _ _).mpr ⟨c,cf,rfl,rfl⟩)
  obtain ⟨g,eg,all⟩ := hy.2.1 d rfl
  change y.1=Sum.inr f at ey
  have gf := Sum.inr.inj (eg.symm.trans ey)
  subst g
  let v : Demand p := fun _ _ _ => 1
  have ne : v ≠ z := fun e => Nat.one_ne_zero (congrFun (congrFun (congrFun e 0) 0) 0)
  have bad := (((all 0 d.initial v ⟨legal.1.2.2.1,by decide⟩).1 0).1)
  simp [f,d,ne] at bad
end R14
end
#print axioms R14.different
#check R14.different

