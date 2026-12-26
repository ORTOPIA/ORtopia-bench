
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
open Rail
-- Real operating times suffice even with negative sentinel breakpoints.
-- Arrival at the next stop cannot precede arrival at the current stop.
def chron (d : GInput p) : Prop :=
  ∀ x, timetable d x → ∀ (i : SectionIdx) j, x.arrive i.castSucc j ≤ x.arrive i.succ j

theorem sufficient (d : GInput p)
    (valid : ∀ i j, -20 ≤ d.running i j - 30 + d.runNoise i j) : chron d := by
  intro x t i j
  have e := t.2.1 i j
  have dw := (t.2.2.2 i.castSucc j).2.2.1
  rw [e.1,depart,run]
  linarith [e.2.1,valid i j]

section
variable (d : GInput p) (x : State p)
theorem nonnegative (ok : chron d) (t : timetable d x) (q : passengers d x) (s : Station) (j : Train p) :
    0 ≤ auxiliary x s j := by
  induction s using Fin.cases with
  | zero => simp [auxiliary]
  | succ i =>
    simp only [auxiliary,Fin.cases_succ]
    have a := sub_nonneg.mpr (ok x t i j)
    have b := (q i.castSucc j).2.2.2.1
    exact div_nonneg (mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) b)) a) (by norm_num)
theorem physical (w : M p) (bd : x.board=boarding d x) (gg : gears d x) (ok : chron d) :
    (submitted p).feasible d (pack d x w) ↔ (gold p).feasible d x ∧ w=taken d x := by
  dsimp only [submitted,pack]
  have pi (s : Station) (j : Train p) : (∑ i : Station, if i.val + 1 = s.val then x.onboard i j else 0) = incoming x s j :=
    ps (n:=9) (fun i => x.onboard i j) s
  have mb (s : Station) (j : Train p) : max (braking d x s j - (∑ k,x.transfer s j k) / 0.7) 0 =
     max 0 (braking d x s j - sent x s j / 0.7) := max_comm _ _
  have mt (s : Station) (j : Train p) : max (traction d x s j - received x s j) 0 =
     max 0 (traction d x s j - received x s j) := max_comm _ _
  simp only [abs_le,pi,ps,pt,recd,show (7:ℝ)/10=0.7 by norm_num,show (3:ℝ)/100=0.03 by norm_num,
     show (9:ℝ)/10=0.9 by norm_num,show (75:ℝ)/1000=0.075 by norm_num,mb,mt]
  constructor
  · rintro ⟨ar,ad,u,f,n,h,pax,lim,dw,_,_,o,en,st,b⟩
    have t : timetable d x := ⟨f,fun i j => ⟨n i j,(ar i j).1,(ar i j).2,gg i j⟩,
      fun j => u 4 j rfl,fun i j => ⟨(ad i j).1,(ad i j).2,(max_le_iff.mp (dw i j)).1,h i j⟩⟩
    have q : passengers d x := by
      intro i j
      dsimp only
      rw [bd]
      obtain ⟨⟨b1,b2⟩,b3,b4,b5,b6⟩ := lim i j
      exact ⟨rfl,(pax i j).1,(pax i j).2,b1,b2,b5,b3,b4,b6,(max_le_iff.mp (dw i j)).2⟩
    have eq : w=taken d x := funext fun i => funext fun j => (st i j).1
    subst w
    refine ⟨⟨t,q,?_,?_⟩,rfl⟩
    · intro i j k
      have l := o i (opposite i) j k (by simp [opposite];omega)
      rw [← overlapEq];exact l
    · intro i j
      have e := energy d x (fun s k => (b s k).2.2) i j
      exact ⟨(en i j).1.2,(en i j).2.2,(st i j).2,(b i j).2.2.1,(b i j).2.2.2,
        e.2.1,e.2.2,(b i j).2.1.1,(b i j).2.1.2,nonnegative d x ok t q i j⟩
  · rintro ⟨⟨t,q,o,en⟩,rfl⟩
    refine ⟨fun i j => ⟨(t.2.1 i j).2.1,(t.2.1 i j).2.2.1⟩,
      fun i j => ⟨(t.2.2.2 i j).1,(t.2.2.2 i j).2.1⟩,?_,t.1,fun i j => (t.2.1 i j).1,
      fun i j => (t.2.2.2 i j).2.2.2,?_,?_,?_,?_,fun _ => ⟨rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
    · intro i j e
      have h : i=4 := Fin.ext e
      subst i;exact t.2.2.1 j
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h;exact ⟨h.2.1,h.2.2.1⟩
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h
      obtain ⟨_,_,_,a,b,c,e,f,g,_⟩ := h
      exact ⟨⟨a,b⟩,e,f,c,g⟩
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h
      exact max_le (t.2.2.2 i j).2.2.1 h.2.2.2.2.2.2.2.2.2
    · intro i j
      refine ⟨x.level i j,gg i j,?_,rfl,?_,rfl⟩
      · unfold traction outbound;rw [dif_pos (show i.castSucc.val<9 from i.isLt)];rfl
      · unfold gain outbound;rw [dif_pos (show i.castSucc.val<9 from i.isLt)];rfl
    · intro i v j k e
      have he := same i v e;subst v
      have h := o i j k;rw [← overlapEq] at h;exact h
    · intro i j
      exact ⟨⟨Finset.sum_nonneg (fun k _ => (o i j k).1),(en i j).1⟩,
        Finset.sum_nonneg (fun k _ => (o (opposite i) k j).1),(en i j).2.1⟩
    · intro i j;exact ⟨rfl,(en i j).2.2.1⟩
    · intro i j
      have z := energy d x (fun s k => ⟨(en s k).2.2.2.1,(en s k).2.2.2.2.1⟩) i j
      obtain ⟨_,_,_,a,b,_,_,c,e,_⟩ := en i j
      exact ⟨z.1,⟨c,e⟩,a,b⟩
end

theorem graph (p : GParam) (d : GInput p) (hd : (model p).accepts d)
    (order : chron d) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔ PlanGraph.Reachable (_root_.submitted p) d x v := by
  intro z v
  constructor
  · rintro ⟨x,h,rfl,rfl⟩
    have b : x.board=boarding d x := funext fun i => funext fun j => (h.2.1 i j).1
    have g : gears d x := fun i j => (h.1.2.1 i j).2.2.2
    exact ⟨pack d x (taken d x),(physical d x _ b g order).mpr ⟨h,rfl⟩,rfl,Rail.cost d x⟩
  · rintro ⟨y,h,rfl,rfl⟩
    obtain ⟨x,w,rfl,b,g⟩ := decomp d y h
    obtain ⟨a,rfl⟩ := (physical d x w b g order).mp h
    exact ⟨x,a,rfl,(Rail.cost d x).symm⟩
end Domain36
end
#print axioms Domain36.sufficient
#print axioms Domain36.physical
#print axioms Domain36.graph
