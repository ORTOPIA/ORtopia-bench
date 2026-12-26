import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
set_option maxHeartbeats 7800000
namespace Carrier
variable {p : GParam} (d : GInput p) (r : Route p) (x : GPlan p)
def pair := ∀ i j c u,
    r.clock (.inl i) - d.bigM*(2-bit (r.drone u (.inl i) (.inr c))-bit (r.drone u (.inr c) (.inl j))) ≤ r.clock (.inl j)
def canon (x : GPlan p) : GPlan p := fun k =>
  {x k with truckOrder := Sum.elim (fun i => (x k).truckOrder (.inl i)) (fun _ => 0)}
theorem air (a b : Node p) : ((∃ i j : Road p,a=.inl i ∧ b=.inl j ∧ d.roadArc i j=true) ∨
    ∃ (i : Road p) (c : Customer p),((a=.inl i ∧ b=.inr c) ∧ d.launch i c=true) ∨
    ((a=.inr c ∧ b=.inl i) ∧ d.land c i=true)) ↔ airArc d a b = true := by
  cases a <;> cases b <;> simp [airArc,and_assoc]
theorem nt (j : Road p) : (j.val≠0 ∧ j.val+1≠p.roadInterior+2) ↔ (j≠depot p ∧ j≠terminal p) := by
  simp only [depot,terminal,Ne,Fin.ext_iff,Fin.val_last,Fin.val_zero];omega
theorem ineq (a b : Bool) : bit a ≤ bit b ↔ (a=true → b=true) := by cases a <;> cases b <;> norm_num [bit]
theorem act (a b : Bool) : bit a = 1-bit b ↔ a ≠ b := by cases a <;> cases b <;> norm_num [bit]
theorem sumBit {I : Type} [Fintype I] (a : I → Bool) {u : ℝ} (hu : 0 ≤ u)
    (one : (∑ i,bit (a i)) ≤ 1) (e : ∀ i,a i=true → bit (a i) ≤ u) : (∑ i,bit (a i)) ≤ u := by
  by_cases h : ∃ i,a i=true
  · obtain ⟨i,h⟩ := h
    exact one.trans (by simpa [bit,h] using e i h)
  · have no : ∀ i, a i ≠ true := fun i q => h ⟨i,q⟩
    simpa [bit,no] using hu
theorem small {I : Type} [Fintype I] (a : I → Bool) (i : I) : bit (a i) ≤ ∑ j,bit (a j) :=
  Finset.single_le_sum (f:=fun j => bit (a j)) (by intro j _;dsimp only [bit];split <;> norm_num) (Finset.mem_univ i)
theorem non {I : Type} [Fintype I] (a : I → Bool) : 0 ≤ ∑ j,bit (a j) :=
  Finset.sum_nonneg (by intro j _;dsimp only [bit];split <;> norm_num)
theorem direction (hd : legal d) (h : routeOk d r) (i : Road p) :
    (∑ j, bit (r.truck i j)) ≤ 1 ∧ (∑ j, bit (r.truck j i)) ≤ 1 := by
  obtain ⟨a,_,o,e,b,_⟩ := h
  have stop := hd.2.2.2.2.2.2.1
  by_cases io : i=depot p
  · subst i
    have no (j) : r.truck j (depot p) ≠ true := fun z => by
      have w := a _ _ z;rw [(stop j).2.1] at w;contradiction
    exact ⟨o.le,by simp [bit,no]⟩
  by_cases ie : i=terminal p
  · subst i
    have no (j) : r.truck (terminal p) j ≠ true := fun z => by
      have w := a _ _ z;rw [(stop j).2.2] at w;contradiction
    exact ⟨by simp [bit,no],e.le⟩
  exact ⟨(b i io ie).2,(b i io ie).1.le.trans (b i io ie).2⟩
theorem cap : (∑ c,∑ u,d.demand c * served r u c) = ∑ c,d.demand c * ∑ u,served r u c := by
  simp only [Finset.mul_sum]
theorem forward (hd : legal d) (h : (gold p).feasible d x) (q : ∀ k,pair d (x k)) :
    (submitted p).feasible d x := by
  dsimp only [submitted]
  simp only [nt,Nat.cast_add,Nat.cast_ofNat]
  have g := h.1
  have tm := fun k => (g k).2.2.2.2.2.2.2.2.2.2.1
  have la := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.1
  have ld := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.2.1
  have ord := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have uc := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have bo := fun k => (g k).2.2.2.2.2.2.2.2.1
  refine ⟨fun k => (g k).1,fun k u i j e => (air d i j).mpr ((g k).2.1 u i j e),fun k => ⟨(g k).2.2.1,(g k).2.2.2.1⟩,
    ?_,fun k => (g k).2.2.2.2.2.1,?_,h.2,?_,?_,?_,fun k => (act _ _).mp (uc k).2.1,
    fun k u c => (uc k).2.2.1 c u,fun k i => ⟨(g k).2.2.2.2.2.2.2.2.2.1,(bo k i).1⟩,
    fun k i j e => (tm k i j e).1, fun k u i j e => ((tm k i j e).2.2 u).2,
    fun k u i c e => (la k i c u e).2,fun k u j c e => (ld k c j u e).2,fun k u i j c => q k i j c u,
    ?_,?_,fun k => (uc k).2.2.2⟩
  · intro k j v
    have a := (g k).2.2.2.2.1 j v.1 v.2
    exact ⟨a.1.symm,a.2⟩
  · intro k u j v
    have a := (g k).2.2.2.2.2.2.1 u j v.1 v.2
    exact ⟨a.2,a.1.symm⟩
  · intro k u i j e
    have a := (g k).2.1 _ _ _ e
    exact (ineq _ _).mp ((tm k i j a).2.2 u).1 e
  · intro k u i
    have a := (g k).2.2.2.2.2.2.2.1 i u
    have b := direction d _ hd (g k) i
    refine ⟨?_,b.1,?_,b.2⟩
    · exact sumBit (fun c => (x k).drone u (.inl i) (.inr c)) (non _) a.1
        (fun c e => (la k i c u ((g k).2.1 _ _ _ e)).1)
    · exact sumBit (fun c => (x k).drone u (.inr c) (.inl i)) (non _) a.2
        (fun c e => (ld k c i u ((g k).2.1 _ _ _ e)).1)
  · intro k;have a := (uc k).1;rw [cap] at a;exact a
  · intro k i j
    exact ⟨by exact_mod_cast (bo k (.inl i)).2.1,fun e => (tm k i j e).2.1⟩
  · intro k u i j
    exact ⟨by exact_mod_cast (bo k i).2.2 u,fun e => ord k u i j ((air d i j).mp e)⟩


theorem reverse (h : (submitted p).feasible d x) :
    (gold p).feasible d (canon x) ∧ ∀ k,pair d (canon x k) := by
  dsimp only [submitted] at h
  simp only [nt,Nat.cast_add,Nat.cast_ofNat] at h
  obtain ⟨a,b,c,g,v,u,cus,ride,pairing,cp,ac,atc,clk,t1,t2,t3,t4,t5,od,dd,fee⟩ := h
  refine ⟨⟨?_,cus⟩,fun k i j c u => t5 k u i j c⟩
  intro k
  have r := x k
  refine ⟨a k,fun z i j e => (air d i j).mp (b k z i j e),(c k).1,(c k).2,?_,v k,?_,?_,?_,
    (clk k (.inl (depot p))).1,?_,?_,?_,fun i j c z _ _ => t5 k z i j c,
    fun z i j e => (dd k z i j).2 ((air d i j).mpr e),?_,(act _ _).mpr (ac k),fun c z => atc k z c,fee k⟩
  · intro i n m;exact ⟨(g k i ⟨n,m⟩).1.symm,(g k i ⟨n,m⟩).2⟩
  · intro z i n m;exact ⟨(u k z i ⟨n,m⟩).2.symm,(u k z i ⟨n,m⟩).1⟩
  · intro i z
    have w := pairing k z i
    exact ⟨w.1.trans w.2.1,w.2.2.1.trans w.2.2.2⟩
  · intro i
    refine ⟨(clk k i).2,?_,fun z => ?_⟩
    · cases i with
      | inl i =>
        change ((x k).truckOrder (.inl i) : ℝ) ≤ _
        exact_mod_cast (od k i i).1
      | inr c =>
        change ((0:ℕ):ℝ) ≤ _
        exact_mod_cast (Nat.zero_le (p.roadInterior+2))
    · change ((x k).droneOrder z i : ℝ) ≤ _
      exact_mod_cast (dd k z i i).1
  · intro i j e
    exact ⟨t1 k i j e,(od k i j).2 e,fun z => ⟨(ineq _ _).mpr (ride k z i j),t2 k z i j e⟩⟩
  · intro i c z e
    exact ⟨(small (fun m => (x k).drone z (.inl i) (.inr m)) c).trans (pairing k z i).1,t3 k z i c e⟩
  · intro c j z e
    exact ⟨(small (fun m => (x k).drone z (.inr m) (.inl j)) c).trans (pairing k z j).2.2.1,t4 k z j c e⟩
  · rw [cap];exact cp k
theorem cost : (submitted p).value d x = (gold p).value d x := by
  dsimp only [submitted,gold,WholeReference.model,bit]
  apply Finset.sum_congr rfl;intro k _
  simp only [Finset.mul_sum,mul_assoc]
  apply congrArg₂ (· + ·) _ rfl
  apply congrArg₂ (· + ·) rfl
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
def withPairs (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { gold p with feasible := fun d x => (gold p).feasible d x ∧ ∀ k,pair d (x k),observe := fun _ x => canon x }
def view (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { submitted p with observe := fun _ x => canon x }
theorem paired : ∀ p,PlanGraph.Equivalent (withPairs p) (view p) := by
  intro p;apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x h => ⟨x,forward d x hd h.1 h.2,rfl,cost d x⟩
  · exact fun d _ x h => ⟨canon x,reverse d x h,rfl,(cost d x).symm⟩
theorem compress (S : Finset ℝ) (D : ℝ) (nn : 0 ≤ D) (ok : ∀ a ∈ S,0 ≤ a) :
    ∃ f : ℝ → ℝ,(∀ a ∈ S,0 ≤ f a ∧ f a ≤ a ∧ f a ≤ (S.card:ℝ)*D) ∧
      ∀ a ∈ S, ∀ b ∈ S,a ≤ b → min (b-a) D ≤ f b - f a ∧ f b - f a ≤ b-a := by
  induction S using Finset.induction_on_max with
  | h0 => exact ⟨id,by simp⟩
  | step b s mx ih =>
    have nn' := ok b (Finset.mem_insert_self b s)
    have fresh : b ∉ s := fun h => (mx b h).false
    by_cases ne : s.Nonempty
    · obtain ⟨f,h,u⟩ := ih (fun a ha => ok a (Finset.mem_insert_of_mem ha))
      let m := s.max' ne
      have hm : m ∈ s := Finset.max'_mem s ne
      let k := min (b-m) D
      have nonk : 0 ≤ k := le_min (sub_nonneg.mpr (mx m hm).le) nn
      have kt : k ≤ b-m := min_le_left _ _
      have kd : k ≤ D := min_le_right _ _
      let g := fun a => if a=b then f m+k else f a
      have gb : g b = f m+k := if_pos rfl
      have eq (a) (ha : a ∈ s) : g a=f a := if_neg (mx a ha).ne
      refine ⟨g,?_,?_⟩
      · intro a ha
        rw [Finset.card_insert_of_not_mem fresh,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        rcases Finset.mem_insert.mp ha with rfl|ha
        · rw [gb];exact ⟨add_nonneg (h m hm).1 nonk,by linarith [(h m hm).2.1],add_le_add (h m hm).2.2 kd⟩
        · rw [eq a ha];exact ⟨(h a ha).1,(h a ha).2.1,le_trans (h a ha).2.2 (le_add_of_nonneg_right nn)⟩
      · intro a ha c hc ac
        rcases Finset.mem_insert.mp hc with zz|hc2
        · subst c
          rcases Finset.mem_insert.mp ha with rfl|ha
          · simp [nn]
          · rw [gb,eq a ha]
            have am : a ≤ m := Finset.le_max' s _ ha
            have o := u a ha m hm am
            constructor
            · have h1 := min_le_left (b-a) D
              have h2 := min_le_right (b-a) D
              dsimp only [k]
              rw [min_def] at o
              rw [min_def (b-m)]
              split_ifs at o ⊢ <;> linarith
            · linarith [o.2]
        · rcases Finset.mem_insert.mp ha with zz|ha
          · subst a;exact False.elim ((mx c hc2).not_le ac)
          · rw [eq a ha,eq c hc2];exact u a ha c hc2 ac
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _ => 0,by simp [nn',nn]⟩
def bounded (d : GInput p) :=
  ∃ D : ℝ,0 ≤ D ∧ (∀ i j,d.roadTime i j ≤ D) ∧ (∀ i c,d.airTime i c ≤ D) ∧
    (Fintype.card (Node p) : ℝ)*D ≤ d.bigM
def normalized (r : Route p) : Route p :=
  {r with clock := fun _ => 0,early := fun _ => 0,truckOrder := Sum.elim (fun i => r.truckOrder (.inl i)) (fun _ => 0)}
def adjust (r : Route p) (f : ℝ → ℝ) : Route p :=
  {r with clock := fun i => f (r.clock i),early := fun c => r.early c + (r.clock (.inr c) - f (r.clock (.inr c)))}
theorem shorten (hd : bounded d) (h : routeOk d r) :
    ∃ f : ℝ → ℝ,routeOk d (adjust r f) ∧ pair d (adjust r f) := by
  obtain ⟨D,nn,tr,fl,top⟩ := hd
  obtain ⟨a,b,c,g,m,n,u,v,bo,zero,road,fly,land,q,ord,cp,ac,atc,late⟩ := h
  let S := Finset.univ.image r.clock
  have mem (i : Node p) : r.clock i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have ok : ∀ a ∈ S,0 ≤ a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact (bo i).1
  obtain ⟨f,hf,w⟩ := compress S D nn ok
  have ft (i) := hf (r.clock i) (mem i)
  have sz : (S.card:ℝ) ≤ Fintype.card (Node p) := by
    exact_mod_cast (show S.card ≤ Fintype.card (Node p) by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=r.clock)))
  have up (i) := (ft i).2.2.trans ((mul_le_mul_of_nonneg_right sz nn).trans top)
  have mp : 0 ≤ d.bigM := (ft (.inl (depot p))).1.trans (up _)
  have transfer (i j : Node p) (t : ℝ) (e : t ≤ D) (l : r.clock i + t ≤ r.clock j) :
      f (r.clock i) + t ≤ f (r.clock j) := by
    rcases le_total (r.clock i) (r.clock j) with y|y
    · have z := le_trans (le_min (show t ≤ r.clock j-r.clock i by linarith) e) (w _ (mem i) _ (mem j) y).1
      linarith
    · linarith [(w _ (mem j) _ (mem i) y).2]
  have timed (i j : Node p) (t : ℝ) (z : Bool) (e : t ≤ D)
      (l : r.clock i + t - d.bigM*(1-bit z) ≤ r.clock j) :
      f (r.clock i) + t - d.bigM*(1-bit z) ≤ f (r.clock j) := by
    have eb : bit z ≤ 1 := by cases z <;> norm_num [bit]
    have et := mul_nonneg mp (sub_nonneg.mpr eb)
    rw [add_sub_assoc] at l ⊢
    exact transfer _ _ _ ((sub_le_self _ et).trans e) l
  have complete : pair d (adjust r f) := by
    intro i j y z
    dsimp only [adjust]
    let l := r.drone z (.inl i) (.inr y)
    let t := r.drone z (.inr y) (.inl j)
    by_cases e : l=true ∧ t=true
    · have qr := q i j y z (b _ _ _ e.1) (b _ _ _ e.2)
      dsimp only [l,t] at e
      norm_num [bit,e.1,e.2] at qr ⊢
      simpa using transfer (.inl i) (.inl j) 0 nn (by simpa using qr)
    · have l1 : 1 ≤ 2 - bit l - bit t := by
        cases el : l <;> cases et : t <;> norm_num [bit] <;> exact False.elim (e ⟨el,et⟩)
      have l2 := mul_le_mul_of_nonneg_left l1 mp
      change f (r.clock (.inl i)) - d.bigM*(2-bit l-bit t) ≤ f (r.clock (.inl j))
      linarith [up (.inl i),(ft (.inl j)).1]
  refine ⟨f,⟨a,b,c,g,m,n,u,v,fun i => ⟨(ft i).1,(bo i).2⟩,?_,?_,?_,?_,
    fun i j y z _ _ => complete i j y z,ord,cp,ac,atc,?_⟩,complete⟩
  · exact le_antisymm ((ft _).2.1.trans zero.le) (ft _).1
  · intro i j e
    have r1 := road i j e
    exact ⟨timed _ _ _ _ (tr i j) r1.1,r1.2.1,fun z =>
      ⟨(r1.2.2 z).1,timed _ _ _ _ (tr i j) (r1.2.2 z).2⟩⟩
  · intro i y z e
    exact ⟨(fly i y z e).1,timed _ _ _ _ (fl i y) (fly i y z e).2⟩
  · intro y j z e
    exact ⟨(land y j z e).1,timed _ _ _ _ (fl j y) (land y j z e).2⟩
  · intro y
    refine ⟨(late y).1,add_nonneg (late y).2.1 (sub_nonneg.mpr (ft _).2.1),?_⟩
    dsimp only [adjust,served]
    have w := (late y).2.2
    unfold served at w
    linarith
def raw (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { gold p with accepts := fun d => legal d ∧ bounded d,observe := fun _ x k => normalized (x k) }
def reform (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { submitted p with observe := fun _ x k => normalized (x k) }
theorem fullClaim : ∀ p, PlanGraph.Equivalent (raw p) (reform p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have fs := fun k => shorten d (x k) hd.2 (h.1 k)
    let y : GPlan p := fun k => adjust (x k) (Classical.choose (fs k))
    have hy : (gold p).feasible d y := ⟨fun k => (Classical.choose_spec (fs k)).1,h.2⟩
    exact ⟨y,forward d y hd.1 hy (fun k => (Classical.choose_spec (fs k)).2),rfl,cost d y⟩
  · exact fun d _ x h => ⟨canon x,(reverse d x h).1,rfl,(cost d x).symm⟩
-- All required time increments, including those on unselected allowed arcs.
-- No extra inequalities for unlisted pairs enter this graph.
inductive Edge : Node p → Node p → ℝ → Prop
 | truck (i j : Road p) (h : d.roadArc i j=true) :
    Edge (.inl i) (.inl j) (d.roadTime i j-d.bigM*(1-bit (r.truck i j)))
 | ride (i j : Road p) (u) (h : d.roadArc i j=true) :
    Edge (.inl i) (.inl j) (d.roadTime i j-d.bigM*(1-bit (r.drone u (.inl i) (.inl j))))
 | launch (i c u) (h : d.launch i c=true) :
    Edge (.inl i) (.inr c) (d.airTime i c-d.bigM*(1-bit (r.drone u (.inl i) (.inr c))))
 | land (c j u) (h : d.land c j=true) :
    Edge (.inr c) (.inl j) (d.airTime j c-d.bigM*(1-bit (r.drone u (.inr c) (.inl j))))
 | both (i j c u) (h : d.launch i c=true) (g : d.land c j=true) :
    Edge (.inl i) (.inl j) (-(d.bigM*(2-bit (r.drone u (.inl i) (.inr c))-bit (r.drone u (.inr c) (.inl j)))))
inductive PathTime : Node p → ℝ → Prop
 | start (i : Node p) : PathTime i 0
 | step {i j : Node p} {t a : ℝ} : PathTime i t → Edge d r i j a → PathTime j (t+a)
def obey (z : Node p → ℝ) := (∀ i,0≤z i) ∧ ∀ i j a,Edge d r i j a → z i+a≤z j
theorem respects (h : routeOk d r) : obey d r r.clock := by
  obtain ⟨_,_,_,_,_,_,_,_,bo,_,road,fly,land,q,_⟩ := h
  refine ⟨fun i => (bo i).1,?_⟩
  intro i j a e
  cases e with
  | truck i j h => rw [← add_sub_assoc];exact (road i j h).1
  | ride i j u h => rw [← add_sub_assoc];exact ((road i j h).2.2 u).2
  | launch i c u h => rw [← add_sub_assoc];exact (fly i c u h).2
  | land c j u h => rw [← add_sub_assoc];exact (land c j u h).2
  | both i j c u h g => rw [← sub_eq_add_neg]; exact q i j c u h g
theorem every (z : Node p → ℝ) (hz : obey d r z) (i t) (h : PathTime d r i t) : t ≤ z i := by
  induction h with
  | start i => exact hz.1 i
  | @step i j t a _ e ih => exact le_trans (add_le_add_right ih _) (hz.2 i j a e)
def earlyTime (i) := sSup {t | PathTime d r i t}
theorem minimal (h : routeOk d r) : obey d r (earlyTime d r) ∧
   ∀ z,obey d r z → ∀ i,earlyTime d r i ≤ z i := by
  have mem (i) : Set.Nonempty {t | PathTime d r i t} := ⟨0,.start i⟩
  have bd (i) : BddAbove {t | PathTime d r i t} :=
    ⟨r.clock i,fun t e => every d r _ (respects d r h) i t e⟩
  refine ⟨⟨fun i => le_csSup (bd i) (PathTime.start i),?_⟩,
    fun z g i => csSup_le (mem i) (fun t e => every d r z g i t e)⟩
  intro i j a e
  apply (le_sub_iff_add_le).mp
  exact csSup_le (mem i) (fun t g => le_sub_iff_add_le.mpr (le_csSup (bd j) (PathTime.step g e)))
def timeBound := ∀ (r : Route p),routeOk d r → ∀ i t,PathTime d r i t → t ≤ d.bigM
theorem certified : timeBound d ↔ ∀ r,routeOk d r → ∃ z,obey d r z ∧ ∀ i,z i ≤ d.bigM := by
  constructor
  · exact fun h r e => ⟨earlyTime d r,(minimal d r e).1,
      fun i => csSup_le (show Set.Nonempty {t | PathTime d r i t} from ⟨0,.start i⟩) (fun t a => h r e i t a)⟩
  · intro h r e i t a
    obtain ⟨z,u,g⟩ := h r e
    exact (every d r z u i t a).trans (g i)
def scheduling : Route p :=
  { r with clock := earlyTime d r, early := fun c => r.early c+(r.clock (.inr c)-earlyTime d r (.inr c)) }
theorem projected (hb : timeBound d) (h : routeOk d r) :
    routeOk d (scheduling d r) ∧ pair d (scheduling d r) := by
  obtain ⟨z,w,u⟩ := (certified d).mp hb r h
  obtain ⟨a1,a2⟩ := minimal d r h
  have top (i) := (a2 z w i).trans (u i)
  have low := a2 r.clock (respects d r h)
  have mp : 0≤d.bigM := (a1.1 (.inl (depot p))).trans (top _)
  obtain ⟨a,b,c,g,m,n,v,y,bo,zero,road,fly,land,q,ord,cp,ac,atc,late⟩ := h
  have extra : pair d (scheduling d r) := by
    intro i j c u
    dsimp only [scheduling]
    let l := r.drone u (.inl i) (.inr c)
    let t := r.drone u (.inr c) (.inl j)
    by_cases e : l=true ∧ t=true
    · rw [sub_eq_add_neg]
      exact a1.2 _ _ _ (.both i j c u (b _ _ _ e.1) (b _ _ _ e.2))
    · have l1 : 1 ≤ 2 - bit l - bit t := by
        cases el : l <;> cases et : t <;> norm_num [bit] <;> exact False.elim (e ⟨el,et⟩)
      have l2 := mul_le_mul_of_nonneg_left l1 mp
      change earlyTime d r (.inl i) - d.bigM*(2-bit l-bit t) ≤ earlyTime d r (.inl j)
      linarith [top (.inl i),a1.1 (.inl j)]
  refine ⟨⟨a,b,c,g,m,n,v,y,fun i => ⟨a1.1 i,(bo i).2⟩,?_,?_,?_,?_,
    fun i j c u _ _ => extra i j c u,ord,cp,ac,atc,?_⟩,extra⟩
  · exact le_antisymm ((low _).trans zero.le) (a1.1 _)
  · intro i j e
    refine ⟨?_,(road i j e).2.1,fun u => ⟨((road i j e).2.2 u).1,?_⟩⟩
    · rw [add_sub_assoc];exact a1.2 _ _ _ (.truck i j e)
    · dsimp only;rw [add_sub_assoc];exact a1.2 _ _ _ (.ride i j u e)
  · intro i c u e
    refine ⟨(fly i c u e).1,?_⟩
    dsimp only;rw [add_sub_assoc];exact a1.2 _ _ _ (.launch i c u e)
  · intro c j u e
    refine ⟨(land c j u e).1,?_⟩
    dsimp only;rw [add_sub_assoc];exact a1.2 _ _ _ (.land c j u e)
  · intro c
    refine ⟨(late c).1,add_nonneg (late c).2.1 (sub_nonneg.mpr (low _)),?_⟩
    dsimp only [scheduling,served]
    have t := (late c).2.2
    unfold served at t
    linarith
def verifiedM (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { raw p with accepts := fun d => legal d ∧ timeBound d }
theorem business : ∀ p, PlanGraph.Equivalent (verifiedM p) (reform p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    let y : GPlan p := fun k => scheduling d (x k)
    have fs := fun k => projected d (x k) hd.2 (h.1 k)
    have hy : (gold p).feasible d y := ⟨fun k => (fs k).1,h.2⟩
    exact ⟨y,forward d y hd.1 hy (fun k => (fs k).2),rfl,cost d y⟩
  · exact fun d _ x h => ⟨canon x,(reverse d x h).1,rfl,(cost d x).symm⟩
end Carrier
end
#print axioms Carrier.paired
#print axioms Carrier.compress
#print axioms Carrier.shorten
#print axioms Carrier.fullClaim

#print axioms Carrier.certified
#print axioms Carrier.business

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 7800000
set_option maxRecDepth 6900
namespace Carrier
variable {p : GParam} (d : GInput p) (r : Route p)
-- No clock upper bound is needed for customers. Moreover an isolated
-- route which is impossible in a fleet plan need never be considered.
def roadHorizon := ∀ x : GPlan p,(gold p).feasible d x → ∀ k : Group p,
   ∃ z,obey d (x k) z ∧ ∀ i : Road p,z (.inl i) ≤ d.bigM

theorem inherited (h : timeBound d) : roadHorizon d := by
  intro x hx k
  obtain ⟨z,hz,he⟩ := (certified d).mp h (x k) (hx.1 k)
  exact ⟨z,hz,fun i => he (.inl i)⟩

theorem roadsOnly : roadHorizon d ↔ ∀ x : GPlan p,(gold p).feasible d x →
    ∀ k (i : Road p) t,PathTime d (x k) (.inl i) t → t ≤ d.bigM := by
  constructor
  · intro h x hx k i t ht
    obtain ⟨z,hz,hu⟩ := h x hx k
    exact (every d (x k) _ hz _ _ ht).trans (hu i)
  · intro h x hx k
    refine ⟨earlyTime d (x k),(minimal d (x k) (hx.1 k)).1,?_⟩
    intro i
    exact csSup_le (show Set.Nonempty {t | PathTime d (x k) (.inl i) t} from ⟨0,.start _⟩)
      (fun t a => h x hx k i t a)
theorem forRoads (hb : ∃ z,obey d r z ∧ ∀ i : Road p,z (.inl i) ≤ d.bigM) (h : routeOk d r) :
    routeOk d (scheduling d r) ∧ pair d (scheduling d r) := by
  obtain ⟨z,w,u⟩ := hb
  obtain ⟨a1,a2⟩ := minimal d r h
  have top (i) := (a2 z w (.inl i)).trans (u i)
  have low := a2 r.clock (respects d r h)
  have mp : 0≤d.bigM := (a1.1 (.inl (depot p))).trans (top _)
  obtain ⟨a,b,c,g,m,n,v,y,bo,zero,road,fly,land,q,ord,cp,ac,atc,late⟩ := h
  have extra : pair d (scheduling d r) := by
    intro i j c u
    dsimp only [scheduling]
    let l := r.drone u (.inl i) (.inr c)
    let t := r.drone u (.inr c) (.inl j)
    by_cases e : l=true ∧ t=true
    · rw [sub_eq_add_neg]
      exact a1.2 _ _ _ (.both i j c u (b _ _ _ e.1) (b _ _ _ e.2))
    · have l1 : 1 ≤ 2 - bit l - bit t := by
        cases el : l <;> cases et : t <;> norm_num [bit] <;> exact False.elim (e ⟨el,et⟩)
      have l2 := mul_le_mul_of_nonneg_left l1 mp
      change earlyTime d r (.inl i) - d.bigM*(2-bit l-bit t) ≤ earlyTime d r (.inl j)
      linarith [top i,a1.1 (.inl j)]
  refine ⟨⟨a,b,c,g,m,n,v,y,fun i => ⟨a1.1 i,(bo i).2⟩,?_,?_,?_,?_,
    fun i j c u _ _ => extra i j c u,ord,cp,ac,atc,?_⟩,extra⟩
  · exact le_antisymm ((low _).trans zero.le) (a1.1 _)
  · intro i j e
    refine ⟨?_,(road i j e).2.1,fun u => ⟨((road i j e).2.2 u).1,?_⟩⟩
    · rw [add_sub_assoc];exact a1.2 _ _ _ (.truck i j e)
    · dsimp only;rw [add_sub_assoc];exact a1.2 _ _ _ (.ride i j u e)
  · intro i c u e
    refine ⟨(fly i c u e).1,?_⟩
    dsimp only;rw [add_sub_assoc];exact a1.2 _ _ _ (.launch i c u e)
  · intro c j u e
    refine ⟨(land c j u e).1,?_⟩
    dsimp only;rw [add_sub_assoc];exact a1.2 _ _ _ (.land c j u e)
  · intro c
    refine ⟨(late c).1,add_nonneg (late c).2.1 (sub_nonneg.mpr (low _)),?_⟩
    dsimp only [scheduling,served]
    have t := (late c).2.2
    unfold served at t
    linarith
def fleet (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
   { raw p with accepts := fun d => legal d ∧ roadHorizon d }
end Carrier

open Carrier
theorem wider : ∀ p, PlanGraph.Equivalent (fleet p) (reform p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    let y : GPlan p := fun k => scheduling d (x k)
    have fs := fun k => forRoads d (x k) (hd.2 x h k) (h.1 k)
    have hy : (gold p).feasible d y := ⟨fun k => (fs k).1,h.2⟩
    exact ⟨y,forward d y hd.1 hy (fun k => (fs k).2),rfl,cost d y⟩
  · exact fun d _ x h => ⟨canon x,(reverse d x h).1,rfl,(cost d x).symm⟩
end
#print axioms Carrier.inherited
#print axioms Carrier.roadsOnly
#print axioms Carrier.forRoads
#print axioms wider

#check wider

#check Carrier.paired
#check Carrier.compress
#check Carrier.shorten
#check Carrier.fullClaim
#check Carrier.certified
#check Carrier.business
#check Carrier.inherited
#check Carrier.roadsOnly
#check Carrier.forRoads
#check wider
