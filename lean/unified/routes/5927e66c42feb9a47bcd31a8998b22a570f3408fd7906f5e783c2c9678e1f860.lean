import Proof
-- counter 核验 2×2 接口所有输入约束和六个顶点。公开参考要求实际完成流极限，至多允许一张流量表。提交 LP 允许多张可行流量表。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open LearningQueues
namespace TwoQueues
open scoped BigOperators
abbrev q : GParam := ⟨2,5⟩
def pair (u v : ℝ) : I q → ℝ := fun i => if i=0 then u else v
def mat (u v : ℝ) : Flow q := fun i j =>
  if j=0 then pair u v i else 2 - pair u v i
def listV (a : A q) : ℝ × ℝ :=
  match a.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (1,0)
  | 3 => (1,2)
  | 4 => (2,0)
  | _ => (2,1)
def basic (a : A q) : Flow q := mat (listV a).1 (listV a).2
def tune (a : A q) (j : I q) : ℝ :=
  let l := ∑ i, basic a i j
  let m : ℝ := 7/2
  let r := l/m
  (3*(l+m)*Real.log r-2*Real.sqrt ((m-l)^2+9*l*m*(Real.log r)^2))/(2*(m-l)^2*Real.log r)
def pickTie (s : Finset (A q)) : A q := if h : s.Nonempty then Classical.choose h else 0
def d : Input q := ⟨.ucb,fun _ => 2,fun _ => 7/2,1/2,1+∑ a,∑ j,|tune a j|,2,4,
  fun i j => if i=j then 1/2 else 0,basic,fun _ _ => pickTie⟩
def safe (e u v : ℝ) :=
  (0 ≤ u ∧ u ≤ 2) ∧ (0 ≤ v ∧ v ≤ 2) ∧ (1/2+e ≤ u+v ∧ u+v ≤ 7/2-e)
theorem two (i : I q) : i=0 ∨ i=1 := by
  have : i.val < 2 := i.isLt
  rcases show i.val=0 ∨ i.val=1 by omega with h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)
theorem six (a : A q) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by
  exact (by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) a
theorem sum2 {M : Type} [AddCommMonoid M] (f : I q → M) :
    (∑ i,f i)=f 0+f 1 := Fin.sum_univ_two f

theorem shape (e u v : ℝ) : validFlow d e (mat u v) ↔ safe e u v := by
  unfold validFlow safe
  simp only [sum2]
  constructor
  · rintro ⟨h,_,a⟩
    have f0 := h 0 0
    have f1 := h 0 1
    have f2 := h 1 0
    have f3 := h 1 1
    have b := a 0
    have c := a 1
    norm_num [mat,pair,d] at f0 f1 f2 f3 b c
    exact ⟨⟨f0,by linarith⟩,⟨f2,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨h,i⟩,⟨j,k⟩,l,m⟩
    refine ⟨?_,?_,?_⟩
    · intro a b
      rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;>
        norm_num [mat,pair] <;> linarith
    · intro a
      norm_num [mat,d]
    · intro a
      rcases two a with rfl|rfl <;> norm_num [mat,pair,d] <;> linarith

theorem recover {e : ℝ} {x : Flow q} (h : validFlow d e x) :
    x = mat (x 0 0) (x 1 0) := by
  funext i j
  have h' := h.2.1 i
  rw [sum2] at h'
  change x i 0 + x i 1 = 2 at h'
  rcases two i with rfl|rfl <;> rcases two j with rfl|rfl <;>
    norm_num [mat,pair] <;> linarith

theorem same {e : ℝ} {x y : Flow q} (hx : validFlow d e x) (hy : validFlow d e y)
    (h : x 0 0=y 0 0) (k : x 1 0=y 1 0) : x=y :=
  (recover hx).trans ((congrArg₂ mat h k).trans (recover hy).symm)
theorem safeOf {e : ℝ} {x : Flow q} (hx : validFlow d e x) :
    safe e (x 0 0) (x 1 0) :=
  (shape e _ _).mp ((recover hx) ▸ hx : validFlow d e (mat (x 0 0) (x 1 0)))
def edge (u : ℝ) := u=0 ∨ u=2
def endS (u v : ℝ) := u+v=1 ∨ u+v=3
def corner (u v : ℝ) := (edge u ∨ edge v) ∧ (edge u ∨ endS u v) ∧ (edge v ∨ endS u v)
theorem forced (u v : ℝ) (hu : vertex d (1/2) (mat u v)) :
    corner u v := by
  obtain ⟨⟨ua,ub⟩,⟨va,vb⟩,sa,sb⟩ := (shape _ _ _).mp hu.1
  have move (i j : ℝ) (l : safe (1/2) (u+i) (v+j)) (r : safe (1/2) (u-i) (v-j)) :
      i=0 ∧ j=0 := by
    have hw := hu.2 _ _ ((shape _ _ _).mpr l) ((shape _ _ _).mpr r) (by
      intro a b
      rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;>
        norm_num [mat,pair] <;> ring)
    have w := congrFun (congrFun hw 0) 0
    have z := congrFun (congrFun hw 1) 0
    norm_num [mat,pair] at w z
    constructor <;> linarith
  have r (a b c e : ℝ) (a1 : 0<a) (b1 : 0<b) (c1 : 0<c) (e1 : 0<e) :
      ∃ g : ℝ, 0<g ∧ g≤a ∧ g≤b ∧ g≤c ∧ g≤e := by
    obtain ⟨g,h,t⟩ := exists_between (lt_min (lt_min a1 b1) (lt_min c1 e1))
    simp only [lt_min_iff] at t
    exact ⟨g,h,t.1.1.le,t.1.2.le,t.2.1.le,t.2.2.le⟩
  refine ⟨?_,?_,?_⟩
  · by_contra h
    unfold edge at h;push_neg at h
    obtain ⟨⟨a,b⟩,c,e⟩ := h
    obtain ⟨g,hg,l,m,n,p⟩ := r u (2-u) v (2-v) (lt_of_le_of_ne ua (Ne.symm a))
      (sub_pos.mpr (lt_of_le_of_ne ub b)) (lt_of_le_of_ne va (Ne.symm c)) (sub_pos.mpr (lt_of_le_of_ne vb e))
    exact hg.ne' (move g (-g) (by refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith)
      (by refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith)).1
  · by_contra h
    unfold edge endS at h;push_neg at h
    obtain ⟨⟨a,b⟩,c,e⟩ := h
    obtain ⟨g,hg,l,m,n,p⟩ := r u (2-u) (u+v-1) (3-(u+v)) (lt_of_le_of_ne ua (Ne.symm a))
      (sub_pos.mpr (lt_of_le_of_ne ub b)) (by apply sub_pos.mpr; exact lt_of_le_of_ne (by linarith) (Ne.symm c))
      (sub_pos.mpr (lt_of_le_of_ne (by linarith) e))
    exact hg.ne' (move g 0 (by refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith)
      (by refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith)).1
  · by_contra h
    unfold edge endS at h;push_neg at h
    obtain ⟨⟨a,b⟩,c,e⟩ := h
    obtain ⟨g,hg,l,m,n,p⟩ := r v (2-v) (u+v-1) (3-(u+v)) (lt_of_le_of_ne va (Ne.symm a))
      (sub_pos.mpr (lt_of_le_of_ne vb b)) (by apply sub_pos.mpr; exact lt_of_le_of_ne (by linarith) (Ne.symm c))
      (sub_pos.mpr (lt_of_le_of_ne (by linarith) e))
    exact hg.ne' (move 0 g (by refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith)
      (by refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith)).2
@[simp] lemma b0 : basic 0 = mat 0 1 := rfl
@[simp] lemma b1 : basic 1 = mat 0 2 := rfl
@[simp] lemma b2 : basic 2 = mat 1 0 := rfl
@[simp] lemma b3 : basic 3 = mat 1 2 := rfl
@[simp] lemma b4 : basic 4 = mat 2 0 := rfl
@[simp] lemma b5 : basic 5 = mat 2 1 := rfl
@[simp] lemma bdef (a : A q) : d.basic a = basic a := rfl
@[simp] lemma sdef (j : I q) : d.service j = 7/2 := rfl
@[simp] lemma edef : d.epsilon = 1/2 := rfl
@[simp] lemma zerodef : q.order = 2 := rfl

def ends (u v : ℝ) := (edge u ∧ edge v) ∨ (edge u ∧ endS u v) ∨ (edge v ∧ endS u v)
theorem hard (u v : ℝ) (hs : safe (1/2) u v) (he : ends u v) :
    vertex d (1/2) (mat u v) := by
  refine ⟨(shape _ _ _).mpr hs,?_⟩
  intro y z hy hz h
  obtain ⟨⟨a,b⟩,⟨c,e⟩,f,g⟩ := safeOf hy
  obtain ⟨⟨i,j⟩,⟨k,l⟩,m,n⟩ := safeOf hz
  have h1 := h 0 0
  have h2 := h 1 0
  norm_num [mat,pair] at h1 h2
  have left (w : edge u) : y 0 0 = z 0 0 := by rcases w with w|w <;> linarith
  have right (w : edge v) : y 1 0 = z 1 0 := by rcases w with w|w <;> linarith
  have cen (w : endS u v) : y 0 0+y 1 0 = z 0 0+z 1 0 := by rcases w with w|w <;> linarith
  rcases he with ⟨w,t⟩|⟨w,t⟩|⟨w,t⟩
  · exact same hy hz (left w) (right t)
  · exact same hy hz (left w) (by linarith [left w,cen t])
  · exact same hy hz (by linarith [right w,cen t]) (right w)

theorem classify (u v : ℝ) (h : vertex d (1/2) (mat u v)) : ∃ a, basic a=mat u v := by
  obtain ⟨⟨a,b⟩,⟨c,e⟩,f,g⟩ := (shape _ _ _).mp h.1
  have k : ends u v := by
    obtain ⟨h₁,h₂,h₃⟩ := forced _ _ h
    unfold ends
    tauto
  have pairA (s : A q) (m : (listV s).1=u) (n : (listV s).2=v) : ∃ a, basic a=mat u v :=
    ⟨s,congrArg₂ mat m n⟩
  rcases k with ⟨p|p,j|j⟩|⟨p|p,j|j⟩|⟨p|p,j|j⟩
  · exfalso;linarith
  · exact pairA 1 (by change 0=u;linarith) (by change 2=v;linarith)
  · exact pairA 4 (by change 2=u;linarith) (by change 0=v;linarith)
  · exfalso;linarith
  · exact pairA 0 (by change 0=u;linarith) (by change 1=v;linarith)
  · exfalso;linarith
  · exfalso;linarith
  · exact pairA 5 (by change 2=u;linarith) (by change 1=v;linarith)
  · exact pairA 2 (by change 1=u;linarith) (by change 0=v;linarith)
  · exfalso;linarith
  · exfalso;linarith
  · exact pairA 3 (by change 1=u;linarith) (by change 2=v;linarith)

theorem represented (x : Flow q) : (∃ a, d.basic a=x) ↔ vertex d d.epsilon x := by
  constructor
  · rintro ⟨a,rfl⟩
    change vertex d (1/2) (basic a)
    rcases six a with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [b0,b1,b2,b3,b4,b5] <;> apply hard <;>
      norm_num [safe,ends,edge,endS]
  · intro h
    have e := recover h.1
    rw [e] at h ⊢
    exact classify _ _ h

theorem inject : Function.Injective d.basic := by
  intro a b h
  have x := congrFun (congrFun h 0) 0
  have y := congrFun (congrFun h 1) 0
  change basic a 0 0=basic b 0 0 at x
  change basic a 1 0=basic b 1 0 at y
  rcases six a with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases six b with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | norm_num [mat,pair] at x y
theorem countP (R : I q × I q → Prop) [DecidablePred R] :
    (Finset.univ.filter R).card = (∑ i, ∑ j, if R (i,j) then (1:ℕ) else 0) := by
  rw [← Fintype.sum_prod_type (f:=fun z => if R z then (1:ℕ) else 0)]
  simp
theorem countI (R : I q → Prop) [DecidablePred R] :
    (Finset.univ.filter R).card = (∑ j, if R j then (1:ℕ) else 0) := by simp
theorem nondeg (a : A q) : nondegenerate d (d.basic a) d.epsilon := by
  unfold nondegenerate
  rw [countP,countI]
  simp only [sum2]
  rcases six a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [mat,pair]
theorem spare : ∃ x a, vertex d 0 x ∧ nondegenerate d x 0 ∧ sameBasis d x (d.basic a) := by
  refine ⟨mat 2 0,4,⟨(shape _ _ _).mpr (by norm_num [safe]),?_⟩,?_,?_⟩
  · intro y z hy hz h
    have a := (safeOf hy).1.2
    have b := (safeOf hz).1.2
    have c := (safeOf hy).2.1.1
    have e := (safeOf hz).2.1.1
    have h1 := h 0 0
    have h2 := h 1 0
    norm_num [mat,pair] at h1 h2
    exact same hy hz (by linarith) (by linarith)
  · unfold nondegenerate
    rw [countP,countI]
    simp only [sum2]
    norm_num [mat,pair]
  · refine ⟨fun _ _ => Iff.rfl,?_⟩
    intro j
    simp only [sum2]
    rcases two j with rfl|rfl <;>norm_num [mat,pair]
theorem dual : dualOK d := by
  intro u v hv hu unique
  let t (i j : I q) := u i + v j = d.trueMean i j
  have touch (i : I q) : t i 0 ∨ t i 1 := by
    by_contra h
    have r := unique (fun j => if j=i then u i + 1 else u j) v (by
      intro j k eq
      by_cases y : j=i
      · subst j
        rcases two k with rfl|rfl
        · exact (h (Or.inl eq)).elim
        · exact (h (Or.inr eq)).elim
      · simpa [y] using eq) (fun _ z => z)
    have e := congrFun r.1 i
    simp at e
  have zero : v 0 = 0 ∨ v 1 = 0 := by
    by_contra h
    have r := unique (fun i => u i + 1) (fun j => v j - 1) (by
      intro i j h
      dsimp only
      linarith only [h]) (by
      intro i e
      rcases two i with rfl|rfl
      · exact (h (Or.inl e)).elim
      · exact (h (Or.inr e)).elim)
    have e := congrFun r.1 0
    simp at e
  have count : (v 0 = 0 ∧ v 1 = 0) ∨ (t 0 0 ∧ t 0 1) ∨ (t 1 0 ∧ t 1 1) := by
    by_contra h
    have r := unique (fun i => if t i 0 then u i + v 0 else u i + v 1) (fun _ => 0)
      (by
        intro i j e
        rcases two j with rfl|rfl
        · dsimp only;rw [if_pos (show t i 0 from e),add_zero,e]
        · have n : ¬t i 0 := by
            intro z
            rcases two i with rfl|rfl
            · exact h (Or.inr (Or.inl ⟨z,e⟩))
            · exact h (Or.inr (Or.inr ⟨z,e⟩))
          simp [n,e]) (fun _ _ => rfl)
    exact h (Or.inl ⟨(congrFun r.2 0).symm,(congrFun r.2 1).symm⟩)
  have a := touch 0
  have b := touch 1
  have i := hv 0
  have j := hv 1
  have k := hu 0 0
  have l := hu 1 1
  have m := hu 0 1
  have n := hu 1 0
  have nz : (v 0 = 0 ∧ v 1 = 0) ∨
      (t 0 0 ∧ t 0 1 ∧ v 0 ≠ 0 ∧ v 1 = 0) ∨ (t 1 0 ∧ t 1 1 ∧ v 0 = 0 ∧ v 1 ≠ 0) := by
    rcases count with e|e|e
    · exact Or.inl e
    · right;left;refine ⟨e.1,e.2,?_,?_⟩
      all_goals obtain ⟨e,f⟩ := e; norm_num [t,d] at e f
      · linarith
      · rcases zero with z|z <;> linarith
    · right;right;refine ⟨e.1,e.2,?_,?_⟩
      all_goals obtain ⟨e,f⟩ := e; norm_num [t,d] at e f
      · rcases zero with z|z <;> linarith
      · linarith
  rw [countP,countI]
  simp only [sum2]
  norm_num [t,d] at a b k l m n nz ⊢
  rcases nz with ⟨e,f⟩|⟨e,f,g,h⟩|⟨e,f,g,h⟩
  · have n1 : u 0 + v 1 ≠ 0 := by linarith
    have n2 : u 1 + v 0 ≠ 0 := by linarith
    have a1 := a.resolve_right n1
    have b1 := b.resolve_left n2
    simp only [if_pos a1,if_neg n1,if_neg n2,if_pos b1,if_pos e,if_pos f];norm_num
  · have n2 : u 1 + v 0 ≠ 0 := by linarith
    have b1 := b.resolve_left n2
    simp only [if_pos e,if_pos f,if_neg g,if_pos h,if_pos b1,if_neg n2]; norm_num
  · have n1 : u 0 + v 1 ≠ 0 := by linarith
    have a1 := a.resolve_right n1
    simp only [if_pos e,if_pos f,if_pos g,if_neg h,if_pos a1,if_neg n1]; norm_num
theorem clocks : tuning d := by
  have sum (a : A q) (j : I q) : tune a j ≤ ∑ b, ∑ k, |tune b k| := by
    apply le_trans (le_abs_self _)
    apply le_trans (Finset.single_le_sum (f:=fun i => |tune a i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))
    exact Finset.single_le_sum (f:=fun b => ∑ i, |tune b i|)
        (fun b _ => Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Finset.mem_univ a)
  refine ⟨by change (2:ℝ)>1;norm_num,?_,by change (1:ℝ) ≤ 4;norm_num,?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun i _ => abs_nonneg _)))
  intro a
  constructor
  · intro i j
    change 0 < basic a i j → 4 ≤ 4 * basic a i j
    rcases six a with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases two i with rfl|rfl <;>
      rcases two j with rfl|rfl <;> norm_num [mat,pair]
  intro j
  refine ⟨?_,?_,(sum a j).trans (le_add_of_nonneg_left zero_le_one)⟩
  all_goals
    dsimp only
    simp only [sum2]
    rcases six a with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases two j with rfl|rfl <;>
      norm_num [mat,pair]
theorem validInput : dataOK d := by
  refine ⟨by decide,by decide,by norm_num,?_,?_,?_,inject,represented,nondeg,spare,dual,?_,?_,clocks⟩
  · intro i;norm_num [d]
  · intro i j;dsimp [d];split <;> norm_num
  · intro i j k l h;dsimp [d];split <;>norm_num
  · refine ⟨4,?_⟩
    intro b h
    unfold rewardRate
    simp only [sum2]
    rcases six b with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h rfl).elim |
      norm_num [mat,pair,show d.trueMean = fun i j => if i=j then 1/2 else 0 from rfl]
  · intro n log s hs
    change pickTie s ∈ s
    rw [pickTie,dif_pos hs]
    exact Classical.choose_spec hs
end TwoQueues
open TwoQueues
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have a : (submitted q).feasible d (basic 0) := ((represented _).mp ⟨0,rfl⟩).1
  have b : (submitted q).feasible d (basic 1) := ((represented _).mp ⟨1,rfl⟩).1
  obtain ⟨x,hx,ex,_⟩ := ((h q).2 d validInput _ _).mpr ⟨_,a,rfl,rfl⟩
  obtain ⟨y,hy,ey,_⟩ := ((h q).2 d validInput _ _).mpr ⟨_,b,rfl,rfl⟩
  change x = basic 0 at ex
  change y = basic 1 at ey
  have contra := LearningQueues.physicalLimitUnique (p:=q) (d:=d) hx hy
  exact (show (0:A q) ≠ 1 by decide) (inject (ex.symm.trans (contra.trans ey)))
theorem R14attainable :
    ∃ (p : GParam) (d : GInput p), (gold p).accepts d ∧ (submitted p).accepts d ∧
      (∃ y, (submitted p).feasible d y ∧ (submitted p).value d y = 0) ∧
      ¬ (∃ y, (gold p).feasible d y ∧ (gold p).value d y = 0) := by
  have a : (submitted q).feasible d (basic 1) := ((represented _).mp ⟨1,rfl⟩).1
  have b : validFlow d d.epsilon (basic 4) := ((represented _).mp ⟨4,rfl⟩).1
  have e : (submitted q).value d (basic 1) = 0 := by
    change rewardRate d (mat 0 2) = 0
    simp only [rewardRate,sum2]
    norm_num [d,mat,pair]
  have f : rewardRate d (basic 4) = 2 := by
    change rewardRate d (mat 2 0) = 2
    simp only [rewardRate,sum2]
    norm_num [d,mat,pair]
  refine ⟨q,d,validInput,True.intro,⟨_,a,e⟩,?_⟩
  rintro ⟨y,hy,hv⟩
  have c := hy.2.2.2 _ b
  change rewardRate d y = 0 at hv
  rw [hv,f] at c
  norm_num at c
end
#print axioms TwoQueues.validInput
#check TwoQueues.validInput
#print axioms R14result
#check R14result
#print axioms R14attainable
#check R14attainable
