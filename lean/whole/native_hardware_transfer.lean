import WholeReference
import NativeTransfer
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
open WholeReference
open private walk bit from WholeReference
open scoped BigOperators Classical
namespace NativeHardware
noncomputable section

def localDist {p} (d : Input p) :=
  (∀ i,d.distance i i=0) ∧ (∀ i j,i≠j → 0<d.distance i j) ∧
  (∀ i j k,p.adjacent i k=true → d.distance i j ≤ 1+d.distance k j) ∧
  (∀ i j,i≠j → ∃ k,p.adjacent i k=true ∧ d.distance i j=1+d.distance k j)

theorem shortest {p} (d : Input p) : localDist d ↔
    ∀ i j, walk p (d.distance i j) i j ∧ ∀ n, walk p n i j → d.distance i j ≤ n := by
  constructor
  · rintro ⟨diag,_,bound,step⟩
    have feasible (n : ℕ) : ∀ i j, d.distance i j=n → walk p n i j := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro i j e
        by_cases same : i=j
        · subst j; rw [diag] at e; subst n; rfl
        · obtain ⟨k,hk,dist⟩:=step _ _ same
          have rec:=ih (d.distance k j) (by omega) k j rfl
          rw [←e,dist,Nat.add_comm]
          exact ⟨k,hk,rec⟩
    have minimal (n : ℕ) : ∀ i j,walk p n i j → d.distance i j≤n := by
      induction n with
      | zero => intro i j h; change i=j at h; subst j; simp [diag]
      | succ n ih =>
        rintro i j ⟨k,edge,tail⟩
        have l:=ih _ _ tail
        have u:=bound i j k edge
        omega
    exact fun i j=>⟨feasible _ i j rfl, fun n=>minimal n i j⟩
  · intro h
    have diag (i : V p) : d.distance i i=0 := Nat.eq_zero_of_le_zero ((h i i).2 0 rfl)
    have pos (i j : V p) (ne : i≠j) : 0<d.distance i j := by
      by_contra! no
      have wz:=(h i j).1
      rw [Nat.eq_zero_of_le_zero no] at wz
      exact ne wz
    have bound (i j k : V p) (a : p.adjacent i k=true) : d.distance i j ≤ 1+d.distance k j := by
      rw [Nat.add_comm]
      exact (h i j).2 _ ⟨k,a,(h k j).1⟩
    refine ⟨diag,pos,bound,?_⟩
    intro i j ij
    generalize e : d.distance i j = n
    cases n with
    | zero => have:=pos i j ij; omega
    | succ n =>
      have path:=(h i j).1
      rw [e] at path
      obtain ⟨k,a,tail⟩:=path
      have b:=bound i j k a
      have c:=(h k j).2 n tail
      exact ⟨k,a,by omega⟩

abbrev incident {p} (t : T p) (q : Q p) : Q p ⊕ Q p → Bool :=
  Sum.elim (p.gateAt t q) (fun z=>p.gateAt t z q)
def counts {p} (t : T p) (q : Q p) : Nat :=
  ∑ j, ((if p.gateAt t q j then 1 else 0)+(if p.gateAt t j q then 1 else 0))
theorem countRole {p} (t : T p) (q : Q p) : counts t q ≤ 1 ↔
    ∀ a b, incident t q a=true → incident t q b=true → a=b := by
  classical
  let s:=Finset.univ.filter (fun z=>incident t q z=true)
  have hc : s.card=counts t q := by
    unfold counts
    rw [Finset.sum_add_distrib]
    dsimp only [s]
    rw [Finset.card_filter,Fintype.sum_sum_type]
    rfl
  rw [←hc,Finset.card_le_one]
  constructor
  · intro h a b ha hb
    exact h a (by simpa [s] using ha) b (by simpa [s] using hb)
  · intro h a ha b hb
    exact h a b (by simpa [s] using ha) (by simpa [s] using hb)

def distinctGates {p} (t : T p) : Prop := ∀ a b : Gate p t, a≠b →
  a.val.1≠b.val.1 ∧ a.val.1≠b.val.2 ∧ a.val.2≠b.val.1 ∧ a.val.2≠b.val.2

theorem gateCounts {p} (t : T p)
    (noLoop : ∀ g : Gate p t, g.val.1 ≠ g.val.2) :
    (∀ q,counts t q≤1) ↔ distinctGates t := by
  constructor
  · intro h a b ne
    have line (q : Q p) := (countRole t q).mp (h q)
    refine ⟨?_,?_,?_,?_⟩
    · intro eq
      have e:=line a.val.1 (.inl a.val.2) (.inl b.val.2) a.property (eq ▸ b.property)
      exact ne (Subtype.ext (Prod.ext eq (Sum.inl.inj e)))
    · intro eq
      have e:=line a.val.1 (.inl a.val.2) (.inr b.val.1) a.property (eq ▸ b.property)
      cases e
    · intro eq
      have e:=line a.val.2 (.inr a.val.1) (.inl b.val.2) a.property (eq ▸ b.property)
      cases e
    · intro eq
      have e:=line a.val.2 (.inr a.val.1) (.inr b.val.1) a.property (eq ▸ b.property)
      exact ne (Subtype.ext (Prod.ext (Sum.inr.inj e) eq))
  · intro dis q
    apply (countRole t q).mpr
    intro a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        intro hi hj
        by_contra! ne
        have h:=dis ⟨(q,i),hi⟩ ⟨(q,j),hj⟩ (by intro e; exact ne (congrArg (fun z : Gate p t=>Sum.inl z.val.2) e))
        exact h.1 rfl
      | inr j =>
        intro hi hj
        have ne : (⟨(q,i),hi⟩:Gate p t) ≠ ⟨(j,q),hj⟩ := by
          intro e
          exact noLoop ⟨(q,i),hi⟩ (congrArg (fun z : Gate p t=>z.val.2) e).symm
        exact False.elim ((dis _ _ ne).2.1 rfl)
    | inr i =>
      cases b with
      | inl j =>
        intro hi hj
        have ne : (⟨(i,q),hi⟩:Gate p t) ≠ ⟨(q,j),hj⟩ := by
          intro e
          exact noLoop ⟨(i,q),hi⟩ (congrArg (fun z : Gate p t=>z.val.1) e)
        exact False.elim ((dis _ _ ne).2.2.1 rfl)
      | inr j =>
        intro hi hj
        by_contra! ne
        have h:=dis ⟨(i,q),hi⟩ ⟨(j,q),hj⟩ (by intro e; exact ne (congrArg (fun z : Gate p t=>Sum.inr z.val.1) e))
        exact h.2.2.2 rfl

def nativeAccept {p} (d : Input p) : Prop :=
  p.logical ≤ p.physical ∧ (∀ i j,p.adjacent i j=true → p.adjacent j i=true) ∧
  localDist d ∧ (∀ t (g : Gate p t),g.val.1≠g.val.2) ∧ (∀ (t : T p) (q : Q p),counts (p:=p) t q≤1) ∧
  0≤d.weight ∧ d.weight≤1 ∧ (∀ i,0≤d.singleNoise i) ∧ (∀ e,0≤d.gateNoise e ∧ ∀ v,0≤d.measuredRatio e v)

theorem acceptIff {p} (d : Input p) : (model p).accepts d ↔ nativeAccept d := by
  constructor
  · rintro ⟨dim,sym,path,no,dis,rs⟩
    exact ⟨dim,fun i j hi=>(sym i j) ▸ hi,(shortest d).mpr path,no,fun t=>(gateCounts t (no t)).mpr (dis t),rs⟩
  · rintro ⟨dim,sym,loc,no,ns,rs⟩
    refine ⟨dim,?_,(shortest d).mp loc,no,fun t=>(gateCounts t (no t)).mp (ns t),rs⟩
    intro i j
    cases a : p.adjacent i j <;> cases b : p.adjacent j i
    · rfl
    · have cl:=sym j i b; rw [a] at cl; contradiction
    · have cl:=sym i j a; rw [b] at cl; contradiction
    · rfl

theorem compressedSum {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    (∑ x : {i // p i}, f x.val) = ∑ i : α, if p i then f i else 0 := by
  classical
  calc _ = ∑ i ∈ Finset.univ.filter p,f i := by symm; apply Finset.sum_subtype; simp
       _ = _ := Finset.sum_filter _ _

theorem paddedBits {α : Type} (p : α → Prop) [DecidablePred p] (f : α → Bool)
    (h : ∀ i, ¬p i → f i=false) (i : α) : (if p i then f i else false)=f i := by
  by_cases b:p i <;> simp [b,h]

theorem transitionSum {n : ℕ} (f : Fin (n+1) → ℝ) (last : f (Fin.last n)=0) :
    (∑ i,f i)=∑ i : Fin n,f i.castSucc := by rw [Fin.sum_univ_castSucc,last,add_zero]

theorem consecutive {n : ℕ} (i j : Fin (n+1)) :
    j.val=i.val+1 ↔ ∃ k : Fin n,i=k.castSucc ∧ j=k.succ := by
  constructor
  · intro h
    exact ⟨⟨i.val,by omega⟩,Fin.ext rfl,Fin.ext h⟩
  · rintro ⟨k,rfl,rfl⟩; rfl

theorem binaryRoundTrip (z : ℝ) (h : z=0 ∨ z=1) : bit (decide (z=1)) = z := by
  rcases h with rfl|rfl <;> norm_num [bit]

theorem xtalk (r e : ℝ) : 0-min 0 (0-(r-1)*e)=max 0 ((r-1)*e) := by
  by_cases h:0≤(r-1)*e
  · rw [max_eq_right h,min_eq_right (by linarith)]; ring
  · rw [max_eq_left (le_of_not_ge h),min_eq_left (by linarith)]; ring

def movedCost {p} (d : Input p) (x : Plan p) : ℝ :=
  ∑ t,∑ q,∑ i,∑ j,(d.distance i j:ℝ)*bit (x.moved t q i j)
def noiseCost {p} (d : Input p) (x : Plan p) : ℝ :=
  (∑ t,∑ q,∑ i,d.singleNoise i*bit (x.placed t q i)) +
  ((∑ t,∑ g,∑ e,d.gateNoise e*bit (x.execute t g e)) +
    ∑ t,∑ g,∑ e : Edge p,∑ v : Spectator e,∑ q,
      (0-min 0 (0-(d.measuredRatio e v-1)*d.singleNoise v.val))*bit (x.exposed t g e v q))

def rows {p} (x : Plan p) : Prop :=
  (∀ t q i, (∑ j,bit (x.moved t q i j))=bit (x.placed t.castSucc q i) ∧
    (∑ j,bit (x.moved t q j i))=bit (x.placed t.succ q i)) ∧
  (∀ t q, (∑ i,bit (x.placed t q i))=1) ∧ (∀ t i, (∑ q,bit (x.placed t q i))≤1) ∧
  (∀ t g, (∑ e,bit (x.execute t g e))=1) ∧
  (∀ t i, (∑ q,bit (x.placed t q i))=∑ q,bit (x.placed 0 q i)) ∧
  (∀ t (g : Gate p t) i,
    (∑ e : Edge p,if e.val.1=i then bit (x.execute t g e) else 0)=bit (x.placed t g.val.1 i) ∧
    (∑ e : Edge p,if e.val.2=i then bit (x.execute t g e) else 0)=bit (x.placed t g.val.2 i)) ∧
  (∀ t g e v q,bit (x.exposed t g e v q)≤bit (x.placed t q v.val) ∧
    bit (x.exposed t g e v q)≤bit (x.execute t g e) ∧
    bit (x.placed t q v.val)+bit (x.execute t g e)-1≤bit (x.exposed t g e v q))

theorem rowsIff {p} (d : Input p) (x : Plan p) : rows x ↔ (model p).feasible d x := by
  constructor <;> rintro ⟨h,rest⟩ <;> exact ⟨fun t q i=>⟨(h t q i).1.symm,(h t q i).2.symm⟩,rest⟩

def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>Plan p × ℝ × ℝ
  accepts := nativeAccept
  feasible := fun d x=>rows x.1 ∧ x.2.1=movedCost d x.1 ∧ x.2.2=noiseCost d x.1
  observe := fun _ x=>x.1
  value := fun d x=>(1-d.weight)*x.2.1+d.weight*x.2.2
  sense := .min

theorem cost {p} (d : Input p) (x : Plan p) :
    (1-d.weight)*movedCost d x+d.weight*noiseCost d x=(model p).value d x := by
  simp only [model,movedCost,noiseCost,xtalk,add_assoc]

theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p)
    (fun d x=>(x,movedCost d x,noiseCost d x)) (fun _ x=>x.1) rfl acceptIff
  · intro d _ x hx
    exact ⟨⟨(rowsIff d x).mpr hx,rfl,rfl⟩,rfl,cost d x⟩
  · rintro d _ ⟨x,m,n⟩ ⟨hx,hm,hn⟩
    change m=movedCost d x at hm
    change n=noiseCost d x at hn
    subst m; subst n
    exact ⟨(rowsIff d x).mp hx,rfl,(cost d x).symm⟩

#print axioms wholeCertificate
#print axioms shortest
#print axioms gateCounts
#print axioms paddedBits
#print axioms compressedSum
#print axioms transitionSum
#print axioms consecutive
#print axioms binaryRoundTrip

end
end NativeHardware
