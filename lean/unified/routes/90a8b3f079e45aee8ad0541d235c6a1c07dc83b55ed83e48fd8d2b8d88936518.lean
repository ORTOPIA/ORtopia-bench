import Proof
-- status: graph
-- scope: 空航按逐次编号双射，全部时刻、站点容量和跨集割，固定原始提交与原始目标。
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Flights Finset Classical
attribute [local instance] Classical.propDecidable
variable {p : Parameter}
abbrev L (p : Parameter) := Task p ⊕ (V p × V p × ℕ)
abbrev Entry (p : Parameter) := L p × ℝ
abbrev Legs (p : Parameter) := Drone p → List (Entry p)
abbrev Arc (p : Parameter) := {a : V p × V p // a.1 ≠ a.2}
abbrev X (p : Parameter) := (Arc p → ℕ) × Legs p
def mat (x : X p) : Plan p := fun i j => if h : i ≠ j then x.1 ⟨(i,j),h⟩ else 0
def legit (m : Plan p) : L p → Prop :=
  Sum.elim (fun _ => True) (fun t => t.1 ≠ t.2.1 ∧ t.2.2 ≥ 1 ∧ t.2.2 ≤ m t.1 t.2.1)
def strip : L p → Kind p := Sum.elim Sum.inl (fun t => .inr (t.1,t.2.1))
def label {m : Plan p} (t : Tag m) : L p :=
  match t with
  | ⟨.inl h,_⟩ => .inl h
  | ⟨.inr (i,j),u⟩ => .inr (i,j,u.val+1)
theorem label_ok {m : Plan p} (diag : ∀ v,m v v=0) (t : Tag m) :
  legit m (label t) ∧ strip (label t) = t.1 := by
  rcases t with ⟨h|⟨i,j⟩,u⟩
  · exact ⟨trivial,rfl⟩
  · have b : u.val < m i j := u.isLt
    refine ⟨⟨?_,Nat.succ_pos _,b⟩,rfl⟩
    change i ≠ j
    rintro rfl
    rw [diag] at b
    omega
theorem label_surj {m : Plan p} (a : L p) (ha : legit m a) :
  ∃ t : Tag m, label t = a := by
  rcases a with h|⟨i,j,n⟩
  · exact ⟨⟨.inl h,(0 : Fin 1)⟩,rfl⟩
  · change i≠j ∧ n≥1 ∧ n≤m i j at ha
    cases n with
    | zero => omega
    | succ n => exact ⟨⟨.inr (i,j),⟨n,ha.2.2⟩⟩,rfl⟩
theorem label_inj {m : Plan p} : Function.Injective (@label p m) := by
  rintro ⟨h|⟨i,j⟩,n⟩ ⟨h'|⟨i',j'⟩,n'⟩ e <;> simp only [label,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Nat.succ.injEq] at e
  · subst h'; exact congrArg (fun b : Fin 1 => (⟨.inl h,b⟩:Tag m)) (@Subsingleton.elim (Fin 1) _ n n')
  · rcases e with ⟨rfl,rfl,h⟩
    rw [Fin.ext h]
def coding (z : Raw p) (f : Pos z → L p) :=
  (∀ r, legit z.empty (f r) ∧ strip (f r) = mark z r) ∧
  (∀ a, legit z.empty a → (∑ r, if f r=a then (1:ℕ) else 0)=1)
theorem numberedCoding (z : Raw p) (diag : ∀ v,z.empty v v=0) :
  numbered z ↔ ∃ f,coding z f := by
  constructor
  · rintro ⟨e,b⟩
    refine ⟨fun r => label (e r),fun r => ⟨(label_ok diag _).1,(label_ok diag _).2.trans (b r)⟩,?_⟩
    intro a ha
    obtain ⟨t,rfl⟩ := label_surj _ ha
    rw [← e.apply_symm_apply t]
    simp only [label_inj.eq_iff,e.injective.eq_iff]
    simp
  · rintro ⟨f,h,g⟩
    choose e he using fun r => label_surj _ (h r).1
    have card (t : Tag z.empty) : (univ.filter (fun r => e r=t)).card = 1 := by
      have m := g (label t) (label_ok diag _).1
      simp only [← he,label_inj.eq_iff] at m
      simpa using m
    have one (t : Tag z.empty) : ∃! r,e r=t := by
      obtain ⟨r,u⟩ := card_eq_one.mp (card t)
      have k (j : Pos z) : e j=t ↔ j=r := by
        rw [← mem_singleton (a:=r) (b:=j),← u];simp
      exact ⟨r,(k r).mpr rfl,fun j b => (k j).mp b⟩
    have eq : Function.Bijective e :=
      ⟨fun i j hij => (one _).unique hij rfl,fun t => (one t).exists⟩
    refine ⟨Equiv.ofBijective e eq,fun r => ?_⟩
    change (e r).1=_
    rw [← (label_ok diag _).2,he]
    exact (h r).2
def fromE (d : Input p) (a : Entry p) : Flight p :=
  ⟨Sum.elim some (fun _ => none) a.1,src d (strip a.1),dst d (strip a.1),a.2⟩
theorem keyE (d : Input p) (a : Entry p) : key (fromE d a) = strip a.1 := by
  rcases a with ⟨h|⟨i,j,n⟩,t⟩ <;> rfl
theorem recover (d : Input p) (e : Flight p) (h : ready d e) (a : L p) (ha : strip a=key e) :
  fromE d (a,e.ready) = e := by
  rcases e with ⟨b,i,j,t⟩
  rcases a with v|⟨u,w,n⟩ <;> cases b <;> simp [strip,key] at ha
  · subst v
    cases h.2.1; cases h.2.2.1; rfl
  · rcases ha with ⟨rfl,rfl⟩;rfl
variable {z : Raw p} {x : X p} {d : Input p}
def same (d : Input p) (z : Raw p) (x : X p) (f : Pos z → L p) :=
  mat x=z.empty ∧ ∀ k, x.2 k = List.ofFn (fun i : Fin (z.schedule k).length => (f ⟨k,i⟩,(z.schedule k).get i |>.ready))
def toX (z : Raw p) (f : Pos z → L p) : X p := ⟨fun a => z.empty a.1.1 a.1.2,fun k =>
    List.ofFn fun i : Fin (z.schedule k).length => (f ⟨k,i⟩,((z.schedule k).get i).ready)⟩
theorem toGood (diag : ∀ v,z.empty v v=0) (f : Pos z → L p) : same d z (toX z f) f := by
  refine ⟨?_,fun _ => rfl⟩
  funext i j
  by_cases eq : i=j
  · subst j;simp [mat,diag]
  · simp [mat,eq,toX]
def toZ (d : Input p) (x : X p) : Raw p := ⟨mat x, fun k => (x.2 k).map (fromE d)⟩
def toL (d : Input p) (x : X p) (r : Pos (toZ d x)) : L p :=
  ((x.2 r.1).get (Fin.cast (List.length_map _ (fromE d)) r.2)).1
theorem toEntry (d : Input p) (x : X p) (k : Drone p) (i : Fin ((x.2 k).map (fromE d)).length) :
  (toL d x ⟨k,i⟩,(((x.2 k).map (fromE d)).get i).ready) =
    (x.2 k).get (Fin.cast (List.length_map _ (fromE d)) i) := by
  rw [List.get_map]
  rfl
theorem fromGood (d : Input p) (x : X p) : same d (toZ d x) x (toL d x) := by
  refine ⟨rfl,fun k => ?_⟩
  simp only [toZ,toEntry]
  apply List.ext_get (by simp)
  intro i h1 h2; rw [List.get_ofFn];rfl
theorem fromMatch (d : Input p) (x : X p) (r : Pos (toZ d x)) :
  fromE d (toL d x r,(leg (toZ d x) r).ready)=leg (toZ d x) r := by
  rcases r with ⟨k,i⟩
  simp only [leg,toZ,List.get_map]
  rfl


def zeros (m : Plan p) : Raw p := ⟨m,fun _ => []⟩
def startD (d : Input p) : L p → V p := Sum.elim d.origin Prod.fst
def endD (d : Input p) : L p → V p := Sum.elim d.destination (fun v => v.2.1)
def handD (d : Input p) : L p → ℝ := Sum.elim (fun _ => d.loadTime) (fun _ => 0)
def leaveD (d : Input p) (a : Entry p) := a.2 + handD d a.1
def landD (d : Input p) (a : Entry p) := leaveD d a + 1000*d.distance (startD d a.1) (endD d a.1) / d.speed
def availD (d : Input p) (a : Entry p) := landD d a + handD d a.1
def floorD (d : Input p) : L p → ℝ := Sum.elim d.release (fun _ => 0)
def whereD (d : Input p) (a : Entry p) (v : V p) (t : ℝ) : ℤ :=
  (((if endD d a.1 = v ∧ landD d a ≤ t then 1 else 0):ℕ):ℤ) -
   ((if startD d a.1 = v ∧ leaveD d a ≤ t then 1 else 0):ℕ)
def totalD (d : Input p) (x : X p) (v : V p) (t : ℝ) : ℤ :=
  (d.initial v:ℤ) + ∑ k,∑ i : Fin (x.2 k).length,whereD d ((x.2 k).get i) v t
def numD (x : X p) (a : L p) : ℕ :=
  ∑ k, ∑ i : Fin (x.2 k).length, if ((x.2 k).get i).1 = a then 1 else 0
def startOK (d : Input p) (k : Drone p) (s : List (Entry p)) :=
  ∀ i : Fin s.length, i.val=0 → startD d (s.get i).1=d.home k ∧ (s.get i).2≥0
def followOK (d : Input p) (s : List (Entry p)) :=
  ∀ i j : Fin s.length, j.val=i.val+1 →
  endD d (s.get i).1=startD d (s.get j).1 ∧ availD d (s.get i) ≤ (s.get j).2
def releaseOK (d : Input p) (s : List (Entry p)) :=
  ∀ i : Fin s.length,(s.get i).2 ≥ max 0 (floorD d (s.get i).1)
def limits (m : Plan p) (s : List (Entry p)) :=
  ∀ i : Fin s.length,legit m (s.get i).1
def live (d : Input p) (x : X p) :=
  (∀ k,limits (mat x) (x.2 k)) ∧
  ((∀ h,numD x (.inl h)=1) ∧ (∀ i j n,legit (mat x) (.inr (i,j,n)) → numD x (.inr (i,j,n))=1)) ∧
  (∀ k,startOK d k (x.2 k)) ∧
  (∀ k,followOK d (x.2 k)) ∧
  (∀ k,releaseOK d (x.2 k)) ∧
  (∀ v t, t≥0 → 0≤totalD d x v t ∧ totalD d x v t ≤ d.capacity v) ∧
  (∀ v, (d.initial v:ℤ) -d.capacity v ≤ net d (zeros (mat x)) v ∧
         net d (zeros (mat x)) v ≤ d.initial v ∧ ∃ T : ℝ,∀ t,t≥T →
         totalD d x v t = (d.initial v:ℤ) - net d (zeros (mat x)) v) ∧
  (∀ W : Finset (V p), (W.card>0 ∧ (∑ i, if i∈W then d.initial i else 0)=0 ∧
    (∃ h,d.origin h∈W ∨ d.destination h∈W) ∧
    (∀ h,d.origin h∈W ↔ d.destination h∈W)) → cross (zeros (mat x)) W≥1)
theorem exactRaw (d : Input p) (x : X p) : (submitted p).feasible d x ↔ live d x := by rfl
theorem ofs {n : ℕ} (f : Fin n → Entry p) (P : ℕ → Entry p → Prop) :
  (∀ i : Fin (List.ofFn f).length, P i.val ((List.ofFn f).get i)) ↔ ∀ i,P i.val (f i) := by
  apply Equiv.forall_congr (finCongr (List.length_ofFn f));intro i
  simp only [List.get_ofFn];rfl
theorem ofsum {α : Type} [AddCommMonoid α] {n : ℕ} (f : Fin n → Entry p) (P : Entry p → α) :
  (∑ i : Fin (List.ofFn f).length, P ((List.ofFn f).get i)) = ∑ i,P (f i) := by
  rw [← Equiv.sum_comp (finCongr (List.length_ofFn f)) (fun i => P (f i))]
  simp only [List.get_ofFn];rfl

variable {f : Pos z → L p}
def inRow (z : Raw p) (f : Pos z → L p) (k : Drone p) (i : Fin (z.schedule k).length) : Entry p :=
  (f ⟨k,i⟩,((z.schedule k).get i).ready)
def linked (d : Input p) (z : Raw p) (f : Pos z → L p) :=
  ∀ k i, fromE d (inRow z f k i) = (z.schedule k).get i
theorem counteq (h : same d z x f) (a : L p) :
  numD x a = ∑ r,if f r=a then (1:ℕ) else 0 := by
  unfold numD
  rw [← univ_sigma_univ,sum_sigma]
  apply sum_congr rfl
  intro k _
  rw [h.2 k]
  exact ofsum (inRow z f k) (fun e => if e.1=a then 1 else 0)
theorem whereEq (d : Input p) (a : Entry p) (v : V p) (t : ℝ) :
  whereD d a v t =
   (((if (fromE d a).endSite=v ∧ arrive d (fromE d a) ≤ t then 1 else 0):ℕ):ℤ) -
    ((if (fromE d a).startSite=v ∧ depart d (fromE d a) ≤ t then 1 else 0):ℕ) := by
  rcases a with ⟨a|b,t⟩ <;> rfl
theorem parkedEq (h : same d z x f) (l : linked d z f) (v : V p) (t : ℝ) :
    totalD d x v t = parked d z v t := by
  unfold totalD parked
  rw [total,total,← univ_sigma_univ,sum_sigma,sum_sigma]
  simp only [Nat.cast_sum,add_sub_assoc,← sum_sub_distrib]
  apply congrArg ((d.initial v:ℤ)+·)
  apply sum_congr rfl; intro k _
  rw [h.2 k]
  refine Eq.trans (ofsum (inRow z f k) (fun e => whereD d e v t)) ?_
  apply sum_congr rfl;intro i _
  rw [whereEq,l]
  unfold leg;split_ifs <;> rfl
theorem legOK (h : same d z x f) :
    (∀ k,limits (mat x) (x.2 k)) ↔ ∀ r,legit z.empty (f r) := by
  rw [h.1]
  simp only [h.2,Sigma.forall]
  exact forall_congr' fun k => ofs (inRow z f k) (fun _ e => legit z.empty e.1)
theorem matchEnds (d : Input p) (a : Entry p) :
  (fromE d a).startSite=startD d a.1 ∧ (fromE d a).endSite=endD d a.1 ∧
  after d (fromE d a) = availD d a := by
  rcases a with ⟨a|b,t⟩ <;> exact ⟨rfl,rfl,rfl⟩
theorem readyEq (d : Input p) (m : Plan p) (a : Entry p) (ha : legit m a.1) :
  ready d (fromE d a) ↔ a.2 ≥ max 0 (floorD d a.1) := by
  rcases a with ⟨a|⟨i,j,n⟩,t⟩
  · simp [ready,fromE,src,dst,strip,floorD,max_le_iff]
  · have h : i≠j := ha.1
    simp [ready,fromE,src,dst,strip,floorD,max_le_iff,h]
theorem rowsEq (h : same d z x f) (l : linked d z f) (u : ∀ r,legit z.empty (f r)) :
  ((∀ k,startOK d k (x.2 k)) ∧ (∀ k,followOK d (x.2 k)) ∧ (∀ k,releaseOK d (x.2 k))) ↔
    planned d z := by
  rw [← forall_and,← forall_and]
  apply forall_congr';intro k
  rw [h.2 k]
  have start (i : Fin (z.schedule k).length) :
      ((z.schedule k).get i).startSite = startD d (f ⟨k,i⟩) := by
    exact (congrArg Flight.startSite (l k i).symm).trans (matchEnds _ _).1
  have stop (i : Fin (z.schedule k).length) :
      ((z.schedule k).get i).endSite = endD d (f ⟨k,i⟩) :=
    (congrArg Flight.endSite (l k i).symm).trans (matchEnds _ _).2.1
  have arrival (i : Fin (z.schedule k).length) :
      after d ((z.schedule k).get i) = availD d (inRow z f k i) :=
    (congrArg (after d) (l k i).symm).trans (matchEnds _ _).2.2
  have a : startOK d k (List.ofFn (inRow z f k)) ↔
      ∀ i : Fin (z.schedule k).length,i.val=0 → ((z.schedule k).get i).startSite=d.home k ∧
                 0 ≤ ((z.schedule k).get i).ready := by
    simp only [start]
    exact ofs (inRow z f k) (fun j e => j=0 → startD d e.1=d.home k ∧ 0 ≤ e.2)
  have b : followOK d (List.ofFn (inRow z f k)) ↔
      ∀ i j : Fin (z.schedule k).length,j.val=i.val+1 →
        ((z.schedule k).get j).startSite=((z.schedule k).get i).endSite ∧
        after d ((z.schedule k).get i) ≤ ((z.schedule k).get j).ready := by
    unfold followOK
    apply Equiv.forall_congr (finCongr (List.length_ofFn _));intro i
    apply Equiv.forall_congr (finCongr (List.length_ofFn _));intro j
    simp only [List.get_ofFn,start,stop,arrival]
    exact ⟨fun p h => ⟨(p h).1.symm,(p h).2⟩,fun p h => ⟨(p h).1.symm,(p h).2⟩⟩
  have c : releaseOK d (List.ofFn (inRow z f k)) ↔ ∀ i,ready d ((z.schedule k).get i) := by
    refine Iff.trans (ofs (inRow z f k) (fun _ e => e.2≥max 0 (floorD d e.1))) ?_
    apply forall_congr';intro i
    exact (readyEq d _ (inRow z f k i) (u ⟨k,i⟩)).symm.trans (by rw [l])
  exact ⟨fun e => ⟨c.mp e.2.2,a.mp e.1,b.mp e.2.1⟩,
    fun e => ⟨a.mpr e.2.1,b.mpr e.2.2,c.mpr e.1⟩⟩

theorem filterEq (d : Input p) (W : Finset (V p)) :
  (∑ i,if i∈W then d.initial i else 0) = ∑ i∈W,d.initial i := by
  rw [← sum_filter]; simp
theorem liveBack (hd : (gold p).accepts d) (h : same d z x f) (l : linked d z f)
    (hx : live d x) : (gold p).feasible d z := by
  obtain ⟨a,b,c,e,g,m,n,w⟩ := hx
  have diag (v : V p) : z.empty v v = 0 := by rw [← h.1]; simp [mat]
  have u := (legOK h).mp a
  have cd : coding z f := by
    refine ⟨?_,?_⟩
    · rintro ⟨k,i⟩
      refine ⟨u _,(keyE d (inRow z f k i)).symm.trans ?_⟩
      rw [l];rfl
    · intro a ha
      rw [← counteq h]
      rw [← h.1] at ha
      rcases a with q|⟨i,j,t⟩
      · exact b.1 q
      · exact b.2 i j t ha
  obtain ⟨σ,gσ⟩ := (numberedCoding z diag).mpr ⟨f,cd⟩
  apply Flights.decode hd (x:=⟨z,σ⟩)
  refine ⟨diag,gσ,(rowsEq h l u).mp ⟨c,e,g⟩,?_,?_,?_⟩
  · intro v t ht
    rw [inventory]
    simpa only [parkedEq h l] using m v t ht
  · intro v
    have r := n v
    rw [h.1] at r
    refine ⟨r.1,r.2.1,?_⟩
    obtain ⟨T,bb⟩ := r.2.2
    refine ⟨T,fun t ht => ?_⟩
    rw [inventory]
    simpa only [parkedEq h l] using bb t ht
  · intro W hw i j k
    rw [h.1] at w
    exact w W ⟨card_pos.mpr hw,(filterEq d W).trans i,j,k⟩
theorem liveForward (it : Itinerary p) (good : valid d it) (f : Pos it.raw → L p) (cd : coding it.raw f)
    (h : same d it.raw x f) : live d x := by
  obtain ⟨a,b,c,g,m,n⟩ := good
  have l : linked d it.raw f := fun k i => recover d _ (plannedReady c ⟨k,i⟩) _ (cd.1 _).2
  have u := fun r => (cd.1 r).1
  obtain ⟨e,j,k⟩ := (rowsEq h l u).mpr c
  refine ⟨(legOK h).mpr u,?_,e,j,k,?_,?_,?_⟩
  · rw [h.1]
    simp only [counteq h]
    exact ⟨fun s => cd.2 _ trivial,fun i j t => cd.2 _⟩
  · intro v t ht
    simpa only [inventory,parkedEq h l] using g v t ht
  · intro v
    rw [h.1]
    have r := m v
    refine ⟨r.1,r.2.1,?_⟩
    obtain ⟨T,y⟩ := r.2.2
    exact ⟨T,fun t ht => by simpa only [inventory,parkedEq h l] using y t ht⟩
  · rintro W ⟨w1,w2,w3,w4⟩
    rw [h.1]
    exact n W (card_pos.mp w1) ((filterEq d W).symm.trans w2) w3 w4
theorem valueEq (d : Input p) (x : X p) :
  (submitted p).value d x = (gold p).value d (zeros (mat x)) :=
  Flights.objective (z:=zeros (mat x)) (d:=d) (fun v => by simp [zeros,mat])

theorem R14 : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd z hz
    obtain ⟨it,rfl,good⟩ := Flights.encode hd hz
    obtain ⟨f,hf⟩ := (numberedCoding it.raw good.1).mp ⟨it.route,good.2.1⟩
    let x := toX it.raw f
    have h : same d it.raw x f := toGood good.1 f
    refine ⟨x,(exactRaw d x).mpr (liveForward it good f hf h),h.1,?_⟩
    exact (valueEq d x).trans (by rw [h.1];rfl)
  · intro d hd x hx
    have h := fromGood d x
    have l : linked d (toZ d x) (toL d x) := fun k i => fromMatch d x ⟨k,i⟩
    exact ⟨_,liveBack hd h l ((exactRaw d x).mp hx),rfl,(valueEq d x).symm⟩
end
#print axioms R14
#check R14
