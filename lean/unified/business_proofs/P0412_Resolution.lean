import Business

noncomputable section
open Classical WholeReference Metro
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 7600000
set_option maxRecDepth 9000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace Resolution0412
variable {p : Parameter} (d : Input p) (x : Plan p) (w : W p)

-- The station-to-station recurrence does not by itself check the headcount
-- after alighting and before boarding when multiple visits share a time.
-- N is the cumulative number boarded minus the cumulative number alighted.
def capacityAtEvents : Prop :=
  ∀ s l k t (z : Fin 5), evt d x t →
    0 ≤ N d x s l k t z.val ∧ N d x s l k t z.val ≤ d.cap l

-- After the final event the load is zero purely by telescoping, even
-- without any chronological separation between visits.
theorem emptyAtEnd (hd : valid d) (hp : passengerFlow d x) (s : Sc p)
    (l : Line p) (k : Train l) (t : ℝ) (hf : lastT d x t) :
    N d x s l k t 4 = 0 := by
  by_cases e : k.val < x.count l
  · let a : Visit l := ⟨p.visits l - 1, by have := (hd.2.2.2.2.1 l).1; omega⟩
    have endp : a.val + 1 = p.visits l := Nat.sub_add_cancel (hd.2.2.2.2.1 l).1
    have hh := fun i => Eq.mp (if_pos e) (hp.1 s l k i)
    let g := fun i => (x.board s l k i : ℝ) - x.alight s l k i
    have law (i : Visit l) : g i = (x.load s l k i : ℝ) - prev (x.load s l k) i := by
      have h : (x.load s l k i : ℝ) + x.alight s l k i =
          prior x s l k i + x.board s l k i := by
        rw [priorCast]
        exact_mod_cast (hh i).2.2.1
      unfold prior at h
      dsimp only [g]
      linarith
    have total : N d x s l k t 4 = prev (x.load s l k) a + g a := by
      rw [← telesc (x.load s l k) g law a]
      have expand : g a = ∑ i : Visit l, if i = a then g i else 0 := by simp
      rw [expand, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have seenA : atT t 4 (A d x l i k) 0 :=
        (Metro.compare _ _ _ _ (by decide)).mpr (hf _ (Or.inr (Or.inl ⟨l,i,k,e,Or.inl rfl⟩)))
      have seenB : atT t 4 (B d x l i k) 3 :=
        (Metro.compare _ _ _ _ (by decide)).mpr (hf _ (Or.inr (Or.inl ⟨l,i,k,e,Or.inr rfl⟩)))
      rw [if_pos seenB,if_pos seenA]
      by_cases hi : i = a
      · subst i; simp [g]
      · have lt : i.val < a.val := by
          have ne : i.val ≠ a.val := fun q => hi (Fin.ext q)
          omega
        simp [g,hi,lt]
    rw [total,law a,(hh a).2.2.2.2.1 endp,Nat.cast_zero]
    ring
  · apply Finset.sum_eq_zero
    intro i _
    have r := Eq.mp (if_neg e) (hp.1 s l k i)
    simp [r.1,r.2.1]

-- Adapt the station-flow construction to use the explicit, event-indexed
-- train bounds. All timing ties and all transfer walks are retained.
theorem forwardEvents (hd : valid d) (bounds : capacityAtEvents d x) (ht : timetable d x) (hp : passengerFlow d x)
  (hw : isW d x w) (f : ℝ) (ef : evt d x f) (hf : lastT d x f) : rules d x w f := by
  have ho := pad d x hp
  have inactive (l : Line p) (k : Train l) (e : ¬k.val<x.count l) : x.depart l k=0 :=
    Eq.mp (if_neg e) (ht.2 l k)
  have used (l : Line p) (a : Train l) (u : Tick p) (e : x.depart l a=u.val+1) : a.val<x.count l := by
    by_contra h;have := inactive l a h;omega
  have hh := fun s l (k : Train l) i (e : k.val<x.count l) => Eq.mp (if_pos e) (hp.1 s l k i)
  refine ⟨fun l => ⟨ht.1 l,(ht.1 l).2.trans (hd.2.2.2.2.1 l).2.2.1⟩,
    ?_,?_,?_,?_,?_,?_,hw,?_,?_,⟨ef,hf⟩,?_,?_,bounds,
    fun s t z _ => ⟨(mv d x w s t z.val).1,nnout d x w hd hw s t z.val,balance d x w hw ho s t z.val⟩,?_,
    fun s => Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun i _ => late d x w hd ht hf ho s l i))⟩
  · intro l k;split
    · rename_i e;exact ⟨(active d x ht l e).1,(active d x ht l e).2.1⟩
    · exact inactive l k (by assumption)
  · intro l k e
    have t := active d x ht l e
    have a := (hd.2.2.2.2.1 l).2.2.2.1
    rw [max_eq_right (by exact_mod_cast (show 1≤d.lowGap l from a))]
    by_cases z : k.val=0
    · rw [prevZero _ z,sub_zero]
      exact ⟨by exact_mod_cast (t.2.2.1 z).1,by exact_mod_cast (t.2.2.1 z).2⟩
    · obtain ⟨b,eb⟩ := next z
      rw [prevEq _ eb,ge_iff_le,le_sub_iff_add_le,sub_le_iff_le_add,add_comm (d.lowGap l:ℝ),add_comm (d.highGap l:ℝ)]
      exact_mod_cast t.2.2.2 b eb
  · intro l;constructor
    · intro u
      apply unique;intro a b ha hb;exact inj d x hd ht l a b (used l a u ha) (used l b u hb) (ha.trans hb.symm)
    · intro k;split
      · rename_i e
        have h := active d x ht l e
        let a : Tick p := ⟨x.depart l k-1,by omega⟩
        have eq : x.depart l k=a.val+1 := (Nat.sub_add_cancel h.1).symm
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),if_pos eq]
        intro b _ ne;exact if_neg fun r => ne (Fin.ext (by omega))
      · rename_i e;simp [inactive l k e]
  · intro l i m j t _
    apply unique;intro a b ha hb
    apply inj d x hd ht l a b ha.1 hb.1
    have eq := ha.2.trans hb.2.symm
    unfold R A B at eq
    exact_mod_cast (show (x.depart l a:ℝ)=x.depart l b by linarith)
  · intro s l k i e
    obtain ⟨a,b,c⟩ := ho s l k i e
    refine ⟨by simp [a,b,c],fun m j => ?_⟩
    simpa [e] using hw s l i k m j
  · intro s l k i e
    have r := hh s l k i e
    have z := hd.2.2.2.2.2.1 s l i
    rw [priorCast]
    have a := (ceil _ _ (mul_nonneg z.1 (Nat.cast_nonneg _))).mp r.1
    exact ⟨a.1,a.2,by exact_mod_cast r.2.1⟩
  · intro s l k i e
    have r := hh s l k i e
    have u := congrArg (Nat.cast : Nat → ℝ) r.2.2.1
    rw [Nat.cast_add,Nat.cast_add] at u
    rw [priorCast]
    exact ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) (x.board s l k i)],by exact_mod_cast r.2.2.2.1⟩
  · intro s l k i endp
    by_cases e : k.val<x.count l
    · have r := hh s l k i e
      have a := r.1
      rw [((hd.2.2.2.2.2.1 s l i).2.2 endp).1,one_mul,Nat.ceil_natCast] at a
      have b := r.2.2.1
      have c := r.2.2.2.2.1 endp
      exact_mod_cast (show x.board s l k i+x.load s l k i=0 by omega)
    · simp [(ho s l k i e).1,(ho s l k i e).2.2]
  · intro s l i t z _
    apply nonneg
    intro k _
    rw [show B d x l i k=(boardAt d x l k i:ℝ) by simp [B,boardAt]]
    exact (qlater d x w hd hw s l i _).mpr (hp.2 s l i _)
  · intro s l i k e
    exact (qboard d x w hd hw s l k i).mpr (hh s l k i e).2.2.2.2.2
  · rintro s t z ⟨rfl,ez⟩
    rw [(mv d x w s t z.val).2 hf ez,zero_add,ez]
    exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => emptyAtEnd d x hd hp s l k t hf

def statement (p : Parameter) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { model p with
    accepts := fun d => valid d ∧ 0 < p.lines
    feasible := fun d x => (model p).feasible d x ∧ capacityAtEvents d x }

theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (statement p) (_root_.submitted p) := by
  apply PlanGraph.Strict.allFeasible_iff.mpr
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    obtain ⟨f,e,a⟩ := maxTime d x hd.1 hd.2
    have u := assigned d x hd.1
    exact ⟨(x,assign d x,f),(bind d x _ f).mpr
      (forwardEvents d x _ hd.1 h.2 h.1.1 h.1.2 u f e a),rfl,
      bill d x _ hd.1 u a (pad d x h.1.2)⟩
  · rintro d hd ⟨x,w,f⟩ h
    have r := (bind d x w f).mp h
    have a := back d x w hd.1 f r
    have u := r.2.2.2.2.2.2.2.1
    have b := r.2.2.2.2.2.2.2.2.2.2.1.2
    have safe : capacityAtEvents d x := r.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨x,⟨a,safe⟩,rfl,(bill d x w hd.1 u b (pad d x a.2)).symm⟩

-- At the tied epoch, Domain37.ride would have minus one passenger on
-- the train during the alighting phase. It violates the source constraint.
open Domain37 in
theorem tiedRideInvalid : ¬ (statement railP).feasible instance412 ride := by
  intro h
  have event : evt instance412 ride 1 := by
    refine Or.inl ⟨0,0,0,?_⟩
    norm_num [D,instance412]
  have bad := (h.2 0 0 0 1 0 event).1
  norm_num [N,atT,A,B,instance412,ride,Visit,Fin.sum_univ_succ] at bad
  have z : (Finset.univ.filter (fun i : Fin 2 => i.val = 1)).card = 1 := by decide
  rw [z] at bad
  norm_num at bad

end Resolution0412
end
#print axioms Resolution0412.emptyAtEnd
#print axioms Resolution0412.allPairs
#print axioms Resolution0412.tiedRideInvalid
