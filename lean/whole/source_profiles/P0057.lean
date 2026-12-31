namespace FuelDomain
open WholeReference PlanGraph FuelPieces
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {p : Parameter}

def within (d : Input p) (x : Plan p) : Prop :=
  ∀ t, d.breakMW t 0 ≤ x.output t ∧ x.output t ≤ d.breakMW t (Fin.last _)

theorem monotoneBreaks (d : Input p) (ok : (model p).accepts d) (t : T p) :
    Monotone (d.breakMW t) := by
  rintro i ⟨j,hj⟩ h
  change i.val ≤ j at h
  induction j with
  | zero =>
    rw [show i = ⟨0,hj⟩ from by apply Fin.ext; exact Nat.eq_zero_of_le_zero h]
  | succ j ih =>
    by_cases e : i.val = j+1
    · rw [show i = ⟨j+1,hj⟩ from by apply Fin.ext; exact e]
    let k : Piece t := ⟨j,by omega⟩
    exact (ih (by omega) (by omega)).trans ((ok.2 t).2 k).le

theorem covered (d : Input p) (ok : (model p).accepts d) (r : (submitted p).Raw d)
    (h : (submitted p).feasible d r) : within d r.1 := by
  dsimp only [submitted] at h
  simp only [mark,prevOn,window,prior] at h
  obtain ⟨_,_,_,_,_,_,_,_,one,box,out,_⟩ := h
  intro t
  obtain ⟨k,hk,miss⟩ := onePiece t (r.2 t).1 (one t)
  have off (i : Piece t) (ne : i ≠ k) : (r.2 t).2.1 i = 0 := by
    have a := box t i
    simp only [miss i ne,mul_zero] at a
    exact le_antisymm a.2 a.1
  have chosen := out t
  rw [Finset.sum_eq_single k (fun i _ hi => off i hi) (by simp)] at chosen
  have bounds := box t k
  simp only [hk,mul_one,←chosen] at bounds
  exact ⟨(monotoneBreaks d ok t (Fin.zero_le k.castSucc)).trans bounds.1,
      bounds.2.trans (monotoneBreaks d ok t (Fin.le_last k.succ))⟩

theorem embedCovered (d : Input p) (ok : (model p).accepts d) (t : T p)
    (x v : ℝ) (lo : 0 ≤ x) (within : d.breakMW t 0 ≤ x ∧ x ≤ d.breakMW t (Fin.last _)) (h : costGraph d t x v) :
    ∃ pick q, curve d t x v pick q ∧ ∀ i, 0 ≤ q i := by
  rcases h with ⟨k,u,lu,hu,eq,val⟩
  have lt := (ok.2 t).2 k
  have loK : d.breakMW t k.castSucc ≤ x := by
    rcases lu with zero|nn
    · rw [show k.castSucc = 0 from by apply Fin.ext; exact zero]
      exact within.1
    · nlinarith
  have hiK : x ≤ d.breakMW t k.succ := by
    rcases hu with last|le
    · rw [show k.succ = Fin.last _ from by apply Fin.ext; exact last]
      exact within.2
    · nlinarith
  let pick := fun i : Piece t => decide (i = k)
  let q := fun i : Piece t => if i = k then x else (0:ℝ)
  refine ⟨pick,q,⟨?_,?_,?_,?_⟩,?_⟩
  · simp [pick,bit]
  · intro i; by_cases e : i = k
    · simpa [e,pick,bit,q] using And.intro loK hiK
    · simp [pick,bit,q,e]
  · simp [q]
  · rw [Finset.sum_eq_single k (by intro i _ hi; simp [pick,bit,q,hi]) (by simp)]
    simp only [pick,q,bit,decide_eq_true_eq,if_true,mul_one]
    have du : (x-d.breakMW t k.castSucc)/(d.breakMW t k.succ-d.breakMW t k.castSucc) = u := by
      apply (div_eq_iff (sub_ne_zero.mpr lt.ne')).mpr
      rw [eq]
      ring
    rw [(interpolate _ _ _ _ _ lt).2,du,val]
  · intro i; simp only [q]; split
    · exact lo
    · exact le_rfl

theorem recoverCovered (d : Input p) (ok : (model p).accepts d)
    (x : Raw p) (h : (model p).feasible d x) (c : within d x.toDecision) :
    ∃ r, (submitted p).feasible d r ∧ record d r = x := by
  have all (t : T p) :
      ∃ pick q v, curve d t (x.output t) v pick q ∧ (∀ i, 0 ≤ q i) ∧
        0 ≤ v ∧ x.productionCost t = d.length * v := by
    rcases h.2 t with ⟨_,_,_,_,_,_,_,lo,vn,v,curve,eq⟩
    obtain ⟨pick,q,enc,sign⟩ := embedCovered d ok t _ _ lo (c t) curve
    rw [eq] at vn
    exact ⟨pick,q,v,enc,sign,nonneg_of_mul_nonneg_right vn ok.1,eq⟩
  choose pick q v e using all
  refine ⟨(x.toDecision,fun t => (pick t,q t,v t)),?_,?_⟩
  · dsimp only [submitted]
    simp only [mark,prevOn,window,prior]
    simp only [prevPower]
    refine ⟨fun t => ⟨(h.2 t).2.2.2.2.2.2.2.1,(e t).2.2.1⟩,fun t => (e t).2.1,
      fun t => (h.2 t).2.2.1,fun t => (h.2 t).1,fun t => (h.2 t).2.1,
      fun t => ⟨(h.2 t).2.2.2.1,(h.2 t).2.2.2.2.1⟩,
      fun t => ⟨(h.2 t).2.2.2.2.2.1,(h.2 t).2.2.2.2.2.2.1⟩,
      h.1,fun t => (e t).1.1,fun t => (e t).1.2.1,fun t => (e t).1.2.2.1,fun t => (e t).1.2.2.2⟩
  · have ev : (fun t => d.length * v t) = x.productionCost :=
      funext fun t => (e t).2.2.2.symm
    dsimp only [record]; rw [ev]

/-- For any legal increasing polyline, with or without extrapolation,
    the submitted graph equals exactly the portion inside its breakpoints. -/
theorem graph (d : Input p) (ok : (model p).accepts d) (y : Plan p) (v : Value p) :
    Reachable (submitted p) d y v ↔ Reachable (model p) d y v ∧ within d y := by
  constructor
  · rintro ⟨r,hr,eq,hv⟩
    change r.1 = y at eq
    subst y
    exact ⟨⟨record d r,forward d ok r hr,rfl,(price d r).symm.trans hv⟩,covered d ok r hr⟩
  · rintro ⟨⟨x,hx,eq,hv⟩,c⟩
    change x.toDecision = y at eq
    subst y
    obtain ⟨r,hr,obs⟩ := recoverCovered d ok x hx c
    subst x
    exact ⟨r,hr,rfl,(price d r).trans hv⟩

theorem criterion (d : Input p) (ok : (model p).accepts d) :
    (∀ y v, Reachable (model p) d y v ↔ Reachable (submitted p) d y v) ↔
    (∀ x : Raw p, (model p).feasible d x → within d x.toDecision) := by
  constructor
  · intro h x hx
    exact ((graph d ok x.toDecision _).mp ((h _ _).mp ⟨x,hx,rfl,rfl⟩)).2
  · intro h y v
    rw [graph d ok]
    refine ⟨fun r => ⟨r,?_⟩,And.left⟩
    obtain ⟨x,hx,e,_⟩ := r
    change x.toDecision = y at e
    subst y
    exact h x hx
/-- One positive-length, strictly ordered cost curve. Zero production at
    shutdown is public and achievable via extension of the first segment.
    The manuscript demands a first abscissa at zero. -/
theorem offDomain : (model exampleP).accepts exampleD ∧ ¬ endpoints exampleD ∧
    (model exampleP).feasible exampleD exampleX ∧ ¬within exampleD exampleX.toDecision := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [model,exampleD,exampleP,T,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · norm_num [endpoints,exampleD,exampleP,T,Fin.forall_fin_succ]
  · dsimp only [model]
    constructor
    · norm_num [exampleD,exampleX]
    · intro i
      rw [Subsingleton.elim i 0]
      norm_num [exampleX,exampleD,T,exampleP,bit,past,recent,costGraph,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
      refine ⟨-1,?_⟩
      norm_num
  · intro c
    have bad := (c 0).1
    norm_num [exampleD,exampleX] at bad
end
end FuelDomain
#print axioms FuelDomain.monotoneBreaks
#print axioms FuelDomain.covered
#print axioms FuelDomain.embedCovered
#print axioms FuelDomain.recoverCovered
#print axioms FuelDomain.graph
#print axioms FuelDomain.criterion
#print axioms FuelDomain.offDomain
