namespace FleetAlignment
open WholeReference PlanGraph Classical TariffClock EnergyClock
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 6000
variable {p : Parameter}

/-- A one-based clock for the submission and a zero-based clock for the
    checker describe the same service times. No plan field is changed. -/
def frozen (p : Parameter) : ModelJudge.Model (Profile p) (Plan p) ℝ :=
  {expanded p with
   feasible := fun u x => (submitted p).feasible (shift (normalize u) 1) x
   value := fun u x => (submitted p).value (shift (normalize u) 1) x}

theorem sameBill (u : Profile p) (x : Plan p) :
    (expanded p).value u x = (frozen p).value u x := bill (normalize u) x

/-- The public domain allows a non-leaf depot. A common price and an
    integer clock do not resolve the difference in the grid constraint. -/
def depot : Input q :=
  { d 0 with leaves := {0}, gridLimit := fun _ => 50, tariff := fun _ _ => 1 }

theorem depotFeasible : (model q).feasible depot (plan 0) := by
  dsimp only [model,feasible,vehicleOk,chargerOk,energyOk,terminalLoad,siteLoad,depot,d,plan,q]
  norm_num [Time,Site,Trip,Charger,Station,bit,buy,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fin.val_succ,Fin.ext_iff]

theorem depotExcluded : ¬ (submitted q).feasible (shift depot 1) (plan 0) := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,net⟩
  have bad := ((net 1 1).2 0).2.2.2.2.1
  norm_num [shift,depot,d,plan,q,Time,Site,Trip,Charger,Station,buy,Fin.sum_univ_succ,Fin.sum_univ_zero] at bad

theorem strictDifference :
    (expanded q).accepts (embed depot 1) ∧
    Reachable (expanded q) (embed depot 1) (plan 0) 4 ∧
    (∀ v, ¬ Reachable (frozen q) (embed depot 1) (plan 0) v) ∧
    ¬ Equivalent (expanded q) (frozen q) := by
  have ok := (restriction depot 1 (plan 0) 4).1.mpr (accepted 0)
  have yes : Reachable (expanded q) (embed depot 1) (plan 0) 4 := by
    refine (restriction depot 1 _ _).2.mpr ⟨_,depotFeasible,rfl,?_⟩
    dsimp only [model,depot,d,plan,q]
    norm_num [Trip,Site,Time,Station,Charger,bit,buy,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ]
  have no : ∀ v, ¬ Reachable (frozen q) (embed depot 1) (plan 0) v := by
    rintro _ ⟨y,h,obs,_⟩
    change y = plan 0 at obs
    subst y
    change (submitted q).feasible (shift (normalize (embed depot 1)) 1) (plan 0) at h
    rw [roundtrip] at h
    exact depotExcluded h
  exact ⟨ok,yes,no,fun h => no _ ((h.2 _ ok _ _).mp yes)⟩

/-- Physical conditions used in the manuscript. No assumption about
    the submitted plan is needed. -/
structure Physical (d : Input p) : Prop where
  leaf : ∀ s, s ∈ d.leaves
  minute : ∀ j, ∃ n : ℕ, d.beginTrip j = n
  reserve : 0 ≤ d.minSoc * d.battery

private theorem pushSum {ι : Type} [Fintype ι] (P : Prop) [Decidable P] (f : ι → ℝ) :
    (if P then ∑ i, f i else 0) = ∑ i, if P then f i else 0 := by
  by_cases h : P <;> simp [h]
private theorem siteDem (d : Input p) (x : Plan p) (s : Site p) (t : Time p) :
    (∑ i, ∑ j, if d.site (d.originStation i) = s then x.power i j t else 0) +
      (if s = d.depotSite then ∑ i, ∑ k, x.depotPower i k t else 0) = siteLoad d x s t := by
  unfold siteLoad terminalLoad
  simp only [eq_comm (a:=s) (b:=d.depotSite)]
  congr 1
  symm
  trans ∑ n, ∑ i, if d.site n = s then
    (if d.originStation i = n then ∑ j, x.power i j t else 0) else 0
  · exact Finset.sum_congr rfl fun n _ => pushSum _ _
  
  rw [Finset.sum_comm (s:=(Finset.univ : Finset (Station p)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (d.originStation i)]
  · simp only [if_true]; exact pushSum _ _
  · intro n _ hn
    simp [Ne.symm hn]
  · simp

private theorem earlier (t : Time p) (f : Time p → ℝ) (r : ℝ) :
    (if t.val = 0 then r else ∑ k, if k.val.succ = t.val then f k else 0) =
    if t.val = 0 then r else f ⟨t.val-1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by
  split
  · rfl
  · rw [Finset.sum_eq_single (⟨t.val-1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : Time p)]
    · rw [if_pos (by simp; omega)]
    · intro i _ hi
      exact if_neg (by intro e; apply hi; apply Fin.ext; simp; omega)
    · simp

private theorem shiftLe (a b c : ℝ) : a+1+b ≤ c+1 ↔ a+b ≤ c := by
  rw [add_right_comm,add_le_add_iff_right]

private theorem shiftLt {d : Input p} (hd : Physical d) (j : Trip p) (t : ℕ) :
    (t:ℝ)+1 ≤ d.beginTrip j + 1 - 1 ↔ (t:ℝ) < d.beginTrip j := by
  obtain ⟨n,h⟩ := hd.minute j
  rw [h,add_sub_cancel_right]
  exact_mod_cast (show t+1 ≤ n ↔ t < n from Iff.rfl)

private theorem spanEnd (t : Fin (Nat.succ p.extraMinutes)) :
    t.val.succ ≤ Nat.succ p.extraMinutes := t.isLt

private theorem degree {ι : Type} [Fintype ι] (f : ι → Bool) (b : Bool) :
    (∑ i, if f i then (1:ℕ) else 0) + (if b then 1 else 0) = 1 ↔
      bit b + ∑ i, bit (f i) = 1 := by
  rw [← Nat.cast_inj (R:=ℝ),add_comm]
  simp only [Nat.cast_add,Nat.cast_sum,apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_zero,Nat.cast_one,bit]

private theorem bitOrder (a b : Bool) : bit a ≤ bit b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> norm_num [bit]

private theorem occ (d : Input p) (x : Plan p) (n : Station p) (t : Time p) :
    (∑ i, ∑ j, if d.originStation i = n ∧ x.connected i j t then (1:ℝ) else 0) =
      ∑ i, if d.originStation i = n then ∑ j, bit (x.connected i j t) else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d.originStation i = n <;> simp [h,bit]

private theorem lev (d : Input p) (x : Plan p) (n : Station p) (t : Time p) :
    (∑ i, ∑ j, if d.originStation i = n then x.power i j t else 0) = terminalLoad d x n t := by
  unfold terminalLoad
  symm
  exact Finset.sum_congr rfl fun i _ => pushSum _ _

private theorem prev (x : Plan p) (s : Site p) (w : Fin 3) (t : Time p) :
    (if t.val = 0 then x.storage s / 2 else
      ∑ k, if k.val.succ = t.val then (x.energy s w k).stored else 0) =
    if t.val = 0 then x.storage s / 2 else
      (x.energy s w ⟨t.val-1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩).stored :=
  earlier t (fun k => (x.energy s w k).stored) _

private theorem asBit (b : Bool) : (if b then (1:ℝ) else 0) = bit b := rfl
private theorem asLast (t : Time p) : t.val = p.extraMinutes ↔ t = Fin.last p.extraMinutes :=
  ⟨fun h => Fin.ext h,fun h => by rw [h]; rfl⟩

private theorem slot (v m : ℝ) (b f e : Bool) (P : Prop) [Decidable P] :
    (0 ≤ v ∧ if P then bit b ≤ bit f ∧ bit b ≤ bit e ∧ v ≤ m*bit b else bit b = 0 ∧ v = 0) ↔
    (0 ≤ v ∧ v ≤ m*bit b ∧ (b = true → f = true ∧ e = true ∧ P)) := by
  by_cases hp : P
  · simp only [hp,if_true,bitOrder]
    exact ⟨fun ⟨a,c,d,h⟩ => ⟨a,h,fun z => ⟨c z,d z,trivial⟩⟩,
      fun ⟨a,h,c⟩ => ⟨a,fun z => (c z).1,fun z => (c z).2.1,h⟩⟩
  · cases b <;> simp [bit,hp]
    exact fun a => ⟨le_of_eq,fun h => le_antisymm h a⟩

private theorem depotSlot (v m : ℝ) (b f : Bool) (P : Prop) [Decidable P] :
    (0 ≤ v ∧ if P then bit b ≤ bit f ∧ v ≤ m*bit b else bit b = 0 ∧ v = 0) ↔
    (0 ≤ v ∧ v ≤ m*bit b ∧ (b = true → f = true ∧ P)) := by
  by_cases hp : P
  · simp only [hp,if_true,bitOrder,and_true,and_comm (a:=(_ → _)) (b:=_ ≤ _)]
  · cases b <;> simp [bit,hp]
    exact fun a => ⟨le_of_eq,fun h => le_antisymm h a⟩

private theorem gated (P : Prop) [Decidable P] {v m : ℝ} {b : Bool} (hn : 0 ≤ v)
    (hb : v ≤ m * bit b) (hp : b = true → P) :
    (if P then v else 0) = v := by
  split
  · rfl
  · rename_i h
    have h0 : b = false := by cases b <;> simp_all
    simp only [h0,bit,Bool.false_eq_true,if_false,mul_zero] at hb
    exact le_antisymm hn hb

private theorem limit (a : ℝ) : 9/10*a = 9*a/10 := by ring
private theorem low (a : ℝ) : 1/10*a = a/10 := by ring
private theorem activeP (a b c d : ℝ) : a+b-c-d = -d+a+b-c := by ring
private theorem reactiveQ (a b : ℝ) : a-33/100*b = -(33/100)*b+a := by ring

private theorem bitNonneg (b : Bool) : 0 ≤ bit b := by
  cases b <;> norm_num [bit]

private theorem nonnegSum {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_nonneg (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem singleSum {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, 0 ≤ f i) {i : ι} (hi : i ∈ s) : f i ≤ ∑ j ∈ s, f j := by
  rw [← Finset.add_sum_erase s f hi]
  exact le_add_of_nonneg_right (nonnegSum fun j hj => h j (Finset.mem_of_mem_erase hj))

theorem alignedFeasible (d : Input p) (hd : Physical d) (x : Plan p) :
    feasible d x ↔ (submitted p).feasible (shift d 1) x := by
  dsimp only [submitted,shift]
  simp only [degree,spanEnd (p:=p),and_true,← Nat.cast_le (α:=ℝ),
    Nat.cast_add,Nat.cast_mul,Nat.cast_sum,apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_zero,Nat.cast_one,
    zero_add,Nat.cast_succ,shiftLe,shiftLt hd,asBit,siteDem d x,occ d x,lev d x,prev x,asLast (p:=p),
    mul_comm (d.chargerPower _),ge_iff_le,eq_self,true_and,slot,depotSlot,low,limit,
    activeP,reactiveQ,show (21/20:ℝ) = 105/100 by norm_num]

  constructor
  · rintro ⟨⟨soc,arc,bay⟩,⟨plugs,capacity,terminal⟩,site,energy⟩
    refine ⟨?_,?_,?_,?_,?_,?_,⟨?_,capacity⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun i j h => ⟨((arc i j).1 h).1,((arc i j).1 h).2.1⟩
    · exact fun i => ⟨(soc i).1,(soc i).2.1⟩
    · intro i
      obtain ⟨_,_,a,b,c,e,f,l⟩ := soc i
      refine ⟨a,b,c,e,?_,?_⟩
      · cases hi : x.first i
        · simpa [bit] using b
        · simpa [bit,sub_sub] using f hi
      · cases hi : x.last i
        · simp only [bit,Bool.false_eq_true,if_false,mul_zero,sub_zero,mul_one]
          exact e.trans (le_add_of_nonneg_left (hd.reserve.trans a))
        · simpa [bit] using (l hi).1
    · intro i j t
      obtain ⟨a,b,c⟩ := (arc i j).2.2 t
      refine ⟨a,b,fun h => ?_⟩
      obtain ⟨f,e,w⟩ := c h
      obtain ⟨n,r,_⟩ := (arc i j).1 f
      exact ⟨f,e,⟨n,r⟩,w⟩
    · exact fun n => (terminal n).2.2.2
    · exact fun n => ⟨fun k => Nat.cast_le.mpr ((terminal n).1 k),
        (terminal n).2.1,(terminal n).2.2.1⟩
    · exact fun k => Nat.cast_le.mpr (plugs k).1
    · rintro i j ⟨ne,r⟩
      have eq : ∀ t : Time p, (if d.endTrip i + d.deadhead i j ≤ (t.val:ℝ) ∧
          (t.val:ℝ) < d.beginTrip j then x.power i j t else 0) = x.power i j t := by
        intro t
        obtain ⟨a,b,c⟩ := (arc i j).2.2 t
        exact gated _ a b fun h => (c h).2.2
      simp only [eq]
      refine ⟨?_,(arc i j).2.1 ne r⟩
      cases h : x.follow i j
      · have hs := hd.reserve.trans (soc i).2.2.1
        have c : 0 ≤ (∑ t, x.power i j t) / 60 :=
          div_nonneg (nonnegSum fun t _ => ((arc i j).2.2 t).1) (by norm_num)
        simp [bit]
        exact (soc j).2.2.2.1.trans (le_add_of_nonneg_left (add_nonneg hs c))
      · simpa [bit,sub_sub] using ((arc i j).1 h).2.2
    · intro i k t
      obtain ⟨a,b,c⟩ := (bay i t).2 k
      refine ⟨a,b,fun h => ⟨?_,c h⟩⟩
      have hb : bit (x.depotConnected i k t) ≤ bit (x.last i) :=
        (singleSum (f:=fun k => bit (x.depotConnected i k t))
          (fun j _ => bitNonneg _) (Finset.mem_univ k)).trans (bay i t).1
      exact (bitOrder _ _).mp hb h
    · intro i t _
      exact (bay i t).1.trans (by unfold bit; split <;> norm_num)
    · exact fun k => (plugs k).2
    · intro i
      cases hi : x.last i
      · simp only [bit,Bool.false_eq_true,if_false,mul_zero]
        exact add_nonneg (hd.reserve.trans (soc i).2.2.2.2.1) (div_nonneg
          (nonnegSum fun k _ => nonnegSum fun t _ => by
            split
            · exact ((bay i t).2 k).1
            · exact le_rfl) (by norm_num))
      · have eq : ∀ k (t : Time p), (if d.endTrip i + d.depotTravel i ≤ (t.val:ℝ)
            then x.depotPower i k t else 0) = x.depotPower i k t := by
          intro k t
          obtain ⟨a,b,c⟩ := (bay i t).2 k
          exact gated _ a b c
        simp only [eq,bit,if_true,mul_one]
        exact ((soc i).2.2.2.2.2.2.2 hi).2
    · exact fun s => ⟨(site s).1,(site s).2.2.1,(site s).2.1,(site s).2.2.2.1⟩
    · exact fun s => (site s).2.2.2.2
    · intro s t w
      obtain ⟨a,b,c,e,f,g,_,_,z,_⟩ := energy s w t
      exact ⟨add_nonneg c e,c,e,f,a,(div_nonneg (site s).2.2.1 (by norm_num)).trans z,g,b⟩
    · intro s w t
      obtain ⟨_,_,_,_,_,_,_,h,_,_,_,_,_,_,l,_⟩ := energy s w t
      exact ⟨h,l⟩
    · intro s w t
      obtain ⟨_,_,_,_,_,_,_,_,a,b,c,e,f,g,_⟩ := energy s w t
      exact ⟨a,b,c,e,f,g⟩
    · intro s t
      constructor
      · rw [← siteDem]
        apply add_nonneg
        · exact nonnegSum fun i _ => nonnegSum fun j _ => by
            split
            · exact ((arc i j).2.2 t).1
            · exact le_rfl
        · split
          · exact nonnegSum fun i _ => nonnegSum fun k _ => ((bay i t).2 k).1
          · exact le_rfl
      · intro w
        obtain ⟨_,_,_,_,_,_,a,_,_,_,_,_,_,_,_,g⟩ := energy s w t
        obtain ⟨b,c,e,f⟩ := g (hd.leaf s)
        exact ⟨a,by ring,e,f,b,c⟩

  · rintro ⟨succ,degrees,soc,conn,term,inst,⟨pc,cap⟩,route,bay,one,occupied,full,
      site,react,energy,update,store,grid⟩
    refine ⟨⟨?_,?_,?_⟩,⟨?_,cap,?_⟩,?_,?_⟩
    · intro i
      obtain ⟨a,b,c,e,f,l⟩ := soc i
      refine ⟨(degrees i).1,(degrees i).2,a,b,c,e,?_,?_⟩
      · intro hi
        simpa [hi,bit,sub_sub] using f
      · intro hi
        refine ⟨by simpa [hi,bit] using l,?_⟩
        have eq : ∀ k (t : Time p), (if d.endTrip i + d.depotTravel i ≤ (t.val:ℝ)
            then x.depotPower i k t else 0) = x.depotPower i k t := by
          intro k t
          obtain ⟨u,v,w⟩ := bay i k t
          exact gated _ u v fun h => (w h).2
        simpa only [eq,bit,hi,if_true,mul_one] using full i
    · intro i j
      have eq : ∀ t : Time p, (if d.endTrip i + d.deadhead i j ≤ (t.val:ℝ) ∧
          (t.val:ℝ) < d.beginTrip j then x.power i j t else 0) = x.power i j t := by
        intro t
        obtain ⟨a,b,c⟩ := conn i j t
        exact gated _ a b fun h => (c h).2.2.2
      refine ⟨?_,?_,?_⟩
      · intro h
        have hn := succ i j h
        refine ⟨hn.1,hn.2,?_⟩
        simpa [eq,h,bit,sub_sub] using (route i j hn).1
      · intro n r
        simpa only [eq] using (route i j ⟨n,r⟩).2
      · intro t
        obtain ⟨a,b,c⟩ := conn i j t
        exact ⟨a,b,fun h => ⟨(c h).1,(c h).2.1,(c h).2.2.2⟩⟩
    · intro i t
      constructor
      · by_cases h : x.last i = true ∧ d.endTrip i + d.depotTravel i ≤ (t.val:ℝ)
        · rw [h.1]
          exact one i t h.2
        · have none : ∀ k, bit (x.depotConnected i k t) = 0 := by
            intro k
            exact if_neg (fun z => h ((bay i k t).2.2 z))
          simp only [none,Finset.sum_const_zero]
          unfold bit
          split <;> norm_num
      · intro k
        obtain ⟨a,b,c⟩ := bay i k t
        exact ⟨a,b,fun h => (c h).2⟩
    · exact fun k => ⟨Nat.cast_le.mp (pc k),occupied k⟩
    · exact fun n => ⟨fun k => Nat.cast_le.mp ((inst n).1 k),(inst n).2.1,(inst n).2.2,term n⟩
    · exact fun s => ⟨(site s).1,(site s).2.2.1,(site s).2.1,(site s).2.2.2,react s⟩
    · intro s w t
      obtain ⟨_,a,b,c,e,_,f,g⟩ := energy s t w
      obtain ⟨k,l,m,n,o,qc⟩ := store s w t
      obtain ⟨r,_,u,v,y,z⟩ := (grid s t).2 w
      exact ⟨e,g,a,b,c,f,r,(update s w t).1,k,l,m,n,o,qc,(update s w t).2,fun _ => ⟨y,z,u,v⟩⟩

/-- Unchanged domains of solutions and costs, with the manuscript's
    physical input conditions stated explicitly. -/
def physicalReference (p : Parameter) : ModelJudge.Model (Profile p) (Plan p) ℝ :=
  {expanded p with accepts := fun u => (expanded p).accepts u ∧ Physical (normalize u)}

theorem physicalGraph (p : Parameter) :
    Equivalent (physicalReference p) (frozen p) := by
  refine ⟨rfl,?_⟩
  intro u hu plan value
  constructor
  · rintro ⟨x,hx,ho,hv⟩
    exact ⟨x,(alignedFeasible _ hu.2 x).mp hx,ho,(sameBill u x).symm.trans hv⟩
  · rintro ⟨x,hx,ho,hv⟩
    exact ⟨x,(alignedFeasible _ hu.2 x).mpr hx,ho,(sameBill u x).trans hv⟩

theorem physicalExample (price : Time q → ℝ) :
    (physicalReference q).accepts (shared (d 1) 1 price) := by
  refine ⟨accepted 1,?_,?_,?_⟩
  · exact fun _ => Finset.mem_univ _
  · intro j
    exact ⟨0,by simp [normalize,shift,shared,d]⟩
  · norm_num [normalize,shift,shared,d]
end
end FleetAlignment
#print axioms FleetAlignment.sameBill
#print axioms FleetAlignment.depotFeasible
#print axioms FleetAlignment.depotExcluded
#print axioms FleetAlignment.strictDifference
#print axioms FleetAlignment.alignedFeasible
#print axioms FleetAlignment.physicalGraph
#print axioms FleetAlignment.physicalExample
