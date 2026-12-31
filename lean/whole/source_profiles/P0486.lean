namespace RejectedArrival
open WholeReference
noncomputable section
abbrev VisitPolicy := ℝ → List Sale → List ℝ → ℝ
-- Only visit times strictly before this decision are disclosed. Rejected marks stay private.
def observed (w : Path) (k : ℕ) : List ℝ :=
  ((List.range k).map (arrival w)).filter (fun s => decide (s < arrival w k))
def embed (x : Policy) : VisitPolicy := fun t s _ => x t s
def transact {p : Parameter} (d : Input p) (x : VisitPolicy) (w : Path) : List Sale :=
  (List.range (visits d w)).foldl (fun past k =>
    let t := arrival w k
    let q := x t past (observed w k)
    if (past.length+1 : Nat) ≤ d.capacity ∧ q ≤ (w k).2 then past++[(t,q)] else past) []
theorem embedSales {p : Parameter} (d : Input p) (x : Policy) (w : Path) :
    transact d (embed x) w = sales d x w := rfl

def reacts : VisitPolicy := fun t _ seen => price t (seen.any fun s => decide (s < 1))

theorem strictInfo {p : Parameter} (d : Input p) (cap : d.capacity = 1)
    (w0 w1 : Path) (t : ℝ)
    (one : visits d w0 = 1) (two : visits d w1 = 2)
    (late : arrival w0 0 = t) (same : arrival w1 1 = t)
    (early : arrival w1 0 < 1) (ht : 1 < t)
    (mark : (w0 0).2 = (w1 1).2)
    (small : (w1 0).2 ≤ 1) (large : (w1 1).2 ∈ Set.Icc (1/2) 1) :
    transact d reacts w0 = [] ∧ transact d reacts w1 = [(t,1/2)] ∧
    ¬ ∃ x : Policy, ∀ w, sales d x w = transact d reacts w := by
  have el := early.trans ht
  have low : ¬ (2:ℝ) ≤ (w1 0).2 := by linarith
  have high : ¬ (2:ℝ) ≤ (w1 1).2 := by linarith [large.2]
  have a : transact d reacts w0 = [] := by
    simp [transact,reacts,observed,one,show List.range 1 = [0] by rfl,price,mark,high]
  have b : transact d reacts w1 = [(t,1/2)] := by
    simp [transact,reacts,observed,two,show List.range 2 = [0,1] by rfl,
      show List.range 1 = [0] by rfl,price,el,early,same,ht.le,low,cap,large.1]
    simpa using large.1
  refine ⟨a,b,?_⟩
  rintro ⟨x,h⟩
  exact noLedger d cap x w0 w1 t one two late same el mark ⟨(h w0).trans a,(h w1).trans b⟩
end
end RejectedArrival
#print axioms RejectedArrival.embedSales
#print axioms RejectedArrival.strictInfo
