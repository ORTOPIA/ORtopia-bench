import Contract
open Contract Pilot

-- BP4-a through BP4-g, retaining the source's subtraction in c and d.
def Reference.model (p : Parameter) : Form p where
  accepts := fun d => (∀ n, 0 ≤ d.weight n) ∧ ∀ n j, binary (d.present n j)
  positiveRule := fun d x => ∀ n k j, d.positive n = true → x.hits n k + (1 - d.present n j) * x.chosen k j ≤ 1
  negativeRule := fun d x => ∀ n k, d.positive n = false → x.hits n k + sum p.f (fun j => (1 - d.present n j) * x.chosen k j) ≥ 1
  positiveLabel := fun d x => ∀ n, d.positive n = true → x.label n - sum p.k (x.hits n) ≤ 0
  negativeLabel := fun d x => ∀ n, d.positive n = false → sum p.k (fun _ => 1) * x.label n - sum p.k (x.hits n) ≥ 0
  cardinality := fun d x => ∀ k, sum p.f (x.chosen k) ≤ d.limit
  strengthening := fun d x => ∀ n k, d.positive n = false → x.label n ≥ 1 - sum p.f (fun j => (1 - d.present n j) * x.chosen k j)
  labelDomain := fun _ x => ∀ n, binary (x.label n)
  acceptDomain := fun _ x => ∀ n k, binary (x.hits n k)
  ruleDomain := fun _ x => ∀ k j, binary (x.chosen k j)
  extra := fun _ _ => True
  objective := fun d x => sum p.n (fun n => if d.positive n = true then d.weight n * x.label n else 0) +
    sum p.n (fun n => if d.positive n = false then d.weight n * (1 - x.label n) else 0)
  sense := .max
