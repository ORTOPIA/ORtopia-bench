namespace Audit

-- An exact finite sum over every element of Fin n. R can be instantiated
-- with the real numbers. No discretisation or order axioms are used here.
def total {R : Type} [OfNat R 0] [Add R] :
    (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n+1, f => total n (fun i => f i.castSucc) + f (Fin.last n)

def bit {R : Type} [OfNat R 0] [OfNat R 1] (b : Bool) : R :=
  if b then 1 else 0

structure SumLaws (R : Type) [OfNat R 0] [Add R] : Prop where
  zero_add : ∀ a : R, 0 + a = a
  add_zero : ∀ a : R, a + 0 = a
  assoc : ∀ a b c : R, (a+b)+c = a+(b+c)
  comm : ∀ a b : R, a+b=b+a

variable {R : Type} [OfNat R 0] [Add R]

theorem total_zero (L : SumLaws R) (n : Nat) : total n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, L.add_zero]

theorem total_add (L : SumLaws R) (n : Nat) (f g : Fin n → R) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp only [total, L.zero_add]
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    generalize total n (fun i => f i.castSucc) = a
    generalize total n (fun i => g i.castSucc) = b
    generalize f (Fin.last n) = c
    generalize g (Fin.last n) = d
    rw [L.assoc a b (c+d), ← L.assoc b c d, L.comm b c, L.assoc c b d, ← L.assoc a c (b+d)]

theorem total_swap (L : SumLaws R) (n m : Nat) (f : Fin n → Fin m → R) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => exact (total_zero L m).symm
  | succ n ih =>
    simp only [total]
    rw [ih (fun i j => f i.castSucc j)]
    exact (total_add L m _ _).symm

end Audit
