import Mathlib

def wishpool_target_prop : Prop :=
  let g (k : ℕ) : ℚ :=
    Finset.sum k.divisors (fun d => 1 / (ArithmeticFunction.sigma 1 d : ℚ))
  IsLeast {k : ℕ | 0 < k ∧ Int.floor (g k) = (5 : ℤ)}
    1188178218523336378848918408000
