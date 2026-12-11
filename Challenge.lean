module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Divisor counts and a shifted square representation

For \(m>0\) and \(n>\lfloor m^2/2\rfloor\), count the nonnegative integer pairs
solving \(n^2-4y(y+m)=x^2\). MathOverflow question 516332 asks whether the
number of positive divisors of \(n^2+m^2\) is twice this count when all prime
divisors of \(m\) are \(1\) modulo \(4\). The second statement relaxes the
condition on \(m\) to oddness and absence of a common prime \(3\) modulo \(4\).
-/

public section

namespace Mo516332

/-- The original conjecture in MathOverflow question 516332. -/
theorem original_integer_pairs {n m : ℕ} (hm : 0 < m)
    (hprime : ∀ p, p.Prime → p ∣ m → p % 4 = 1) (hn : m ^ 2 / 2 < n) :
    (n ^ 2 + m ^ 2).divisors.card =
      2 * Nat.card {xy : ℤ × ℤ //
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2} := by
  sorry

/-- The same equality under a condition on the common prime divisors of `n` and `m`. -/
theorem integer_pairs_of_no_common_inert {n m : ℕ} (hm : 0 < m) (hmOdd : m % 2 = 1)
    (hprime : ∀ p, p.Prime → p % 4 = 3 → ¬ (p ∣ n ∧ p ∣ m)) (hn : m ^ 2 / 2 < n) :
    (n ^ 2 + m ^ 2).divisors.card =
      2 * Nat.card {xy : ℤ × ℤ //
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2} := by
  sorry

end Mo516332

end
