module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Divisor counts and a shifted square representation

For \(m>0\) and \(n>\lfloor m^2/2\rfloor\), count the nonnegative integer pairs
solving \(n^2-4y(y+m)=x^2\). MathOverflow question 516332 asks whether the
number of positive divisors of \(n^2+m^2\) is twice this count when all prime
divisors of \(m\) are \(1\) modulo \(4\). The second statement relaxes the
condition on \(m\) to oddness and absence of a common prime \(3\) modulo \(4\).
The exact discrepancy counts the omitted representations and square axes.
The final theorem counts distinct heights where the divisor identity fails,
using finite quadratic families and an explicit overlap bound.
-/

public section

namespace Mo516332

open Finset
open scoped BigOperators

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

/-- The original identity with its exact discrepancy at every height. -/
theorem integer_pairs_with_omissions {n m : ℕ} (hm : 0 < m) (hmOdd : m % 2 = 1)
    (hprime : ∀ p, p.Prime → p % 4 = 3 → ¬ (p ∣ n ∧ p ∣ m)) :
    (n ^ 2 + m ^ 2).divisors.card + (if (n ^ 2 + m ^ 2).sqrt ^ 2 = n ^ 2 + m ^ 2 then 1 else 0) =
      2 * (Nat.card {xy : ℤ × ℤ //
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2} +
        Nat.card {uv : ℕ × ℕ //
          uv.2 < m ∧ uv.2 % 2 = 1 ∧ uv.1 ^ 2 + uv.2 ^ 2 = n ^ 2 + m ^ 2}) := by
  sorry

/-- Counts the distinct failures above a cutoff. The offset-family sum has
an upper error from square norms and a lower error from duplicate heights. -/
theorem exceptional_height_count (m k B C h : ℕ) (hm : 0 < m)
    (hprime : ∀ p, p.Prime → p ∣ m → p % 4 = 1)
    (hcut : m ^ 2 ≤ 4 * (B + 1) * k) (haxis : m ^ 2 ≤ 2 * (C + 1) * k)
    (hh : 0 < h) (hgap : B * h ^ 3 < m) :
    let F := Nat.card {n : ℕ // k ≤ n ∧ (n ^ 2 + m ^ 2).divisors.card ≠
      2 * Nat.card {xy : ℤ × ℤ //
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2}}
    let S := ∑ a ∈ Icc 1 B, ((Icc 1 (m / 2)).filter fun t =>
      a ∣ t * (m - t) ∧ a * (k + a) ≤ t * (m - t)).card
    F ≤ S + C ∧ S ≤ F + B ^ 2 * (2 * (m / h + 1)) := by
  sorry

end Mo516332

end
