module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.Finite
import DivisorCount

public section

namespace Mo516332

private theorem solutions_card (n m : ℕ) :
    (solutions n m).card =
      Nat.card {xy : ℤ × ℤ //
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2} := by
  let e : ↥(solutions n m) ≃ {xy : ℤ × ℤ //
      0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2} :=
    { toFun := fun xy => ⟨((xy.1.1 : ℤ), (xy.1.2 : ℤ)),
        Int.natCast_nonneg _, Int.natCast_nonneg _, mem_solutions_iff.mp xy.2⟩
      invFun := fun xy => ⟨(xy.1.1.toNat, xy.1.2.toNat), mem_solutions_iff.mpr (by
        rw [Int.toNat_of_nonneg xy.2.1, Int.toNat_of_nonneg xy.2.2.1]
        exact xy.2.2.2)⟩
      left_inv := fun xy => by apply Subtype.ext; ext <;> simp
      right_inv := fun xy => Subtype.ext
        (Prod.ext (Int.toNat_of_nonneg xy.2.1) (Int.toNat_of_nonneg xy.2.2.1)) }
  rw [← Nat.card_congr e, Nat.card_eq_finsetCard]

/-- The original conjecture in MathOverflow question 516332. -/
theorem original_integer_pairs {n m : ℕ} (hm : 0 < m)
    (hprime : ∀ p, p.Prime → p ∣ m → p % 4 = 1) (hn : m ^ 2 / 2 < n) :
    (n ^ 2 + m ^ 2).divisors.card =
      2 * Nat.card {xy : ℤ × ℤ //
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2} := by
  rw [← solutions_card n m]
  exact divisor_count_eq_twice_solutions hm hprime hn

/-- The same equality under a condition on the common prime divisors of `n` and `m`. -/
theorem integer_pairs_of_no_common_inert {n m : ℕ} (hm : 0 < m) (hmOdd : m % 2 = 1)
    (hprime : ∀ p, p.Prime → p % 4 = 3 → ¬ (p ∣ n ∧ p ∣ m)) (hn : m ^ 2 / 2 < n) :
    (n ^ 2 + m ^ 2).divisors.card =
      2 * Nat.card {xy : ℤ × ℤ //
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2} := by
  rw [← solutions_card n m]
  exact divisor_count_eq_twice_solutions_of_no_common_inert hm hmOdd hprime hn

end Mo516332

end
