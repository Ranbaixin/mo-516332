module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import DivisorCount
import SmallCoordinate

public section

namespace Mo516332

open Finset
open scoped BigOperators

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

/-- The original identity with its exact discrepancy at every height. -/
theorem integer_pairs_with_omissions {n m : ℕ} (hm : 0 < m) (hmOdd : m % 2 = 1)
    (hprime : ∀ p, p.Prime → p % 4 = 3 → ¬ (p ∣ n ∧ p ∣ m)) :
    (n ^ 2 + m ^ 2).divisors.card + (if (n ^ 2 + m ^ 2).sqrt ^ 2 = n ^ 2 + m ^ 2 then 1 else 0) =
      2 * (Nat.card {xy : ℤ × ℤ //
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2} +
        Nat.card {uv : ℕ × ℕ //
          uv.2 < m ∧ uv.2 % 2 = 1 ∧ uv.1 ^ 2 + uv.2 ^ 2 = n ^ 2 + m ^ 2}) := by
  rw [← solutions_card n m]
  exact divisor_count_with_omissions_of_no_common_inert hm hmOdd hprime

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
  dsimp only
  have hmOdd : m % 2 = 1 := by
    have hf : ¬ 2 ∣ m := fun hd => by have := hprime 2 Nat.prime_two hd; norm_num at this
    simpa [Nat.dvd_iff_mod_eq_zero, Nat.mod_two_ne_zero] using hf
  have hcop (n : ℕ) : ∀ p, p.Prime → p % 4 = 3 → ¬ (p ∣ n ∧ p ∣ m) := by
    intro p hp hthree hd
    have hone := hprime p hp hd.2
    omega
  have he : Nat.card {n : ℕ // k ≤ n ∧ (n ^ 2 + m ^ 2).divisors.card ≠
      2 * Nat.card {xy : ℤ × ℤ //
        0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2}} =
      (deficientHeights m k ∪ squareHeights m k).card := by
    apply Nat.subtype_card
    intro n
    rw [mem_union, mem_deficientHeights, mem_squareHeights hm, ← solutions_card n m,
      divisor_count_failure_iff hm hmOdd (hcop n)]
    constructor
    · rintro (⟨hk, hsmall⟩ | ⟨hk, hsquare⟩)
      · exact ⟨hk, Or.inr hsmall⟩
      · exact ⟨hk, Or.inl hsquare⟩
    · rintro ⟨hk, hsquare | hsmall⟩
      · exact Or.inr ⟨hk, hsquare⟩
      · exact Or.inl ⟨hk, hsmall⟩
  have hsum : (∑ a ∈ Icc 1 B, (offsetHeights m k a).card) =
      ∑ a ∈ Icc 1 B, ((Icc 1 (m / 2)).filter fun t =>
        a ∣ t * (m - t) ∧ a * (k + a) ≤ t * (m - t)).card := by
    apply sum_congr rfl
    intro a ha
    exact offsetHeights_card m k a hmOdd (mem_Icc.mp ha).1
  rw [he, ← hsum]
  have hdeficit := deficientHeights_count m k B h hmOdd hcut hh hgap
  have hsquare := squareHeights_card_le hm haxis
  refine ⟨(card_union_le _ _).trans (Nat.add_le_add hdeficit.1 hsquare), ?_⟩
  exact hdeficit.2.trans (Nat.add_le_add_right (card_le_card subset_union_left) _)

end Mo516332

end
