module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Mo516332

/-- Three lattice points on the positive branch of this hyperbola cannot fit
in a short interval of the second coordinate. -/
theorem conic_span {a b c m v₁ v₂ v₃ w₁ w₂ w₃ : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hc : m ^ 2 ≤ c)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (hw₁ : 0 ≤ w₁) (h₁₂ : w₁ < w₂) (h₂₃ : w₂ < w₃)
    (h₁ : b * v₁ ^ 2 - a * w₁ ^ 2 = c)
    (h₂ : b * v₂ ^ 2 - a * w₂ ^ 2 = c)
    (h₃ : b * v₃ ^ 2 - a * w₃ ^ 2 = c) :
    m ≤ a * (w₃ - w₁) ^ 3 := by
  have ordered {v v' w w' : ℤ} (hv : 0 < v) (hv' : 0 < v') (hw : 0 ≤ w)
      (hww : w < w') (h : b * v ^ 2 - a * w ^ 2 = c)
      (h' : b * v' ^ 2 - a * w' ^ 2 = c) : v < v' ∧ w * v' < w' * v := by
    have hwwSq : w ^ 2 < w' ^ 2 := (sq_lt_sq₀ hw (by omega)).mpr hww
    have hleft : a * w ^ 2 < a * w' ^ 2 := mul_lt_mul_of_pos_left hwwSq ha
    have hvSq : b * v ^ 2 < b * v' ^ 2 := by linarith only [h, h', hleft]
    refine ⟨(sq_lt_sq₀ hv.le hv'.le).mp (lt_of_mul_lt_mul_left hvSq hb.le), ?_⟩
    have hdet : b * ((w' * v) ^ 2 - (w * v') ^ 2) = c * (w' ^ 2 - w ^ 2) := by
      linear_combination w' ^ 2 * h - w ^ 2 * h'
    have hc' : 0 < c := lt_of_lt_of_le (by positivity) hc
    have hmul : b * ((w * v') ^ 2) < b * ((w' * v) ^ 2) := by
      have hpos : 0 < c * (w' ^ 2 - w ^ 2) := mul_pos hc' (sub_pos.mpr hwwSq)
      nlinarith only [hdet, hpos]
    exact (sq_lt_sq₀ (by positivity) (mul_nonneg (by omega) hv.le)).mp
      (lt_of_mul_lt_mul_left hmul hb.le)
  have hv₁₂ := ordered hv₁ hv₂ hw₁ h₁₂ h₁ h₂
  have hv₂₃ := ordered hv₂ hv₃ (by omega) h₂₃ h₂ h₃
  have hv₁₃ := ordered hv₁ hv₃ hw₁ (h₁₂.trans h₂₃) h₁ h₃
  have hsec₁₂ : b * (v₁ + v₂) * (v₂ - v₁) = a * (w₁ + w₂) * (w₂ - w₁) := by
    linear_combination h₂ - h₁
  have hsec₂₃ : b * (v₂ + v₃) * (v₃ - v₂) = a * (w₂ + w₃) * (w₃ - w₂) := by
    linear_combination h₃ - h₂
  let det := (w₂ - w₁) * (v₃ - v₂) - (w₃ - w₂) * (v₂ - v₁)
  let cross := (w₂ + w₃) * (v₁ + v₂) - (w₁ + w₂) * (v₂ + v₃)
  let gap := (w₂ - w₁) * (w₃ - w₂)
  let scale := b * (v₂ + v₃) * (v₁ + v₂)
  have hdet : scale * det = a * gap * cross := by
    dsimp [scale, det, gap, cross]
    linear_combination (v₁ + v₂) * (w₂ - w₁) * hsec₂₃ -
      (v₂ + v₃) * (w₃ - w₂) * hsec₁₂
  have hcross : 0 < cross := by
    dsimp [cross]
    nlinarith only [hv₁₂.2, hv₂₃.2, hv₁₃.2]
  have hgap : 0 < gap := mul_pos (sub_pos.mpr h₁₂) (sub_pos.mpr h₂₃)
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hdet₁ : 1 ≤ det := by
    have hp : scale * 0 < scale * det := by
      rw [mul_zero, hdet]
      exact mul_pos (mul_pos ha hgap) hcross
    have hp' := lt_of_mul_lt_mul_left hp hscale.le
    omega
  have hcross' : cross ≤ (w₃ - w₁) * (v₁ + v₂) := by
    have hz := mul_nonneg (show 0 ≤ w₁ + w₂ by omega) (sub_nonneg.mpr hv₁₃.1.le)
    dsimp [cross]
    nlinarith only [hz]
  have hbound_det : b * (v₂ + v₃) * det ≤ a * gap * (w₃ - w₁) := by
    have hp : (v₁ + v₂) * (b * (v₂ + v₃) * det) ≤
        (v₁ + v₂) * (a * gap * (w₃ - w₁)) := calc
      _ = scale * det := by dsimp [scale]; ring
      _ = a * gap * cross := hdet
      _ ≤ a * gap * ((w₃ - w₁) * (v₁ + v₂)) := mul_le_mul_of_nonneg_left hcross'
        (mul_nonneg ha.le hgap.le)
      _ = _ := by ring
    exact le_of_mul_le_mul_left hp (by omega)
  have hnorm : m ^ 2 ≤ b * v₂ ^ 2 := by
    have hpos := mul_nonneg ha.le (sq_nonneg w₂)
    linarith only [hc, h₂, hpos]
  have hbSq : b ≤ b ^ 2 := by
    have hp := mul_nonneg hb.le (show 0 ≤ b - 1 by omega)
    nlinarith only [hp]
  have hcompare : m ≤ b * v₂ := (sq_le_sq₀ hm.le (by positivity)).mp (calc
    m ^ 2 ≤ b * v₂ ^ 2 := hnorm
    _ ≤ b ^ 2 * v₂ ^ 2 := mul_le_mul_of_nonneg_right hbSq (sq_nonneg v₂)
    _ = (b * v₂) ^ 2 := by ring)
  calc
    m ≤ b * (v₂ + v₃) :=
      hcompare.trans (mul_le_mul_of_nonneg_left (by omega) hb.le)
    _ ≤ b * (v₂ + v₃) * det := le_mul_of_one_le_right (by positivity) hdet₁
    _ ≤ a * gap * (w₃ - w₁) := hbound_det
    _ ≤ a * ((w₃ - w₁) * (w₃ - w₁)) * (w₃ - w₁) := by
      dsimp [gap]
      gcongr <;> omega
    _ = a * (w₃ - w₁) ^ 3 := by ring

/-- In the indicated box a norm point is determined by its slope modulo the
norm, provided the congruence can be cross-multiplied. -/
theorem bounded_norm_pair_unique {D N x y x' y' : ℕ}
    (hN : 0 < N) (hleft : x * y' < N) (hright : x' * y < N)
    (he : x ^ 2 = D * y ^ 2 + N) (he' : x' ^ 2 = D * y' ^ 2 + N)
    (hmod : x * y' ≡ x' * y [MOD N]) : x = x' ∧ y = y' := by
  have hcross : x * y' = x' * y := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hleft, Nat.mod_eq_of_lt hright] using hmod
  have hsq := congrArg (fun q : ℕ => q ^ 2) hcross
  have hmul : N * y ^ 2 = N * y' ^ 2 := by
    linear_combination -hsq + y' ^ 2 * he - y ^ 2 * he'
  have hy : y = y' := (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
    (Nat.eq_of_mul_eq_mul_left hN hmul)
  have hx : x ^ 2 = x' ^ 2 := by rw [he, he', hy]
  exact ⟨(sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hx, hy⟩

end Mo516332

end
