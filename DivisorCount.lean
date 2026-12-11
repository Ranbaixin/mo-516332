module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mo516332

open Finset
open scoped Classical ComplexConjugate

noncomputable section

/-- Nonnegative solutions of the original equation, written without truncated subtraction. -/
def solutions (n m : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n + 1)) ×ˢ (range (n + 1))).filter
    fun xy => n ^ 2 = xy.1 ^ 2 + 4 * xy.2 * (xy.2 + m)

theorem mem_solutions_sum {n m x y : ℕ} :
    (x, y) ∈ solutions n m ↔ n ^ 2 = x ^ 2 + 4 * y * (y + m) := by
  simp only [solutions, mem_filter, mem_product, mem_range]
  exact ⟨And.right, fun he => ⟨⟨by
    have hx : x ^ 2 ≤ n ^ 2 := by omega
    exact Nat.lt_succ_of_le (le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hx),
    by
      have hy : y ^ 2 ≤ n ^ 2 := by
        nlinarith [Nat.zero_le x, Nat.zero_le y, Nat.zero_le m]
      exact Nat.lt_succ_of_le (le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hy)⟩, he⟩⟩

/-- The finite counting definition captures all nonnegative solutions over the integers. -/
theorem mem_solutions_iff {n m x y : ℕ} :
    (x, y) ∈ solutions n m ↔
      (n : ℤ) ^ 2 - 4 * (y : ℤ) * ((y : ℤ) + m) = (x : ℤ) ^ 2 := by
  rw [mem_solutions_sum, sub_eq_iff_eq_add]
  exact_mod_cast (Iff.rfl : (n ^ 2 = x ^ 2 + 4 * y * (y + m)) ↔ _)

private def gaussPair : (ℤ × ℤ) ↪ GaussianInt where
  toFun xy := ⟨xy.1, xy.2⟩
  inj' := fun _ _ h => Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)

/-- Gaussian integers of norm `N`. -/
private def circle (N : ℕ) : Finset GaussianInt :=
  (((Icc (-(N : ℤ)) N) ×ˢ (Icc (-(N : ℤ)) N)).map gaussPair).filter
    fun z => z.norm = (N : ℤ)

private theorem norm_sum (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm_def, pow_two]

private theorem mem_circle {N : ℕ} {z : GaussianInt} :
    z ∈ circle N ↔ z.norm = (N : ℤ) := by
  simp only [circle, mem_filter, mem_map, mem_product, mem_Icc, gaussPair]
  exact ⟨And.right, fun h => ⟨⟨(z.re, z.im), ⟨
    ⟨by linarith [norm_sum z, sq_nonneg z.im, Int.le_self_sq (-z.re)],
      by linarith [norm_sum z, sq_nonneg z.im, Int.le_self_sq z.re]⟩,
    by linarith [norm_sum z, sq_nonneg z.re, Int.le_self_sq (-z.im)],
    by linarith [norm_sum z, sq_nonneg z.re, Int.le_self_sq z.im]⟩, rfl⟩, h⟩⟩

private theorem image_circle (q : GaussianInt) {p n : ℕ} (hp : 0 < p)
    (hq : q.norm = (p : ℤ)) :
    (circle n).image (q * ·) = (circle (p * n)).filter (q ∣ ·) := by
  ext z
  simp only [mem_image, mem_filter, mem_circle]
  exact ⟨fun ⟨w, hw, he⟩ => ⟨by rw [← he, Zsqrtd.norm_mul, hq, hw, Nat.cast_mul], ⟨w, he.symm⟩⟩,
    fun ⟨hz, w, he⟩ => ⟨w, by
      rw [he, Zsqrtd.norm_mul, hq, Nat.cast_mul] at hz
      exact mul_left_cancel₀ (by exact_mod_cast hp.ne') hz, he.symm⟩⟩

private theorem gauss_prime_of_norm (q : GaussianInt) {p : ℕ}
    (hp : p.Prime) (hq : q.norm = (p : ℤ)) : Prime q := by
  exact irreducible_iff_prime.mp
    ⟨fun h => (Nat.prime_iff_prime_int.mp hp).not_isUnit (hq ▸ (Zsqrtd.isUnit_iff_norm_isUnit q).mp h),
      fun {a b} h => by
        have hn : (p : ℤ) = a.norm * b.norm := by rw [← hq, h, Zsqrtd.norm_mul]
        exact ((Nat.prime_iff_prime_int.mp hp).irreducible.isUnit_or_isUnit hn).imp
          (Zsqrtd.isUnit_iff_norm_isUnit a).mpr (Zsqrtd.isUnit_iff_norm_isUnit b).mpr⟩

private theorem norm_dvd_of_dvd {q z : GaussianInt} (h : q ∣ z) :
    q.norm ∣ z.norm :=
  let ⟨w, hw⟩ := h
  ⟨w.norm, by rw [hw, Zsqrtd.norm_mul]⟩

private theorem star_not_dvd (q : GaussianInt) {p : ℕ}
    (hp : p.Prime) (hodd : p % 2 = 1) (hq : q.norm = (p : ℤ)) :
    ¬ star q ∣ q := by
  intro hd
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have ht : ¬ (p : ℤ) ∣ 2 := fun h => by
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp h)
    have := hp.two_le
    omega
  have hcast : ((2 * q.re : ℤ) : GaussianInt) = q + star q := by
    ext <;> simp [two_mul]
  have hra : (p : ℤ) ∣ (2 * q.re) * (2 * q.re) := by
    simpa only [Zsqrtd.norm_conj, hq, ← hcast, Zsqrtd.norm_intCast] using
      norm_dvd_of_dvd (dvd_add hd (dvd_refl (star q)))
  have ha : (p : ℤ) ∣ q.re :=
    (hpz.dvd_mul.mp ((hpz.dvd_mul.mp hra).elim id id)).resolve_left ht
  have hb : (p : ℤ) ∣ q.im := by
    have h := norm_sum q
    rw [hq, pow_two, pow_two] at h
    exact (hpz.dvd_mul.mp (show (p : ℤ) ∣ q.im * q.im by
      rw [show q.im * q.im = (p : ℤ) - q.re * q.re by linarith]
      exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_left ha _))).elim id id
  have hpp : (p : ℤ) * p ∣ (p : ℤ) := by
    have hs : q.re * q.re + q.im * q.im = (p : ℤ) := by
      simpa only [pow_two] using (norm_sum q).symm.trans hq
    have hdvd : (p : ℤ) * p ∣ q.re * q.re + q.im * q.im :=
      dvd_add (mul_dvd_mul ha ha) (mul_dvd_mul hb hb)
    rwa [hs] at hdvd
  exact hp.not_dvd_one ((Nat.mul_dvd_mul_iff_left hp.pos).mp
    (show p * p ∣ p * 1 by
      simpa using (Int.natCast_dvd_natCast.mp (show ((p * p : ℕ) : ℤ) ∣ (p : ℤ) by
        simpa only [Nat.cast_mul] using hpp))))

private theorem dvd_star_iff {a b : GaussianInt} : a ∣ star b ↔ star a ∣ b := by
  exact ⟨fun ⟨w, h⟩ => ⟨star w, by
    simpa only [star_star, star_mul'] using congrArg star h⟩,
    fun ⟨w, h⟩ => ⟨star w, by rw [h, star_mul', star_star]⟩⟩

private theorem natCast_eq_mul_star (q : GaussianInt) {p : ℕ}
    (hq : q.norm = (p : ℤ)) : (p : GaussianInt) = q * star q := by
  simpa only [hq, Int.cast_natCast] using Zsqrtd.norm_eq_mul_conj q

private theorem split_fiber (q : GaussianInt) {p n : ℕ}
    (hp : p.Prime) (hodd : p % 2 = 1) (hq : q.norm = (p : ℤ)) :
    (circle (p * n)).card + ((circle (p * n)).filter ((p : GaussianInt) ∣ ·)).card =
      (circle n).card + (circle n).card := by
  have hq' : (star q).norm = (p : ℤ) := (Zsqrtd.norm_conj q).trans hq
  have hq0 : q ≠ 0 := GaussianInt.norm_pos.mp (by rw [hq]; exact_mod_cast hp.pos)
  have hq'0 : star q ≠ 0 :=
    GaussianInt.norm_pos.mp (by rw [hq']; exact_mod_cast hp.pos)
  have hunion :
      (circle (p * n)).filter (q ∣ ·) ∪ (circle (p * n)).filter (star q ∣ ·) =
        circle (p * n) := by
    ext z
    simp only [mem_union, mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hz => ?_⟩
    have hz' : z * star z = (p : GaussianInt) * (n : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj, mem_circle.mp hz]
      push_cast
      rfl
    have hd : q ∣ z * star z := by
      rw [hz', natCast_eq_mul_star q hq, mul_assoc]
      exact dvd_mul_right _ _
    exact ((gauss_prime_of_norm q hp hq).dvd_mul.mp hd).elim
      (fun h => Or.inl ⟨hz, h⟩) (fun h => Or.inr ⟨hz, dvd_star_iff.mp h⟩)
  have hinter :
      (circle (p * n)).filter (q ∣ ·) ∩ (circle (p * n)).filter (star q ∣ ·) =
        (circle (p * n)).filter ((p : GaussianInt) ∣ ·) := by
    ext z
    simp only [mem_inter, mem_filter]
    rw [natCast_eq_mul_star q hq]
    exact ⟨fun ⟨⟨hz, w, hw⟩, _, hd⟩ => ⟨hz, by
      rw [hw] at hd
      obtain ⟨v, hv⟩ := ((gauss_prime_of_norm (star q) hp hq').dvd_mul.mp hd).resolve_left
        (star_not_dvd q hp hodd hq)
      exact ⟨v, by rw [hw, hv, mul_assoc]⟩⟩,
      fun ⟨hz, hd⟩ => ⟨⟨hz, (dvd_mul_right q (star q)).trans hd⟩,
        ⟨hz, (dvd_mul_left (star q) q).trans hd⟩⟩⟩
  have hc := card_union_add_card_inter ((circle (p * n)).filter (q ∣ ·))
    ((circle (p * n)).filter (star q ∣ ·))
  rwa [hunion, hinter, ← image_circle q hp.pos hq,
    ← image_circle (star q) hp.pos hq', card_image_of_injective _ (mul_right_injective₀ hq0),
    card_image_of_injective _ (mul_right_injective₀ hq'0)] at hc

private theorem count_split (q : GaussianInt) {p : ℕ}
    (hp : p.Prime) (hodd : p % 2 = 1) (hq : q.norm = (p : ℤ)) {n : ℕ}
    (hn : ¬ p ∣ n) (e : ℕ) :
    (circle (p ^ e * n)).card = (e + 1) * (circle n).card := by
  have hbase : ((circle (p * n)).filter ((p : GaussianInt) ∣ ·)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => hn ?_
    obtain ⟨hz, hd⟩ := mem_filter.mp hz
    have hd' := norm_dvd_of_dvd hd
    rw [Zsqrtd.norm_natCast, mem_circle.mp hz] at hd'
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp (by exact_mod_cast hd')
  have hstep (k : ℕ) :
      (circle (p * (p * k))).card + (circle k).card =
        (circle (p * k)).card + (circle (p * k)).card := by
    have hnCast : (p : GaussianInt).norm = ((p * p : ℕ) : ℤ) := by
      simp [Zsqrtd.norm_natCast]
    have hp0 : (p : GaussianInt) ≠ 0 :=
      GaussianInt.norm_pos.mp (by rw [hnCast]; exact_mod_cast Nat.mul_pos hp.pos hp.pos)
    have hi : ((circle (p * (p * k))).filter ((p : GaussianInt) ∣ ·)).card =
        (circle k).card := by
      rw [← mul_assoc, ← image_circle (p : GaussianInt) (Nat.mul_pos hp.pos hp.pos) hnCast,
        card_image_of_injective _ (mul_right_injective₀ hp0)]
    simpa only [hi] using (split_fiber q (n := p * k) hp hodd hq)
  refine Nat.twoStepInduction (by simp) ?_ (fun k hk hk' => ?_) e
  · have hfirst := split_fiber q (n := n) hp hodd hq
    rw [hbase, card_empty, add_zero] at hfirst
    simpa [two_mul] using hfirst
  · have hs := hstep (p ^ k * n)
    have he1 : p * (p ^ k * n) = p ^ (k + 1) * n := by rw [pow_succ', mul_assoc]
    have he2 : p * (p * (p ^ k * n)) = p ^ (k + 2) * n := by
      rw [he1, pow_succ' p (k + 1), mul_assoc]
    rw [he2, he1, hk, hk'] at hs
    simp only [Nat.add_mul, one_mul] at hs ⊢
    omega

private theorem circle_one_card : (circle 1).card = 4 := by
  have hset : circle 1 = ({⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩} : Finset GaussianInt) := by
    ext z
    simp only [mem_circle, Nat.cast_one, norm_sum, mem_insert, mem_singleton, Zsqrtd.ext_iff]
    change z.re ^ 2 + z.im ^ 2 = 1 ↔
      (z.re = 1 ∧ z.im = 0) ∨ (z.re = -1 ∧ z.im = 0) ∨
      (z.re = 0 ∧ z.im = 1) ∨ (z.re = 0 ∧ z.im = -1)
    constructor
    · intro hz
      have ha := abs_le_of_sq_le_sq' (a := z.re) (b := 1)
        (by nlinarith [sq_nonneg z.im, hz]) (by decide)
      have hb := abs_le_of_sq_le_sq' (a := z.im) (b := 1)
        (by nlinarith [sq_nonneg z.re, hz]) (by decide)
      obtain ⟨ha₁, ha₂⟩ := ha
      obtain ⟨hb₁, hb₂⟩ := hb
      interval_cases h₁ : z.re <;> interval_cases h₂ : z.im <;> norm_num at *
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩) <;> norm_num [ha, hb]
  rw [hset]
  decide

private theorem count_odd_circle {N : ℕ} (hN : N ≠ 0)
    (hp : ∀ p, p.Prime → p ∣ N → p % 4 = 1) :
    (circle N).card = 4 * N.divisors.card := by
  refine Nat.recOnPrimePow (motive := fun t => t ≠ 0 →
    (∀ p, p.Prime → p ∣ t → p % 4 = 1) → (circle t).card = 4 * t.divisors.card)
    (by simp) (by simp [circle_one_card]) ?_ N hN hp
  intro a p e hp hpa he ih hne hprime
  have hp4 : p % 4 = 1 := hprime p hp
    (dvd_mul_of_dvd_left (dvd_pow_self p he.ne') a)
  obtain ⟨x, y, hxy⟩ := @Nat.Prime.sq_add_sq p ⟨hp⟩ (by omega)
  let q : GaussianInt := ⟨(x : ℤ), (y : ℤ)⟩
  have hq : q.norm = (p : ℤ) := by
    rw [norm_sum]
    change (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = p
    exact_mod_cast hxy
  have hca : (circle a).card = 4 * a.divisors.card :=
    ih (right_ne_zero_of_mul hne) (fun r hr hd => hprime r hr (dvd_mul_of_dvd_right hd _))
  have hcop := (hp.coprime_iff_not_dvd.mpr hpa).pow_left e
  rw [count_split q hp (by omega) hq hpa e, hca, hcop.card_divisors_mul,
    Nat.divisors_prime_pow hp, card_map, card_range]
  ring

private theorem sq_mod_four (a : ℤ) : a ^ 2 % 4 = a % 2 := by
  have hm : (a % 4) % 2 = a % 2 := by omega
  rw [← hm, pow_two, Int.mul_emod]
  have h0 : 0 ≤ a % 4 := Int.emod_nonneg _ (by decide)
  have h4 : a % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  interval_cases a % 4 <;> decide

private theorem norm_mod_four (z : GaussianInt) :
    z.norm % 4 = z.re % 2 + z.im % 2 := by
  rw [norm_sum, Int.add_emod, sq_mod_four, sq_mod_four]
  omega

private theorem count_twice_circle (k : ℕ) : (circle (2 * k)).card = (circle k).card := by
  let q : GaussianInt := ⟨1, 1⟩
  have hq : q.norm = (2 : ℤ) := by decide
  have hq0 : q ≠ 0 := by decide
  have hfilter : circle (2 * k) = (circle (2 * k)).filter (q ∣ ·) := by
    apply (filter_eq_self.mpr ?_).symm
    intro z hz
    have hnorm := mem_circle.mp hz
    have hmod := norm_mod_four z
    push_cast at hnorm
    have hsame : z.re % 2 = z.im % 2 := by omega
    refine ⟨⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩, ?_⟩
    ext <;> simp [q, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  rw [hfilter, ← image_circle q (p := 2) (by decide) hq,
    card_image_of_injective _ (mul_right_injective₀ hq0)]

private def oddImag (N : ℕ) : Finset GaussianInt :=
  (circle N).filter fun z => z.im % 2 = 1

private def positiveImag (N : ℕ) : Finset GaussianInt :=
  (oddImag N).filter fun z => 0 < z.im

private def quadrant (N : ℕ) : Finset GaussianInt :=
  (positiveImag N).filter fun z => 0 < z.re

private theorem count_halves {α : Type} {s : Finset α} {P : α → Prop} [DecidablePred P]
    (f : α → α) (hi : Function.Involutive f) (hf : ∀ z ∈ s, f z ∈ s)
    (hflip : ∀ z ∈ s, P (f z) ↔ ¬ P z) :
    s.card = 2 * (s.filter P).card := by
  have hb : (s.filter P).card = (s.filter fun a => ¬ P a).card :=
    card_bij (fun a _ => f a) (fun a ha => by
      obtain ⟨hs, ha'⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hf a hs, fun h => (hflip a hs).mp h ha'⟩)
      (fun _ _ _ _ h => hi.injective h) (fun b hb => by
        obtain ⟨hs, hb'⟩ := mem_filter.mp hb
        exact ⟨f b, mem_filter.mpr ⟨hf b hs, (hflip b hs).mpr hb'⟩, hi b⟩)
  have hs := card_filter_add_card_filter_not (s := s) P
  omega

private theorem coord_bounds {n m : ℕ} (hm : m ≠ 0) (hn : m ^ 2 / 2 < n)
    {z : GaussianInt} (hz : z.norm = ((n ^ 2 + m ^ 2 : ℕ) : ℤ)) :
    (|z.re| ≤ (n : ℤ) ∧ |z.im| ≤ (n : ℤ)) ∧ z.re ≠ 0 := by
  push_cast at hz
  have hmPos : 0 < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hmBound : (m : ℤ) ^ 2 < 2 * (n : ℤ) := by
    exact_mod_cast (show m ^ 2 < 2 * n by omega)
  have hu : (n : ℤ) ^ 2 < z.norm := by nlinarith
  have hv : z.norm < ((n : ℤ) + 1) ^ 2 := by nlinarith
  have hl (a : ℤ) (ha : a ^ 2 ≤ z.norm) : |a| ≤ (n : ℤ) := by
    by_contra! he
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℤ) + 1)
      (show (n : ℤ) + 1 ≤ |a| by omega) 2
    rw [sq_abs] at hs
    omega
  have hx := hl z.re (by linarith [norm_sum z, sq_nonneg z.im])
  have hy := hl z.im (by linarith [norm_sum z, sq_nonneg z.re])
  refine ⟨⟨hx, hy⟩, fun he => ?_⟩
  have hs := pow_le_pow_left₀ (abs_nonneg z.im) hy 2
  rw [sq_abs] at hs
  have hz' := norm_sum z
  simp only [he, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hz'
  linarith

private theorem count_quadrant {n m : ℕ} (hm : m ≠ 0) (hn : m ^ 2 / 2 < n) :
    (oddImag (n ^ 2 + m ^ 2)).card = 4 * (quadrant (n ^ 2 + m ^ 2)).card := by
  let N := n ^ 2 + m ^ 2
  have hv : (oddImag N).card = 2 * (positiveImag N).card := by
    apply count_halves star star_star
    · intro z hz
      simp only [oddImag, mem_filter, mem_circle, Zsqrtd.norm_conj, Zsqrtd.im_star] at hz ⊢
      exact ⟨hz.1, by omega⟩
    · intro z hz
      simp only [oddImag, mem_filter] at hz
      simp only [Zsqrtd.im_star]
      omega
  let flip (z : GaussianInt) : GaussianInt := ⟨-z.re, z.im⟩
  have hh : (positiveImag N).card = 2 * (quadrant N).card := by
    refine count_halves flip (fun z => by ext <;> simp [flip]) ?_ ?_
    · intro z hz
      simpa only [positiveImag, oddImag, mem_filter, mem_circle, norm_sum, flip,
        Zsqrtd.re, Zsqrtd.im, neg_sq] using hz
    · intro z hz
      have hnorm := mem_circle.mp (mem_filter.mp (mem_filter.mp hz).1).1
      have hne := (coord_bounds hm hn hnorm).2
      change 0 < -z.re ↔ ¬ 0 < z.re
      omega
  change (oddImag N).card = 4 * (quadrant N).card
  omega

private theorem count_odd_orientation {N : ℕ} (hN : ((N : ℤ) % 4) = 1) :
    (circle N).card = 2 * (oddImag N).card := by
  let swap (z : GaussianInt) : GaussianInt := ⟨z.im, z.re⟩
  refine count_halves swap (fun _ => rfl) (fun z hz => ?_) (fun z hz => ?_)
  · simpa only [mem_circle, norm_sum, swap, Zsqrtd.re, Zsqrtd.im, add_comm] using hz
  · have he := norm_mod_four z
    rw [mem_circle.mp hz, hN] at he
    change z.re % 2 = 1 ↔ ¬ z.im % 2 = 1
    omega

private theorem even_orientation {N : ℕ} (hN : ((N : ℤ) % 4) = 2) :
    oddImag N = circle N := by
  refine filter_eq_self.mpr fun z hz => ?_
  have he := norm_mod_four z
  rw [mem_circle.mp hz, hN] at he
  omega

private theorem solutions_quadrant {n m : ℕ} (hm : m ≠ 0) (hmOdd : m % 2 = 1)
    (hn : m ^ 2 / 2 < n) :
    (solutions n m).card = (quadrant (n ^ 2 + m ^ 2)).card := by
  let f (xy : ℕ × ℕ) : GaussianInt := ⟨xy.1, 2 * (xy.2 : ℤ) + m⟩
  have hmo : (m : ℤ) % 2 = 1 := by exact_mod_cast hmOdd
  have hmp : 0 < (m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  refine card_bij (fun xy _ => f xy) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    have he : (n : ℤ) ^ 2 = (x : ℤ) ^ 2 + 4 * (y : ℤ) * ((y : ℤ) + m) := by
      exact_mod_cast mem_solutions_sum.mp hxy
    have hg : (f (x, y)).norm = ((n ^ 2 + m ^ 2 : ℕ) : ℤ) := by
      rw [norm_sum]
      change (x : ℤ) ^ 2 + (2 * (y : ℤ) + m) ^ 2 = ((n ^ 2 + m ^ 2 : ℕ) : ℤ)
      push_cast
      nlinarith
    have hx := (coord_bounds hm hn hg).2
    simp only [quadrant, positiveImag, oddImag, mem_filter, mem_circle]
    refine ⟨⟨⟨hg, ?_⟩, ?_⟩, ?_⟩
    · change (2 * (y : ℤ) + m) % 2 = 1
      omega
    · change 0 < 2 * (y : ℤ) + m
      omega
    · change (x : ℤ) ≠ 0 at hx
      change 0 < (x : ℤ)
      omega
  · intro a _ b _ hab
    apply Prod.ext
    · have h := congrArg Zsqrtd.re hab
      change (a.1 : ℤ) = (b.1 : ℤ) at h
      exact_mod_cast h
    · have h := congrArg Zsqrtd.im hab
      change 2 * (a.2 : ℤ) + m = 2 * (b.2 : ℤ) + m at h
      omega
  · intro z hz
    simp only [quadrant, positiveImag, oddImag, mem_filter, mem_circle] at hz
    obtain ⟨⟨⟨hg, hodd⟩, hiv⟩, hrv⟩ := hz
    have hr := (coord_bounds hm hn hg).1.1
    have hrs := pow_le_pow_left₀ (abs_nonneg z.re) hr 2
    rw [sq_abs] at hrs
    have he : (n : ℤ) ^ 2 + (m : ℤ) ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_pow] using hg.symm.trans (norm_sum z)
    have hv : (m : ℤ) ≤ z.im :=
      le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hiv.le (by linarith)
    let x := z.re.toNat
    let y := ((z.im - (m : ℤ)) / 2).toNat
    have hx : (x : ℤ) = z.re := Int.toNat_of_nonneg hrv.le
    have hy : (y : ℤ) = (z.im - (m : ℤ)) / 2 := Int.toNat_of_nonneg (by omega)
    have hY : 2 * (y : ℤ) + m = z.im := by omega
    refine ⟨(x, y), mem_solutions_iff.mpr ?_, ?_⟩
    · rw [← hx, ← hY] at he
      nlinarith
    · exact Zsqrtd.ext_iff.mpr ⟨hx, hY⟩

private theorem odd_prime_factors_split {N : ℕ} (hodd : N % 2 = 1)
    (hN : ∀ p, p.Prime → p ∣ N → p % 4 ≠ 3) :
    ∀ p, p.Prime → p ∣ N → p % 4 = 1 := by
  intro p hp hd
  rcases hp.eq_two_or_odd with rfl | hoddp
  · exact False.elim (by have h := Nat.mod_eq_zero_of_dvd hd; omega)
  · have h := hN p hp hd
    omega

private theorem count_original {n m : ℕ} (hm : m ≠ 0) (hmOdd : m % 2 = 1)
    (hN : ∀ p, p.Prime → p ∣ n ^ 2 + m ^ 2 → p % 4 ≠ 3)
    (hn : m ^ 2 / 2 < n) :
    (n ^ 2 + m ^ 2).divisors.card = 2 * (solutions n m).card := by
  let N := n ^ 2 + m ^ 2
  change N.divisors.card = 2 * (solutions n m).card
  have hpos : N ≠ 0 := by
    dsimp [N]
    positivity
  have hMI : (N : ℤ) % 4 = (n : ℤ) % 2 + (m : ℤ) % 2 := by
    simpa only [norm_sum, Zsqrtd.re, Zsqrtd.im, N, Nat.cast_add, Nat.cast_pow] using
      norm_mod_four (⟨(n : ℤ), (m : ℤ)⟩ : GaussianInt)
  have hMd : N % 4 = n % 2 + 1 := by
    have h : N % 4 = n % 2 + m % 2 := by exact_mod_cast hMI
    simpa only [hmOdd] using h
  have hq := count_quadrant hm hn
  have hs := solutions_quadrant hm hmOdd hn
  change (oddImag N).card = 4 * (quadrant N).card at hq
  change (solutions n m).card = (quadrant N).card at hs
  by_cases hnEven : n % 2 = 0
  · have hmod : N % 4 = 1 := by omega
    have hcount := count_odd_orientation (N := N) (by exact_mod_cast hmod)
    have hc := count_odd_circle hpos (odd_prime_factors_split (by omega) hN)
    omega
  · have hmod : N % 4 = 2 := by omega
    have hOrientation := even_orientation (N := N) (by exact_mod_cast hmod)
    rw [hOrientation] at hq
    let k := N / 2
    have hNk : N = 2 * k := by dsimp [k]; omega
    have hkOdd : k % 2 = 1 := by dsimp [k]; omega
    have hk0 : k ≠ 0 := by omega
    have hkPrime : ∀ p, p.Prime → p ∣ k → p % 4 ≠ 3 := by
      intro p hp hd
      apply hN p hp
      change p ∣ N
      rw [hNk]
      exact dvd_mul_of_dvd_right hd 2
    have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr
      (by simp [Nat.dvd_iff_mod_eq_zero, hkOdd])
    have hd := hcop.card_divisors_mul
    have hd2 : (2 : ℕ).divisors.card = 2 := by decide
    rw [hd2] at hd
    have hc := count_odd_circle hk0 (odd_prime_factors_split hkOdd hkPrime)
    have hR : (circle N).card = 4 * k.divisors.card :=
      (congrArg (fun t => (circle t).card) hNk).trans ((count_twice_circle k).trans hc)
    have h4 : 4 * (solutions n m).card = 4 * k.divisors.card :=
      (congrArg (4 * ·) hs).trans (hq.symm.trans hR)
    have heq := mul_left_cancel₀ (by decide : (4 : ℕ) ≠ 0) h4
    rw [hNk, heq]
    exact hd

private theorem inert_dvd_coordinates {n m p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hd : p ∣ n ^ 2 + m ^ 2) : p ∣ n ∧ p ∣ m := by
  let z : GaussianInt := ⟨(n : ℤ), (m : ℤ)⟩
  have hn : z.norm = ((n ^ 2 + m ^ 2 : ℕ) : ℤ) := by
    simp only [z, norm_sum, Nat.cast_add, Nat.cast_pow]
  have hprod : z * star z = ((n ^ 2 + m ^ 2 : ℕ) : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn, Int.cast_natCast]
  have hcast : (p : GaussianInt) ∣ z * star z := by
    obtain ⟨a, ha⟩ := hd
    rw [hprod, ha, Nat.cast_mul]
    exact dvd_mul_right _ _
  have hpG := @GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p ⟨hp⟩ hp3
  have hz : (p : GaussianInt) ∣ z := (hpG.dvd_mul.mp hcast).elim id fun h => by
    simpa only [star_natCast] using dvd_star_iff.mp h
  obtain ⟨hx, hy⟩ := (Zsqrtd.intCast_dvd (p : ℤ) z).mp
    (by simpa only [Int.cast_natCast] using hz)
  exact ⟨Int.natCast_dvd_natCast.mp hx, Int.natCast_dvd_natCast.mp hy⟩

/-- For odd `m`, it suffices that `n` and `m` have no common prime congruent to `3` modulo `4`. -/
theorem divisor_count_eq_twice_solutions_of_no_common_inert {n m : ℕ}
    (hm : 0 < m) (hmOdd : m % 2 = 1)
    (hprime : ∀ p, p.Prime → p % 4 = 3 → ¬ (p ∣ n ∧ p ∣ m))
    (hn : m ^ 2 / 2 < n) :
    (n ^ 2 + m ^ 2).divisors.card = 2 * (solutions n m).card :=
  count_original hm.ne' hmOdd (fun p hp hd h3 => hprime p hp h3 (inert_dvd_coordinates hp h3 hd)) hn

/-- The divisor identity conjectured in MathOverflow question 516332. -/
theorem divisor_count_eq_twice_solutions {n m : ℕ} (hm : 0 < m)
    (hprime : ∀ p, p.Prime → p ∣ m → p % 4 = 1) (hn : m ^ 2 / 2 < n) :
    (n ^ 2 + m ^ 2).divisors.card = 2 * (solutions n m).card := by
  refine divisor_count_eq_twice_solutions_of_no_common_inert hm ?_ ?_ hn
  · have h : ¬ 2 ∣ m := fun hd => by have := hprime 2 Nat.prime_two hd; norm_num at this
    simpa [Nat.dvd_iff_mod_eq_zero, Nat.mod_two_ne_zero] using h
  · intro p hp h3 hd
    have h1 := hprime p hp hd.2
    omega

end

end Mo516332

end
