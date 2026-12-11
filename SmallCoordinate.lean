module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conic

@[expose] public section

namespace Mo516332

open Finset
open scoped BigOperators

/-- Heights in one family indexed by half the increase in the first coordinate. -/
def offsetHeights (m k a : ℕ) : Finset ℕ :=
  (range (m ^ 2 + 1)).filter fun n =>
    k ≤ n ∧ ∃ v ∈ range m, v % 2 = 1 ∧ 4 * a * (n + a) + v ^ 2 = m ^ 2

/-- Heights admitting an odd second coordinate smaller than the starting coordinate. -/
def deficientHeights (m k : ℕ) : Finset ℕ :=
  (range (m ^ 2 + 1)).filter fun n =>
    k ≤ n ∧ ∃ v ∈ range m, v % 2 = 1 ∧
      ∃ u ∈ range (n + m + 1), u ^ 2 + v ^ 2 = n ^ 2 + m ^ 2

private theorem first_coordinate_le {n m u v : ℕ} (he : u ^ 2 + v ^ 2 = n ^ 2 + m ^ 2) :
    u ≤ n + m := by
  have hmul := Nat.zero_le (n * m)
  apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
  nlinarith only [he, Nat.zero_le (v ^ 2), hmul]

/-- The finite height bound in the definition retains every omitted representation. -/
theorem mem_deficientHeights {n m k : ℕ} :
    n ∈ deficientHeights m k ↔ k ≤ n ∧
      ∃ u v : ℕ, v < m ∧ v % 2 = 1 ∧ u ^ 2 + v ^ 2 = n ^ 2 + m ^ 2 := by
  simp only [deficientHeights, mem_filter, mem_range]
  constructor
  · rintro ⟨_, hk, v, hm, ho, u, _, he⟩
    exact ⟨hk, u, v, hm, ho, he⟩
  · rintro ⟨hk, u, v, hm, ho, he⟩
    have hvm := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mpr hm
    have hnu : n < u := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by omega)
    have hu : (n + 1) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (Nat.zero_le _) hnu 2
    have hn : n < m ^ 2 + 1 := by
      nlinarith only [hu, he, Nat.zero_le (v ^ 2)]
    exact ⟨hn, hk, v, hm, ho, u, Nat.lt_succ_of_le (first_coordinate_le he), he⟩

private theorem mem_offsetHeights {n m k a : ℕ} (ha : 0 < a) :
    n ∈ offsetHeights m k a ↔ k ≤ n ∧
      ∃ v < m, v % 2 = 1 ∧ 4 * a * (n + a) + v ^ 2 = m ^ 2 := by
  simp only [offsetHeights, mem_filter, mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨_, v, _, _, he⟩ := h
  have hn : n ≤ 4 * a * (n + a) := by
    calc
      n ≤ 1 * (n + a) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem square_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt n (by decide : 0 < 2)
  interval_cases n % 2 <;> decide

private theorem offset_exists {n m u v : ℕ} (hm : m % 2 = 1)
    (hvm : v < m) (hvo : v % 2 = 1)
    (he : u ^ 2 + v ^ 2 = n ^ 2 + m ^ 2) :
    ∃ a > 0, 4 * a * (n + a) + v ^ 2 = m ^ 2 := by
  have hsq := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mpr hvm
  have hun : n < u := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by omega)
  have hmod := congrArg (· % 2) he
  rw [Nat.add_mod (u ^ 2) (v ^ 2), Nat.add_mod (n ^ 2) (m ^ 2)] at hmod
  simp only [square_mod_two, hvo, hm] at hmod
  have hp : u % 2 = n % 2 := by omega
  let a := (u - n) / 2
  have haa : u = n + 2 * a := by dsimp [a]; omega
  refine ⟨a, by omega, ?_⟩
  rw [haa] at he
  nlinarith only [he]

/-- Every small-coordinate deficit above the cutoff belongs to a bounded set of
offset families. The reverse inclusion supplies an actual square representation. -/
theorem deficientHeights_eq_biUnion (m k B : ℕ) (hm : m % 2 = 1)
    (hcut : m ^ 2 ≤ 4 * (B + 1) * k) :
    deficientHeights m k = (Icc 1 B).biUnion (offsetHeights m k) := by
  ext n
  rw [mem_deficientHeights, mem_biUnion]
  constructor
  · rintro ⟨hkn, u, v, hv, hvo, he⟩
    obtain ⟨a, ha, hw⟩ := offset_exists hm hv hvo he
    have hab : a ≤ B := by
      by_contra! hab
      have hka : k < n + a := by omega
      have hge : m ^ 2 < 4 * a * (n + a) := calc
        _ ≤ 4 * (B + 1) * k := hcut
        _ ≤ 4 * a * k := by gcongr; omega
        _ < 4 * a * (n + a) := Nat.mul_lt_mul_of_pos_left hka (by positivity)
      omega
    exact ⟨a, mem_Icc.mpr ⟨ha, hab⟩, (mem_offsetHeights ha).mpr ⟨hkn, v, hv, hvo, hw⟩⟩
  · rintro ⟨a, hA, hf⟩
    obtain ⟨hkn, v, hv, hvo, hw⟩ := (mem_offsetHeights (mem_Icc.mp hA).1).mp hf
    exact ⟨hkn, n + 2 * a, v, hv, hvo, by nlinarith only [hw]⟩

private theorem offset_factor {m v t : ℕ} (h : v + 2 * t = m) :
    4 * (t * (m - t)) + v ^ 2 = m ^ 2 := by
  have ht : m - t = v + t := by omega
  rw [ht, ← h]
  ring

/-- Each offset-family size is the count in a one-dimensional divisibility test. -/
theorem offsetHeights_card (m k a : ℕ) (hm : m % 2 = 1) (ha : 0 < a) :
    (offsetHeights m k a).card =
      ((Icc 1 (m / 2)).filter fun t => a ∣ t * (m - t) ∧
        a * (k + a) ≤ t * (m - t)).card := by
  let admissible := (Icc 1 (m / 2)).filter fun t => a ∣ t * (m - t) ∧
    a * (k + a) ≤ t * (m - t)
  let f (t : ℕ) := t * (m - t) / a - a
  have hdata {t : ℕ} (ht : t ∈ admissible) :
      k ≤ f t ∧ 4 * a * (f t + a) + (m - 2 * t) ^ 2 = m ^ 2 := by
    obtain ⟨ht, hdiv, hcut⟩ := mem_filter.mp ht
    have hbound := (mem_Icc.mp ht).2
    have hq : k + a ≤ t * (m - t) / a :=
      (Nat.le_div_iff_mul_le ha).mpr (by simpa only [mul_comm (k + a) a] using hcut)
    have he : f t + a = t * (m - t) / a := by
      unfold f
      exact Nat.sub_add_cancel (by omega)
    refine ⟨by omega, ?_⟩
    rw [mul_assoc, he, mul_comm a, Nat.div_mul_cancel hdiv]
    exact offset_factor (by omega)
  change _ = admissible.card
  symm
  refine card_bij (fun t _ => f t) ?_ ?_ ?_
  · intro t ht
    have ht' := mem_Icc.mp (mem_filter.mp ht).1
    have he := hdata ht
    exact (mem_offsetHeights ha).mpr ⟨he.1, m - 2 * t, by omega, by omega, he.2⟩
  · intro t ht t' ht' he
    have ht₁ := mem_Icc.mp (mem_filter.mp ht).1
    have ht₂ := mem_Icc.mp (mem_filter.mp ht').1
    have h₁ := (hdata ht).2
    have h₂ := (hdata ht').2
    rw [he] at h₁
    have hsq : (m - 2 * t) ^ 2 = (m - 2 * t') ^ 2 := by omega
    have huv := (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hsq
    omega
  · intro n hn
    obtain ⟨hn, v, hvm, hvo, he⟩ := (mem_offsetHeights ha).mp hn
    let t := (m - v) / 2
    have hmv : v + 2 * t = m := by dsimp [t]; omega
    have hf := offset_factor hmv
    have he' : 4 * (a * (n + a)) + v ^ 2 = m ^ 2 := by rwa [← mul_assoc]
    have htn : a * (n + a) = t * (m - t) := by omega
    refine ⟨t, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      ⟨n + a, htn.symm⟩, ?_⟩, ?_⟩
    · rw [← htn]
      exact Nat.mul_le_mul_left _ (by omega)
    · unfold f
      rw [← htn, Nat.mul_div_cancel_left _ ha]
      omega

private def conicConstant (m a b : ℕ) : ℤ :=
  ((b : ℤ) - a) * ((m : ℤ) ^ 2 + 4 * a * b)

private def conicCoordinates (m a b : ℕ) : Finset ℕ :=
  (range m).filter fun w => ∃ v ∈ range m, 0 < v ∧
    (b : ℤ) * (v : ℤ) ^ 2 - (a : ℤ) * (w : ℤ) ^ 2 = conicConstant m a b

private theorem card_conicCoordinates_le {m a b h : ℕ} (ha : 0 < a) (hab : a < b)
    (hh : 0 < h) (hs : a * h ^ 3 < m) :
    (conicCoordinates m a b).card ≤ 2 * (m / h + 1) := by
  let s := conicCoordinates m a b
  refine (card_le_mul_card_image_of_maps_to (s := s) (t := range (m / h + 1))
    (f := fun w => w / h) (fun w hw => ?_) 2 (fun j _ => ?_)).trans (by simp)
  · have hwm := mem_range.mp (mem_filter.mp hw).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hwm.le))
  · by_contra! hcard
    let bucket := s.filter (fun w => w / h = j)
    have hlen : 2 < (bucket.sort (· ≤ ·)).length := by simpa [bucket] using hcard
    let x := (bucket.sort (· ≤ ·))[0]
    let y := (bucket.sort (· ≤ ·))[1]
    let z := (bucket.sort (· ≤ ·))[2]
    have hxy : x < y := List.pairwise_iff_getElem.mp (Finset.sortedLT_sort bucket).pairwise _ _ _ _ (by decide)
    have hyz : y < z := List.pairwise_iff_getElem.mp (Finset.sortedLT_sort bucket).pairwise _ _ _ _ (by decide)
    have mem {q : ℕ} (hq : q < (bucket.sort (· ≤ ·)).length) : (bucket.sort (· ≤ ·))[q] ∈ bucket :=
      (mem_sort (· ≤ ·)).mp (List.getElem_mem (l := bucket.sort (· ≤ ·)) (n := q) hq)
    obtain ⟨hx, hjx⟩ := mem_filter.mp (mem (q := 0) (by omega))
    obtain ⟨hy, _⟩ := mem_filter.mp (mem (q := 1) (by omega))
    obtain ⟨hz, hjz⟩ := mem_filter.mp (mem (q := 2) (by omega))
    have bounds {w : ℕ} (hw : w / h = j) : j * h ≤ w ∧ w < j * h + h := by
      have hd := Nat.mod_add_div w h
      rw [hw, mul_comm h j] at hd
      have hmod := Nat.mod_lt w hh
      omega
    have hspan : (z : ℤ) - x < (h : ℤ) := by
      have hz' : z < x + h := by have := (bounds hjx).1; have := (bounds hjz).2; omega
      have hcast : (z : ℤ) < (x : ℤ) + h := by exact_mod_cast hz'
      omega
    obtain ⟨v₁, _, hv₁, h₁⟩ := (mem_filter.mp hx).2
    obtain ⟨v₂, _, hv₂, h₂⟩ := (mem_filter.mp hy).2
    obtain ⟨v₃, _, hv₃, h₃⟩ := (mem_filter.mp hz).2
    have hm : 0 < (m : ℤ) := by exact_mod_cast (show 0 < m by omega)
    have hb : 0 < b := by omega
    have hconstant : (m : ℤ) ^ 2 ≤ conicConstant m a b := by
      have hab' : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
      unfold conicConstant
      calc
        (m : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 + 4 * a * b := le_add_of_nonneg_right (by positivity)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by omega)
    have hd := conic_span (by exact_mod_cast ha) (by exact_mod_cast hb) hm hconstant
      (by exact_mod_cast hv₁) (by exact_mod_cast hv₂) (by exact_mod_cast hv₃)
      (Int.natCast_nonneg _) (show (x : ℤ) < (y : ℤ) by exact_mod_cast hxy)
      (show (y : ℤ) < (z : ℤ) by exact_mod_cast hyz) h₁ h₂ h₃
    have hspan' : 0 ≤ (z : ℤ) - x := by exact sub_nonneg.mpr (by exact_mod_cast (hxy.trans hyz).le)
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hspan' hspan.le 3)
      (Int.natCast_nonneg a)
    have hs' : (a : ℤ) * (h : ℤ) ^ 3 < m := by exact_mod_cast hs
    exact hs'.not_ge (hd.trans hu)

private theorem card_offset_inter_le {m k a b h : ℕ} (ha : 0 < a) (hab : a < b)
    (hh : 0 < h) (hs : a * h ^ 3 < m) :
    (offsetHeights m k a ∩ offsetHeights m k b).card ≤ 2 * (m / h + 1) := by
  have hb : 0 < b := by omega
  let f (n : ℕ) := Nat.sqrt (m ^ 2 - 4 * b * (n + b))
  have get {n : ℕ} (hn : n ∈ offsetHeights m k b) :
      f n < m ∧ 4 * b * (n + b) + (f n) ^ 2 = m ^ 2 := by
    obtain ⟨_, w, hw, _, he⟩ := (mem_offsetHeights hb).mp hn
    have hsqrt : f n = w := by
      unfold f
      rw [show m ^ 2 - 4 * b * (n + b) = w ^ 2 by omega, Nat.sqrt_eq']
    simpa only [hsqrt] using And.intro hw he
  refine (card_le_card_of_injOn f
    (s := offsetHeights m k a ∩ offsetHeights m k b) (t := conicCoordinates m a b) ?_ ?_).trans
      (card_conicCoordinates_le ha hab hh hs)
  · intro n hn
    obtain ⟨hna, hnb⟩ := mem_inter.mp hn
    obtain ⟨_, v, hv, hvodd, he⟩ := (mem_offsetHeights ha).mp hna
    obtain ⟨hw, hf⟩ := get hnb
    have h1 : 4 * (a : ℤ) * (n + a) + (v : ℤ) ^ 2 = (m : ℤ) ^ 2 := by exact_mod_cast he
    have h2 : 4 * (b : ℤ) * (n + b) + (f n : ℤ) ^ 2 = (m : ℤ) ^ 2 := by exact_mod_cast hf
    refine mem_filter.mpr ⟨mem_range.mpr hw, v, mem_range.mpr hv, by omega, ?_⟩
    unfold conicConstant
    linear_combination (b : ℤ) * h1 - (a : ℤ) * h2
  · intro n hn n' hn' he
    have h1 := (get (mem_inter.mp hn).2).2
    have h2 := (get (mem_inter.mp hn').2).2
    rw [he] at h1
    have h3 : 4 * b * (n + b) = 4 * b * (n' + b) := by omega
    have hk : 4 * b ≠ 0 := by positivity
    have h4 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h3
    omega

private theorem sum_card_le_union_add {s : Finset ℕ} {family : ℕ → Finset ℕ} {U : ℕ}
    (hpair : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (family a ∩ family b).card ≤ U) :
    (∑ a ∈ s, (family a).card) ≤ (s.biUnion family).card + s.card ^ 2 * U := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hinner := ih (fun x hx y hy hne => hpair x (mem_insert_of_mem hx)
      y (mem_insert_of_mem hy) hne)
    have hi : (family a ∩ s.biUnion family).card ≤ s.card * U := by
      rw [inter_biUnion]
      exact card_biUnion_le_card_mul s _ U fun x hx =>
        hpair a (mem_insert_self a s) x (mem_insert_of_mem hx)
          (fun he => ha (he ▸ hx))
    have hu := card_union_add_card_inter (family a) (s.biUnion family)
    rw [sum_insert ha, biUnion_insert, card_insert_of_notMem ha]
    have hg : s.card ^ 2 * U + s.card * U ≤ (s.card + 1) ^ 2 * U := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    omega

/-- The number of distinct large deficit heights differs from the sum of the
offset-family sizes by at most the stated geometric error. -/
theorem deficientHeights_count (m k B h : ℕ) (hm : m % 2 = 1)
    (hcut : m ^ 2 ≤ 4 * (B + 1) * k) (hh : 0 < h) (hs : B * h ^ 3 < m) :
    (deficientHeights m k).card ≤ ∑ a ∈ Icc 1 B, (offsetHeights m k a).card ∧
      (∑ a ∈ Icc 1 B, (offsetHeights m k a).card) ≤
        (deficientHeights m k).card + B ^ 2 * (2 * (m / h + 1)) := by
  rw [deficientHeights_eq_biUnion m k B hm hcut]
  refine ⟨card_biUnion_le, ?_⟩
  have hpair (a b : ℕ) (haa : a ∈ Icc 1 B) (hbb : b ∈ Icc 1 B) (hne : a ≠ b) :
      (offsetHeights m k a ∩ offsetHeights m k b).card ≤ 2 * (m / h + 1) := by
    have ha := mem_Icc.mp haa
    have hb := mem_Icc.mp hbb
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact card_offset_inter_le ha.1 hab hh ((Nat.mul_le_mul_right _ ha.2).trans_lt hs)
    · rw [inter_comm]
      exact card_offset_inter_le hb.1 hba hh ((Nat.mul_le_mul_right _ hb.2).trans_lt hs)
  simpa [Nat.card_Icc] using sum_card_le_union_add (fun a ha b hb hne => hpair a b ha hb hne)

/-- Heights at which the circle has an axis representation. -/
def squareHeights (m k : ℕ) : Finset ℕ :=
  (range (m ^ 2 + 1)).filter fun n =>
    k ≤ n ∧ (n ^ 2 + m ^ 2).sqrt ^ 2 = n ^ 2 + m ^ 2

private def squareGap (m n : ℕ) : ℕ := (n ^ 2 + m ^ 2).sqrt - n

private theorem square_gap_mul {m n : ℕ} (hm : 0 < m)
    (he : (n ^ 2 + m ^ 2).sqrt ^ 2 = n ^ 2 + m ^ 2) :
    0 < squareGap m n ∧ squareGap m n * (2 * n + squareGap m n) = m ^ 2 := by
  let q := (n ^ 2 + m ^ 2).sqrt
  have hp : 0 < m ^ 2 := by positivity
  have hq : n < q := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by
    change n ^ 2 < (n ^ 2 + m ^ 2).sqrt ^ 2
    omega)
  have hsub : q = n + squareGap m n := by unfold squareGap; omega
  have hqSq : q ^ 2 = n ^ 2 + m ^ 2 := he
  rw [hsub] at hqSq
  exact ⟨by omega, by nlinarith only [hqSq]⟩

/-- The finite height bound retains all possible square norms when `m` is positive. -/
theorem mem_squareHeights {n m k : ℕ} (hm : 0 < m) :
    n ∈ squareHeights m k ↔ k ≤ n ∧ (n ^ 2 + m ^ 2).sqrt ^ 2 = n ^ 2 + m ^ 2 := by
  simp only [squareHeights, mem_filter, mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨hd, he⟩ := square_gap_mul hm h.2
  have hle : n ≤ squareGap m n * (2 * n + squareGap m n) := calc
    n ≤ 1 * (2 * n + squareGap m n) := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ hd
  omega

/-- The square norm heights in the tail inject into bounded positive divisors of `m²`. -/
theorem squareHeights_card_le {m k C : ℕ} (hm : 0 < m) (hcut : m ^ 2 ≤ 2 * (C + 1) * k) :
    (squareHeights m k).card ≤ C := by
  have hmap : Set.MapsTo (squareGap m) (squareHeights m k) (Icc 1 C : Finset ℕ) := by
    intro n hn
    have hmem := (mem_squareHeights hm).mp hn
    obtain ⟨hd, he⟩ := square_gap_mul hm hmem.2
    refine mem_Icc.mpr ⟨hd, ?_⟩
    by_contra! hbig
    have hnk : 2 * k < 2 * n + squareGap m n := by omega
    have hge : m ^ 2 < squareGap m n * (2 * n + squareGap m n) := calc
      _ ≤ 2 * (C + 1) * k := hcut
      _ = (C + 1) * (2 * k) := by ring
      _ ≤ squareGap m n * (2 * k) := Nat.mul_le_mul_right _ hbig
      _ < _ := Nat.mul_lt_mul_of_pos_left hnk hd
    omega
  have hinj : (squareHeights m k : Set ℕ).InjOn (squareGap m) := by
    intro n hn n' hn' he
    obtain ⟨hp, h₁⟩ := square_gap_mul hm ((mem_squareHeights hm).mp hn).2
    have h₂ := (square_gap_mul hm ((mem_squareHeights hm).mp hn').2).2
    rw [← he] at h₂
    have heq := Nat.eq_of_mul_eq_mul_left hp (h₁.trans h₂.symm)
    omega
  simpa [Nat.card_Icc] using card_le_card_of_injOn (squareGap m) hmap hinj

end Mo516332

end
