module

public import FixFree.PalCapacityStrict
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


namespace FixFree

open Finset
open Filter Topology

noncomputable def palMassMajorant (q n : ℕ) : ℝ :=
  ((q : ℝ)^2)⁻¹ * ((q : ℝ)⁻¹)^(n / 2)

theorem palMassMajorant_summable {q : ℕ} (hq : 2 ≤ q) :
    Summable (palMassMajorant q) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hr : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hr1 : (q : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one₀ (by positivity)]
    exact hqR
  have hg : Summable (fun k : ℕ => ((q : ℝ)^2)⁻¹ * ((q : ℝ)⁻¹)^k) :=
    (summable_geometric_of_lt_one hr hr1).mul_left (((q : ℝ)^2)⁻¹)
  have he : Summable (fun k : ℕ => palMassMajorant q (2 * k)) := by
    have heq : ∀ k, palMassMajorant q (2 * k) =
        ((q : ℝ)^2)⁻¹ * ((q : ℝ)⁻¹)^k := by
      intro k
      simp [palMassMajorant, show (2 * k) / 2 = k by omega]
    exact hg.congr (fun k => (heq k).symm)
  have ho : Summable (fun k : ℕ => palMassMajorant q (2 * k + 1)) := by
    have heq : ∀ k, palMassMajorant q (2 * k + 1) =
        ((q : ℝ)^2)⁻¹ * ((q : ℝ)⁻¹)^k := by
      intro k
      simp [palMassMajorant, show (2 * k + 1) / 2 = k by omega]
    exact hg.congr (fun k => (heq k).symm)
  exact Summable.even_add_odd he ho

set_option maxHeartbeats 1000000 in
theorem palMassMajorant_tsum {q : ℕ} (hq : 2 ≤ q) :
    (∑' n, palMassMajorant q n) =
      2 * (((q : ℝ)^2)⁻¹) * (1 - (q : ℝ)⁻¹)⁻¹ := by
  have hqR : 0 ≤ (q : ℝ)⁻¹ ∧ (q : ℝ)⁻¹ < 1 := by
    constructor
    · positivity
    · rw [inv_lt_one₀ (by positivity)]
      exact_mod_cast (by omega : 1 < q)
  have hg := (hasSum_geometric_of_lt_one hqR.1 hqR.2).mul_left (((q : ℝ)^2)⁻¹)
  have hev : ∀ k, palMassMajorant q (2 * k) =
      ((q : ℝ)^2)⁻¹ * ((q : ℝ)⁻¹)^k := by
    intro k
    simp [palMassMajorant, show (2 * k) / 2 = k by omega]
  have hod : ∀ k, palMassMajorant q (2 * k + 1) =
      ((q : ℝ)^2)⁻¹ * ((q : ℝ)⁻¹)^k := by
    intro k
    simp [palMassMajorant, show (2 * k + 1) / 2 = k by omega]
  have heven : HasSum (fun k : ℕ => palMassMajorant q (2 * k))
      (((q : ℝ)^2)⁻¹ * (1 - (q : ℝ)⁻¹)⁻¹) := hg.congr_fun hev
  have hodd : HasSum (fun k : ℕ => palMassMajorant q (2 * k + 1))
      (((q : ℝ)^2)⁻¹ * (1 - (q : ℝ)⁻¹)⁻¹) := hg.congr_fun hod
  have htotal := (HasSum.even_add_odd heven hodd).tsum_eq
  calc
    _ = (((q : ℝ)^2)⁻¹ * (1 - (q : ℝ)⁻¹)⁻¹) +
        (((q : ℝ)^2)⁻¹ * (1 - (q : ℝ)⁻¹)⁻¹) := htotal
    _ = 2 * (((q : ℝ)^2)⁻¹) * (1 - (q : ℝ)⁻¹)⁻¹ := by ring

theorem firstPal_mass_term_le {q : ℕ} (a : Fin q) (n : ℕ) :
    ((firstPalAt a (n + 2)).card : ℝ) *
      (q : ℝ)^(-((n + 2 : ℕ) : ℤ)) ≤ palMassMajorant q n := by
  have hj : 2 ≤ n + 2 := by omega
  have hcount := firstPalAt_card_le a hj
  have hcast : ((firstPalAt a (n + 2)).card : ℝ) ≤
      (q : ℝ) ^ (((n + 2 + 1) / 2) - 1) := by exact_mod_cast hcount
  have hexp : ((n + 2 + 1) / 2) - 1 + (n / 2 + 2) = n + 2 := by omega
  have hqNat : 0 < q := Nat.zero_lt_of_lt a.isLt
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqNat
  have hM : palMassMajorant q n = ((q : ℝ)^(n / 2 + 2))⁻¹ := by
    dsimp [palMassMajorant]
    rw [inv_pow, ← mul_inv_rev, pow_add]
  have hmassEq :
      (q : ℝ)^(((n + 2 + 1) / 2) - 1) * ((q : ℝ)^(n+2))⁻¹ =
        palMassMajorant q n := by
    rw [hM]
    field_simp [ne_of_gt hqR]
    rw [← pow_add, hexp]
  change ((firstPalAt a (n + 2)).card : ℝ) *
      ((q : ℝ)^(n+2))⁻¹ ≤ palMassMajorant q n
  calc
    _ ≤ (q : ℝ)^(((n + 2 + 1) / 2) - 1) * ((q : ℝ)^(n+2))⁻¹ :=
      mul_le_mul_of_nonneg_right hcast (inv_nonneg.mpr (by positivity))
    _ = palMassMajorant q n := hmassEq

/-- Summing the fixed-letter half-word bound gives an explicit upper bound
for the first-palindrome mass. -/
theorem Bq_le_two_div_q_mul_pred {q : ℕ} (hq : 2 ≤ q) (a : Fin q) :
    Bq q a ≤ 2 / ((q : ℝ) * (q - 1 : ℝ)) := by
  let actual : ℕ → ℝ := fun n =>
    ((firstPalAt a (n + 2)).card : ℝ) * (q : ℝ) ^ (-((n + 2 : ℕ) : ℤ))
  have hactual : Summable actual := by
    have h := (summable_nat_add_iff 2).mpr (firstPal_mass_summable q a)
    simpa [actual, zpow_neg, zpow_natCast] using h
  have hterm : ∀ n, actual n ≤ palMassMajorant q n := by
    intro n
    simpa [actual] using firstPal_mass_term_le a n
  have hsplit : Bq q a = ∑' n, actual n := by
    have hsum := (firstPal_mass_summable q a).sum_add_tsum_nat_add 2
    have hzero : ∑ j ∈ range 2,
        ((firstPalAt a j).card : ℝ) * (q : ℝ)^(-(j : ℤ)) = 0 := by
      rw [sum_range_succ, sum_range_succ]
      rw [firstPalAt_card_zero_of_lt_two (a := a) (j := 0) (by omega)]
      rw [firstPalAt_card_zero_of_lt_two (a := a) (j := 1) (by omega)]
      norm_num
    unfold Bq at hsum
    have hsum' :
        (∑ j ∈ range 2, ((firstPalAt a j).card : ℝ) * (q : ℝ)^(-(j : ℤ))) +
          ∑' n, actual n = ∑' j, ((firstPalAt a j).card : ℝ) * (q : ℝ)^(-(j : ℤ)) := by
      simpa [actual, zpow_neg, zpow_natCast] using hsum
    rw [hzero, zero_add] at hsum'
    unfold Bq
    exact hsum'.symm
  have hle : Bq q a ≤ ∑' n, palMassMajorant q n := by
    rw [hsplit]
    exact hactual.tsum_le_tsum hterm (palMassMajorant_summable hq)
  rw [palMassMajorant_tsum hq] at hle
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqNat : 1 < q := by omega
  have hqR : (1 : ℝ) < q := by exact_mod_cast hqNat
  have hqsub : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have heq :
      2 * (((q : ℝ)^2)⁻¹) * (1 - (q : ℝ)⁻¹)⁻¹ =
        2 / ((q : ℝ) * (q - 1 : ℝ)) := by
    field_simp [ne_of_gt hqpos, ne_of_gt hqsub]
  rwa [heq] at hle

/-- The mass is strictly below 1/q for q≥4. -/
theorem Bq_lt_one_div_of_four_le {q : ℕ} (hq : 4 ≤ q) (a : Fin q) :
    Bq q a < 1 / (q : ℝ) := by
  have hbound := Bq_le_two_div_q_mul_pred (by omega) a
  have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hqminus : (0 : ℝ) < q - 1 := by linarith
  have hstrict : 2 / ((q : ℝ) * (q - 1 : ℝ)) < 1 / (q : ℝ) := by
    apply (div_lt_div_iff₀ (mul_pos hqp hqminus) hqp).2
    nlinarith
  exact lt_of_le_of_lt hbound hstrict

/-- The q=3 first-palindrome layer at length three is smaller by one word,
which makes the capacity gap strict at the remaining boundary alphabet. -/
theorem Bq_lt_one_div_of_three (a : Fin 3) : Bq 3 a < 1 / (3 : ℝ) := by
  let actual : ℕ → ℝ := fun n =>
    ((firstPalAt a (n + 2)).card : ℝ) * (3 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))
  let gap : ℕ → ℝ := fun n => palMassMajorant 3 n - actual n
  have hactual : Summable actual := by
    have h := (summable_nat_add_iff 2).mpr (firstPal_mass_summable 3 a)
    simpa [actual, zpow_neg, zpow_natCast] using h
  have hmajor : Summable (palMassMajorant 3) := palMassMajorant_summable (by omega)
  have hgap : Summable gap := hmajor.sub hactual
  have hgapNonneg : ∀ n, 0 ≤ gap n := by
    intro n
    dsimp [gap, actual]
    exact sub_nonneg.mpr (firstPal_mass_term_le a n)
  have hgapPos : 0 < gap 1 := by
    have hcount := firstPalAt_three_card_le a
    have hcountR : ((firstPalAt a 3).card : ℝ) ≤ 2 := by
      exact_mod_cast hcount
    have hqpos : (0 : ℝ) < 3 := by norm_num
    have hdiv : ((firstPalAt a 3).card : ℝ) / 27 ≤ 2 / 27 :=
      div_le_div_of_nonneg_right hcountR (by norm_num)
    have hzpow : (3 : ℝ)^(-3 : ℤ) = 1 / 27 := by norm_num [zpow_neg, zpow_natCast]
    have hmajor : palMassMajorant 3 1 = 1 / 9 := by norm_num [palMassMajorant]
    have hcmp : (2 : ℝ) / 27 < 1 / 9 := by norm_num
    change 0 < palMassMajorant 3 1 - actual 1
    rw [hmajor]
    have hactual1 : actual 1 ≤ 2 / 27 := by
      dsimp [actual]
      rw [hzpow]
      simpa [div_eq_mul_inv] using hdiv
    linarith
  have hgapSum : 0 < ∑' n, gap n := hgap.tsum_pos hgapNonneg 1 hgapPos
  have hsplit : Bq 3 a = ∑' n, actual n := by
    have hsum := (firstPal_mass_summable 3 a).sum_add_tsum_nat_add 2
    have hzero : ∑ j ∈ range 2,
        ((firstPalAt a j).card : ℝ) * (3 : ℝ)^(-(j : ℤ)) = 0 := by
      rw [sum_range_succ, sum_range_succ]
      rw [firstPalAt_card_zero_of_lt_two (a := a) (j := 0) (by omega)]
      rw [firstPalAt_card_zero_of_lt_two (a := a) (j := 1) (by omega)]
      norm_num
    unfold Bq at hsum
    have hsum' :
        (∑ j ∈ range 2, ((firstPalAt a j).card : ℝ) * (3 : ℝ)^(-(j : ℤ))) +
          ∑' n, actual n = ∑' j, ((firstPalAt a j).card : ℝ) * (3 : ℝ)^(-(j : ℤ)) := by
      simpa [actual, zpow_neg, zpow_natCast] using hsum
    rw [hzero, zero_add] at hsum'
    unfold Bq
    exact hsum'.symm
  have hdecomp :
      (∑' n, gap n) + (∑' n, actual n) = ∑' n, palMassMajorant 3 n := by
    rw [← hgap.tsum_add hactual]
    apply tsum_congr
    intro n
    simp [gap]
  have hlt : (∑' n, actual n) < ∑' n, palMassMajorant 3 n := by
    linarith
  have hB : Bq 3 a < ∑' n, palMassMajorant 3 n := by
    rw [hsplit]
    exact hlt
  have hseries : (∑' n, palMassMajorant 3 n) = 1 / 3 := by
    rw [palMassMajorant_tsum (by omega)]
    norm_num
  rw [hseries] at hB
  exact hB

/-- For q≥4, every capacity below the top first-letter layer is strictly
less than one. -/
theorem palCapacity_lt_one_of_four_le {q k : ℕ} (hq : 4 ≤ q) (a : Fin q)
    (hk : k < q) : palCapacity q k a < 1 := by
  have hB := Bq_lt_one_div_of_four_le hq a
  have hgap : 0 < 1 / (q : ℝ) - Bq q a := by linarith
  have hcoef : 0 < ((q - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hk
  have hdef := palCapacity_defect_factor a hk.le
  have hpos : 0 < 1 - palCapacity q k a := by
    rw [hdef]
    exact mul_pos hcoef hgap
  linarith

/-- The finite first-palindrome capacity is strictly below one below the top
layer for every alphabet q≥3. -/
theorem palCapacity_lt_one_of_three_le {q k : ℕ} (hq : 3 ≤ q) (a : Fin q)
    (hk : k < q) : palCapacity q k a < 1 := by
  by_cases hq3 : q = 3
  · subst q
    have hB := Bq_lt_one_div_of_three a
    have hgap : 0 < 1 / (3 : ℝ) - Bq 3 a := by linarith
    have hcoef : 0 < ((3 - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hk
    have hdef := palCapacity_defect_factor a hk.le
    have hpos : 0 < 1 - palCapacity 3 k a := by
      rw [hdef]
      exact mul_pos hcoef hgap
    linarith
  · have hq4 : 4 ≤ q := by omega
    exact palCapacity_lt_one_of_four_le hq4 a hk

/-- Every strict sub-threshold of the first-palindrome mass is exceeded by
some finite partial sum. -/
theorem exists_firstPal_mass_partial_gt {q : ℕ} (a : Fin q) {x : ℝ}
    (hx : x < Bq q a) :
    ∃ N, x < ∑ j ∈ range N,
      ((firstPalAt a j).card : ℝ) * (q : ℝ)^(-(j : ℤ)) := by
  have hs := firstPal_mass_summable q a
  have ht : Tendsto
      (fun N => ∑ j ∈ range N,
        ((firstPalAt a j).card : ℝ) * (q : ℝ)^(-(j : ℤ)))
      atTop (𝓝 (Bq q a)) := by
    simpa [Bq] using hs.tendsto_sum_tsum_nat
  have hev : ∀ᶠ N in atTop,
      x < ∑ j ∈ range N,
        ((firstPalAt a j).card : ℝ) * (q : ℝ)^(-(j : ℤ)) :=
    ht.eventually (Ioi_mem_nhds hx)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨N, hN N le_rfl⟩

end FixFree


end
