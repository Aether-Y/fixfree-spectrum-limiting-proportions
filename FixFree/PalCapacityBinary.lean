module

public import FixFree.PalCapacityIdentity

@[expose] public section


namespace FixFree

open scoped BigOperators
open Finset

/-- The length-two first-palindrome layer is nonempty. -/
theorem firstPalAt_two_nonempty (a : Fin 2) :
    0 < (firstPalAt a 2).card := by
  let b : Fin 2 := ⟨if a.val = 0 then 1 else 0, by split <;> omega⟩
  have hab : b ≠ a := by
    dsimp [b]
    split
    · simp_all [Fin.ext_iff]
    · rename_i ha0
      intro hzero
      exact ha0 (congrArg Fin.val hzero).symm
  have hfirst : FirstPal a [a, a] := by
    simpa using (firstPal_replicate (a := a) (b := b) hab 0)
  have hm : [a, a] ∈ firstPalAt a 2 :=
    mem_firstPalAt.mpr ⟨by simp, hfirst⟩
  exact Finset.card_pos.mpr ⟨[a, a], hm⟩

private theorem firstPalAt_card_zero_of_lt_two {a : Fin 2} {j : ℕ}
    (hj : j < 2) : (firstPalAt a j).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  have ⟨_, hfirst⟩ := mem_firstPalAt.mp hw
  have hlen : 2 ≤ w.length := hfirst.2.1
  omega

/-- In the binary alphabet the first-palindrome pool has exactly half the
first-letter Kraft mass. -/
theorem Bq_binary_eq_half (a : Fin 2) : Bq 2 a = (1 : ℝ) / 2 := by
  have hsum := firstPal_mass_summable 2 a
  have htail : Summable (fun n : ℕ =>
      ((firstPalAt a (n + 2)).card : ℝ) *
        (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 2).mpr hsum
  have hdecomp := hsum.sum_add_tsum_nat_add 2
  have hfinite : ∑ j ∈ range 2,
      ((firstPalAt a j).card : ℝ) *
        (2 : ℝ) ^ (-(j : ℤ)) = 0 := by
    rw [sum_range_succ, sum_range_succ]
    rw [firstPalAt_card_zero_of_lt_two (a := a) (j := 0) (by omega)]
    rw [firstPalAt_card_zero_of_lt_two (a := a) (j := 1) (by omega)]
    norm_num
  have htail_eq :
      (∑' n : ℕ, ((firstPalAt a (n + 2)).card : ℝ) *
        (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) = Bq 2 a := by
    have hdecomp' :
        (∑ j ∈ range 2, ((firstPalAt a j).card : ℝ) *
          (2 : ℝ) ^ (-(j : ℤ))) +
          (∑' n : ℕ, ((firstPalAt a (n + 2)).card : ℝ) *
            (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) = Bq 2 a := by
      simpa [Bq] using hdecomp
    rw [hfinite, zero_add] at hdecomp'
    exact hdecomp'
  have hpoint : ∀ n : ℕ,
      (1 : ℝ) / 4 * ((1 : ℝ) / 2) ^ n ≤
        ((firstPalAt a (n + 2)).card : ℝ) *
          (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
    intro n
    have hcard : (1 : ℝ) ≤ (firstPalAt a (n + 2)).card := by
      cases n with
      | zero =>
          have hpos := firstPalAt_two_nonempty a
          exact_mod_cast hpos
      | succ n =>
          have h := firstPalAt_card_lower a (by omega : 3 ≤ Nat.succ n + 2)
          exact_mod_cast h
    rw [zpow_neg, zpow_natCast]
    have hpow : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by
      rw [pow_add]
      norm_num
      ring
    have hden : 0 < (4 : ℝ) * (2 : ℝ) ^ n := by positivity
    rw [hpow]
    have hleft : (1 : ℝ) / 4 * ((1 : ℝ) / 2) ^ n =
        (4 * (2 : ℝ) ^ n)⁻¹ := by
      rw [one_div_pow]
      field_simp
    rw [hleft]
    simpa using mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hden.le)
  have hgeom : Summable (fun n : ℕ =>
      (1 : ℝ) / 4 * ((1 : ℝ) / 2) ^ n) :=
    summable_geometric_two.mul_left (1 / 4 : ℝ)
  have htail_lower :
      (1 : ℝ) / 2 ≤
        ∑' n : ℕ, ((firstPalAt a (n + 2)).card : ℝ) *
          (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
    calc
      (1 : ℝ) / 2 = ∑' n : ℕ, (1 : ℝ) / 4 * ((1 : ℝ) / 2) ^ n := by
        rw [tsum_mul_left, tsum_geometric_two]
        norm_num
      _ ≤ ∑' n : ℕ, ((firstPalAt a (n + 2)).card : ℝ) *
          (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) :=
        hgeom.tsum_le_tsum hpoint htail
  have hlower : (1 : ℝ) / 2 ≤ Bq 2 a := by
    rw [← htail_eq]
    exact htail_lower
  exact le_antisymm (by simpa using Bq_le_one_div 2 a) hlower

/-- Every admissible first-letter multiplicity has full binary palindromic
capacity. -/
theorem palCapacity_binary_eq_one (a : Fin 2) {k : ℕ} (hk : k ≤ 2) :
    palCapacity 2 k a = 1 := by
  have hdef := palCapacity_defect_factor a hk
  rw [Bq_binary_eq_half] at hdef
  have hz : (1 : ℝ) - palCapacity 2 k a = 0 := by
    simpa using hdef
  linarith

end FixFree



end
