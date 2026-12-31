module

public import FixFree.PalMass

@[expose] public section


namespace FixFree

open scoped BigOperators

/-- The first-palindrome capacity mass is nonnegative. -/
theorem Bq_nonneg (q : ℕ) (a : Fin q) : 0 ≤ Bq q a := by
  have hq : 0 < q := Nat.zero_lt_of_lt a.isLt
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  unfold Bq
  apply tsum_nonneg
  intro j
  exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hqR.le _)

/-- The capacity expression is nonnegative. -/
theorem palCapacity_nonneg (q k : ℕ) (a : Fin q) :
    0 ≤ palCapacity q k a := by
  have hq : 0 < q := Nat.zero_lt_of_lt a.isLt
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hb : 0 ≤ Bq q a := Bq_nonneg q a
  unfold palCapacity
  exact add_nonneg (div_nonneg (Nat.cast_nonneg _) hqR.le)
    (mul_nonneg (Nat.cast_nonneg _) hb)

/-- The capacity expression never exceeds one when at most q first-level
letters are selected. -/
theorem palCapacity_le_one {q k : ℕ} (a : Fin q) (hk : k ≤ q) :
    palCapacity q k a ≤ 1 := by
  have hq : 0 < q := Nat.zero_lt_of_lt a.isLt
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hleft : (0 : ℝ) ≤ (q - k : ℕ) := by
    exact_mod_cast Nat.zero_le (q - k)
  have hbound := mul_le_mul_of_nonneg_left (Bq_le_one_div q a) hleft
  unfold palCapacity
  calc
    (k : ℝ) / q + (q - k : ℕ) * Bq q a ≤
        (k : ℝ) / q + (q - k : ℕ) * (1 / q) :=
      add_le_add (le_refl _) hbound
    _ = 1 := by
      rw [Nat.cast_sub hk]
      field_simp [ne_of_gt hqR]
      ring

/-- The capacity expression is monotone in the number of selected first-level
letters. -/
theorem palCapacity_mono {q k l : ℕ} (a : Fin q)
    (hkl : k ≤ l) (hlq : l ≤ q) :
    palCapacity q k a ≤ palCapacity q l a := by
  have hq : 0 < q := Nat.zero_lt_of_lt a.isLt
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hkq : k ≤ q := hkl.trans hlq
  have hklR : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have hgap : 0 ≤ (l : ℝ) - k := sub_nonneg.mpr hklR
  have hcoef : 0 ≤ (1 / (q : ℝ)) - Bq q a :=
    sub_nonneg.mpr (Bq_le_one_div q a)
  have hprod : 0 ≤ ((l : ℝ) - k) * ((1 / (q : ℝ)) - Bq q a) :=
    mul_nonneg hgap hcoef
  unfold palCapacity
  rw [Nat.cast_sub hkq, Nat.cast_sub hlq]
  have hdiff :
      ((l : ℝ) / q + ((q : ℝ) - l) * Bq q a) -
        ((k : ℝ) / q + ((q : ℝ) - k) * Bq q a) =
      ((l : ℝ) - k) * ((1 / (q : ℝ)) - Bq q a) := by
    field_simp [ne_of_gt hqR]
    ring
  linarith

end FixFree




end
