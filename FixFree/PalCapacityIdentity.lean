module

public import FixFree.PalCapacityPositive

@[expose] public section


namespace FixFree

open scoped BigOperators

/- The capacity defect factors into the number of omitted first-level
letters and the unused first-palindrome mass.  This is a finite algebraic
identity, so it does not assert the strict inequality needed by the global
capacity criterion. -/
theorem palCapacity_defect_factor {q k : ℕ} (a : Fin q) (hk : k ≤ q) :
    (1 : ℝ) - palCapacity q k a =
      ((q - k : ℕ) : ℝ) * (1 / (q : ℝ) - Bq q a) := by
  have hq : 0 < q := Nat.zero_lt_of_lt a.isLt
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  unfold palCapacity
  rw [Nat.cast_sub hk]
  field_simp [hqR]
  ring

/-- At most full capacity, equality can occur only at the top layer or when
the first-palindrome pool itself has full first-letter mass. -/
theorem palCapacity_eq_one_iff {q k : ℕ} (a : Fin q) (hk : k ≤ q) :
    palCapacity q k a = 1 ↔
      k = q ∨ Bq q a = 1 / (q : ℝ) := by
  have hq : 0 < q := Nat.zero_lt_of_lt a.isLt
  have hfactor := palCapacity_defect_factor a hk
  constructor
  · intro hcap
    have hz : ((q - k : ℕ) : ℝ) * (1 / (q : ℝ) - Bq q a) = 0 := by
      rw [← hfactor, hcap]
      norm_num
    rcases mul_eq_zero.mp hz with hzero | hzero
    · left
      have hsub : q - k = 0 := by exact_mod_cast hzero
      omega
    · right
      linarith
  · rintro (rfl | hB)
    · have hdef : (1 : ℝ) - palCapacity k k a = 0 := by
        rw [hfactor]
        simp
      linarith
    · have hdef : (1 : ℝ) - palCapacity q k a = 0 := by
        rw [hfactor, hB]
        norm_num
      linarith

end FixFree


end
