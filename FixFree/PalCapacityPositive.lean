module

public import FixFree.PalCapacityBounds

@[expose] public section


namespace FixFree

open scoped BigOperators

/-- The first-palindrome pool has strictly positive mass for every
alphabet with at least two letters. -/
theorem Bq_pos {q : ℕ} (hq : 2 ≤ q) (a : Fin q) : 0 < Bq q a := by
  have hsum := firstPal_mass_summable q a
  have hqpos : 0 < q := by omega
  let b : Fin q := ⟨if a.val = 0 then 1 else 0, by split <;> omega⟩
  have hab : b ≠ a := by
    dsimp [b]
    split
    · simp_all [Fin.ext_iff]
    · rename_i ha0
      intro hzero
      exact ha0 (congrArg Fin.val hzero).symm
  have hfirst : FirstPal a [a, a] := by
    simpa using (firstPal_replicate (a := a) (b := b) hab 0)
  have hmem : [a, a] ∈ firstPalAt a 2 := by
    exact mem_firstPalAt.mpr ⟨by simp, hfirst⟩
  have hcard : 0 < (firstPalAt a 2).card :=
    Finset.card_pos.mpr ⟨[a, a], hmem⟩
  have hterm : 0 <
      ((firstPalAt a 2).card : ℝ) * (q : ℝ) ^ (-(2 : ℤ)) := by
    exact mul_pos (by exact_mod_cast hcard) (zpow_pos (by exact_mod_cast hqpos) _)
  exact hsum.tsum_pos (fun j => by
    exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by exact_mod_cast hqpos.le) _)) 2 hterm

/-- At k=q the capacity expression is exactly one. -/
theorem palCapacity_top {q : ℕ} (hq : 2 ≤ q) (a : Fin q) :
    palCapacity q q a = 1 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold palCapacity
  simp [hqpos.ne']


/-- The capacity expression is strictly positive below the top layer. -/
theorem palCapacity_pos {q k : ℕ} (hq : 2 ≤ q) (a : Fin q)
    (hk : k < q) : 0 < palCapacity q k a := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hcoef : 0 < ((q - k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hk)
  unfold palCapacity
  exact add_pos_of_nonneg_of_pos
    (div_nonneg (Nat.cast_nonneg _) hqpos.le)
    (mul_pos hcoef (Bq_pos hq a))
end FixFree







end
