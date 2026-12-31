module

public import FixFree.Ratios
public import FixFree.PalCapacity
public import FixFree.UnitPal

@[expose] public section


namespace FixFree

/-- The total Kraft mass of first palindromes below one fixed initial letter.
The summand at index `j` is zero unless `j ≥ 2`, by `firstPalAt`. -/
noncomputable def Bq (q : ℕ) (a : Fin q) : ℝ :=
  ∑' j : ℕ, ((firstPalAt a j).card : ℝ) * (q : ℝ) ^ (-(j : ℤ))

/-- The capacity expression from the simplified paper. -/
noncomputable def palCapacity (q k : ℕ) (a : Fin q) : ℝ :=
  (k : ℝ) / q + ((q - k : ℕ) : ℝ) * Bq q a

/-- The capacity expression is independent of the chosen initial letter,
provided the alphabet has at least two letters. -/
theorem palCapacity_letter_independent {q k : ℕ}
    (a b : Fin q) : palCapacity q k a = palCapacity q k b := by
  have hB : Bq q a = Bq q b := by
    unfold Bq
    congr 1
    funext j
    rw [firstPalAt_card_eq]
  simp [palCapacity, hB]

end FixFree




end
