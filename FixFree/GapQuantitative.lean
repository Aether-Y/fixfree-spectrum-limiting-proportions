module

public import FixFree.GapLimit

@[expose] public section


namespace FixFree

open Filter Topology ReturnPaths

/-- The marker injection gives a quantitative leading-term gap, not only
strict inequality. -/
theorem quantitative_gap_bound
    {q a s : ℕ} {ρ x y z : ℝ}
    (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (hp : 0 < ρ) (hz : 0 < z)
    (hB : Tendsto (fun n => ρ^n * (B q 1 n : ℝ)) atTop (𝓝 z))
    (hF : Tendsto
      (fun n => ρ^n * exactCount q a s (realizes q false) (grid q a n))
      atTop (𝓝 x))
    (hP : Tendsto
      (fun n => ρ^n * exactCount q a s (realizes q true) (grid q a n))
      atTop (𝓝 y)) :
    ∃ w : ℕ, 0 < ρ^w * z ∧ ρ^w * z + y ≤ x := by
  obtain ⟨k, hk, hinc⟩ := gap_injection hq ha hs
  obtain ⟨w, hw⟩ := power_increment hq a (s + 5)
  have hl := (hB.const_mul (ρ^w)).add (hP.comp (tendsto_add_atTop_nat w))
  have hu := hF.comp (tendsto_add_atTop_nat w)
  have hbound : ρ^w * z + y ≤ x := by
    apply le_of_tendsto_of_tendsto hl hu
    refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply]
    have he : grid q a (n + w) = k + 1 + (q - 1) * n := by
      rw [grid, Nat.mul_add]
      omega
    rw [he, add_comm n w, pow_add, ← mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hinc n) (by positivity)
  exact ⟨w, mul_pos (pow_pos hp _) hz, hbound⟩

/-- Normalized form of the quantitative marker gap. -/
theorem quantitative_ratio_gap
    {q a s : ℕ} {ρ _r c x y z : ℝ}
    (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (hp : 0 < ρ) (hc : 0 < c) (hz : 0 < z)
    (hB : Tendsto (fun n => ρ^n * (B q 1 n : ℝ)) atTop (𝓝 z))
    (hF : Tendsto
      (fun n => ρ^n * exactCount q a s (realizes q false) (grid q a n))
      atTop (𝓝 x))
    (hP : Tendsto
      (fun n => ρ^n * exactCount q a s (realizes q true) (grid q a n))
      atTop (𝓝 y)) :
    ∃ w : ℕ, 0 < ρ^w * z / c ∧ ρ^w * z / c ≤ x / c - y / c := by
  obtain ⟨w, hwpos, hgap⟩ := quantitative_gap_bound hq ha hs hp hz hB hF hP
  refine ⟨w, div_pos hwpos hc, ?_⟩
  have hident : x / c - y / c = (x - y) / c := by ring
  rw [hident]
  apply (div_le_div_iff_of_pos_right hc).2
  linarith

end FixFree






end
