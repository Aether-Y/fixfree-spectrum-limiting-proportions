module

public import FixFree.Ratios

@[expose] public section


open Filter
namespace FixFree

variable {x y : ℕ → ℝ} {a ρ r : ℝ}

/-- The normalized cumulative recurrence preserves the error rate, for any initial value. -/
theorem ExpApprox.cumulative (hx : ExpApprox x a r)
    (hρ : 0 ≤ ρ) (hgap : ρ < r) (hr : r < 1)
    (step : ∀ n, y (n+1) = x (n+1) + ρ * y n) :
    ExpApprox y (a / (1-ρ)) r := by
  obtain ⟨C, hC, hc⟩ := hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  have hp := hρ.trans_lt hgap
  have hg := sub_pos.mpr hgap
  let b := a / (1-ρ)
  have fixed : b * (1-ρ) = a := div_mul_cancel₀ _ (sub_pos.mpr (hgap.trans hr)).ne'
  let K := max (|y N - b| / r^N) (C*r / (r-ρ))
  have hK : 0 ≤ K := le_trans (by positivity : 0 ≤ C*r / (r-ρ)) (le_max_right _ _)
  have slack : C*r ≤ K*(r-ρ) := (div_le_iff₀ hg).mp (le_max_right _ _)
  refine ⟨K, hK, eventually_atTop.2 ⟨N, ?_⟩⟩
  intro n hn
  change |y n - b| ≤ K*r^n
  induction n, hn using Nat.le_induction with
  | base => exact (div_le_iff₀ (pow_pos hp N)).mp (le_max_left _ _)
  | succ n hn ih =>
    have err : y (n+1) - b = (x (n+1) - a) + ρ * (y n - b) := by
      rw [step]
      linarith
    rw [err]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hρ]
    refine (add_le_add (hN _ (Nat.le_succ_of_le hn)) (mul_le_mul_of_nonneg_left ih hρ)).trans ?_
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right slack (pow_nonneg hp.le n)]

/-- Exact counts and their partial sums are both normalized by multiplication by ρ^n. -/
theorem ExpApprox.cumulative_sum {f : ℕ → ℝ}
    (hx : ExpApprox (fun n => ρ^n * f n) a r)
    (hρ : 0 ≤ ρ) (hgap : ρ < r) (hr : r < 1) :
    ExpApprox (fun n => ρ^n * ∑ k ∈ Finset.range (n+1), f k) (a / (1-ρ)) r := by
  apply hx.cumulative hρ hgap hr
  intro n
  rw [Finset.sum_range_succ, pow_succ]
  ring

end FixFree


end
