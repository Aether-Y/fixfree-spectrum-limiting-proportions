module

public import FixFree.Renewal

@[expose] public section

namespace FixFree
open Filter

/-- P i is the smoothed probability at lag i+1, T i the remaining tail
after that lag. Damping by δ makes the signed recurrence contract.
U bounds the change caused by exponential reweighting. -/
theorem damped_budget {P T : ℕ → ℝ} {δ r : ℝ} (hd : 0 < δ) 
    (mass : ∀ n, (∑ i ∈ Finset.range n, P i) ≤ 1)
    (tail : ∀ n, 1/2 ≤ (∑ i ∈ Finset.range (n+1), T i))
    (loss : ∀ n, (∑ i ∈ Finset.range n, max (δ*T i-P i) 0) ≤ δ/8)
    (tilt : ∀ n, (∑ i ∈ Finset.range n,
      (|P i-δ*T i| / r^(i+1) - |P i-δ*T i|)) ≤ δ/8)
    (small : δ ≤ 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, |P i-δ*T i| / r^(i+1)) ≤ 1-δ/8 := by
  cases n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; linarith
  | succ n =>
    have h := tilt (n+1)
    rw [Finset.sum_sub_distrib] at h
    have e (i : ℕ) : |P i-δ*T i| =
        P i - δ*T i + 2*max (δ*T i-P i) 0 := by
      rcases le_total (P i) (δ*T i) with l|l
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
        ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
        ring
    have b := Finset.sum_congr (s₁ := Finset.range (n+1)) rfl (fun i _ => e i)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b
    linarith only [b,h,mass (n+1),loss (n+1),mul_le_mul_of_nonneg_left (tail n) hd.le]

end FixFree



end
