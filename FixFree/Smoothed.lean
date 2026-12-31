module

public import FixFree.Tilt

@[expose] public section


noncomputable section

namespace FixFree
open Finset

/-- Coefficients of (R + R²)/2, with the original weight as index. -/
def smoothed (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  (R n + ∑ i ∈ range (n+1), R i * R (n-i)) / 2

/-- Probability of weight strictly greater than n. -/
def smoothedTail (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - ∑ i ∈ range (n+1), smoothed R i

variable {R : ℕ → ℝ} {b : ℝ}

theorem smooth_sum {a : ℝ} (h : ∀ i, 0 ≤ R i) (hs : HasSum R a) :
    HasSum (smoothed R) ((a + a*a)/2) := by
  have s := hs.summable
  have prod : Summable (fun p : ℕ × ℕ => R p.1 * R p.2) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (h p.1) (h p.2))).mpr
    refine ⟨fun i => s.mul_left (R i), ?_⟩
    simpa only [tsum_mul_left] using s.mul_right (∑' i, R i)
  have conv := (summable_sum_mul_range_of_summable_mul prod).hasSum
  rw [← s.tsum_mul_tsum_eq_tsum_sum_range s prod, hs.tsum_eq] at conv
  exact (hs.add conv).div_const 2

theorem smoothed_hasSum (h : ∀ i, 0 ≤ R i) (hs : HasSum R 1) :
    HasSum (smoothed R) 1 := by
  simpa using (show (1 + (1:ℝ)*1)/2 = 1 by norm_num) ▸ smooth_sum h hs

theorem smoothed_moment (h : ∀ i, 0 ≤ R i) (hb : 1 < b)
    (hm : Summable fun i => R i * b^i) :
    Summable fun i => smoothed R i * b^i := by
  have hb0 : 0 < b := by linarith
  refine (smooth_sum (R := fun i => R i * b^i)
    (fun i => mul_nonneg (h i) (by positivity)) hm.hasSum).summable.congr ?_
  intro n
  unfold smoothed
  rw [div_mul_eq_mul_div, add_mul, Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = R i * R (n-i) * (b^i * b^(n-i)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (mem_range.mp hi |> Nat.le_of_lt_succ)]

theorem smoothed_pos (h : ∀ i, 0 ≤ R i) (ho : ∀ j, 0 < R (2*j+1)) (i : ℕ) :
    0 < smoothed R (i+1) := by
  unfold smoothed
  apply div_pos _ (by norm_num)
  by_cases hi : i % 2 = 0
  · exact add_pos_of_pos_of_nonneg (by rw [show i+1 = 2*(i/2)+1 by omega]; exact ho _)
      (sum_nonneg fun j _ => mul_nonneg (h _) (h _))
  · apply add_pos_of_nonneg_of_pos (h _)
    apply Finset.sum_pos' (fun j _ => mul_nonneg (h _) (h _))
    refine ⟨1, mem_range.mpr (by omega), mul_pos (ho 0) ?_⟩
    rw [show i+1-1 = 2*(i/2)+1 by omega]
    exact ho _


theorem smoothed_nonneg (h : ∀ i, 0 ≤ R i) (n : ℕ) : 0 ≤ smoothed R n := by
  unfold smoothed
  exact div_nonneg (add_nonneg (h n) (sum_nonneg fun i _ => mul_nonneg (h i) (h _))) (by norm_num)

theorem smoothed_zero (hz : R 0 = 0) : smoothed R 0 = 0 := by
  simp [smoothed, hz]

theorem smoothedTail_eq_tsum (h : ∀ i, 0 ≤ R i) (hs : HasSum R 1) (n : ℕ) :
    smoothedTail R n = ∑' k, smoothed R (k+(n+1)) := by
  have e := (smoothed_hasSum h hs).summable.sum_add_tsum_nat_add (n+1)
  rw [(smoothed_hasSum h hs).tsum_eq] at e
  unfold smoothedTail
  linarith

theorem smoothedTail_nonneg (h : ∀ i, 0 ≤ R i) (hs : HasSum R 1) (n : ℕ) :
    0 ≤ smoothedTail R n := by
  rw [smoothedTail_eq_tsum h hs]
  exact tsum_nonneg (fun _ => smoothed_nonneg h _)

theorem tail_weight_bound (h : ∀ i, 0 ≤ R i) (hs : HasSum R 1)
    (hb : 1 < b) (hm : Summable fun i => smoothed R i * b^i) (n : ℕ) :
    smoothedTail R n * b^(n+1) ≤ ∑' i, smoothed R i * b^i := by
  rw [smoothedTail_eq_tsum h hs, ← tsum_mul_right]
  calc
    _ ≤ ∑' k, smoothed R (k+(n+1)) * b^(k+(n+1)) := by
      apply Summable.tsum_le_tsum
      · intro k
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hb.le (show n+1 ≤ k+(n+1) by omega)) (smoothed_nonneg h _)
      · exact ((summable_nat_add_iff (n+1)).mpr
          (smoothed_hasSum h hs).summable).mul_right _
      · exact (summable_nat_add_iff (f := fun i => smoothed R i * b^i) (n+1)).mpr hm
    _ ≤ ∑' i, smoothed R i * b^i := by
      have e := hm.sum_add_tsum_nat_add (n+1)
      have hp : 0 ≤ ∑ i ∈ range (n+1), smoothed R i * b^i :=
        sum_nonneg (fun i _ => mul_nonneg (smoothed_nonneg h i) (by positivity))
      linarith

/-- A common exponential moment for P and its genuine tail. -/
theorem smoothed_common_moment (h : ∀ i, 0 ≤ R i) (hs : HasSum R 1)
    (hb : 1 < b) (hm : Summable fun i => R i * b^i) :
    ∃ c : ℝ, 1 < c ∧
      Summable (fun i => smoothed R i * c^i) ∧
      Summable (fun i => smoothedTail R i * c^i) := by
  let c := (1+b)/2
  have hc : 1 < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have mp := smoothed_moment h hb hm
  let C := ∑' i, smoothed R i * b^i
  have C0 : 0 ≤ C := tsum_nonneg fun i => mul_nonneg (smoothed_nonneg h i) (by positivity)
  refine ⟨c, hc, ?_, ?_⟩
  · exact Summable.of_nonneg_of_le
      (fun i => mul_nonneg (smoothed_nonneg h i) (by positivity))
      (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0.le hcb.le i)
        (smoothed_nonneg h i)) mp
  · have geo := (summable_geometric_of_lt_one
        (div_nonneg hc0.le hb0.le) ((div_lt_one hb0).mpr hcb)).mul_left (C/b)
    apply Summable.of_nonneg_of_le
      (fun i => mul_nonneg (smoothedTail_nonneg h hs i) (by positivity)) _ geo
    intro i
    have bound := tail_weight_bound h hs hb mp i
    have bi : 0 < b^(i+1) := by positivity
    have bound' : smoothedTail R i ≤ C / b^(i+1) := (le_div_iff₀ bi).mpr bound
    calc
      _ ≤ (C / b^(i+1)) * c^i := mul_le_mul_of_nonneg_right bound' (by positivity)
      _ = (C/b) * (c/b)^i := by
        have ident (x y z : ℝ) (k : ℕ) :
            (x / y^(k+1)) * z^k = (x/y) * (z/y)^k := by
          simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]
          ring
        exact ident C b c i


/-- The shifted smoothing and shifted genuine tail satisfy the full
damped budget. No hypothesis on the numerator is needed here. -/
theorem smoothed_exists_damped_budget_of_moment
    (h : ∀ i, 0 ≤ R i) (hz : R 0 = 0)
    (ho : ∀ j, 0 < R (2*j+1)) (hs : HasSum R 1)
    (hb : 1 < b) (hm : Summable fun i => R i * b^i) :
    ∃ δ r : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < r ∧ r < 1 ∧
      (∀ n, (∑ i ∈ range n,
        max (δ * smoothedTail R (i+1) - smoothed R (i+1)) 0) ≤ δ/8) ∧
      ∀ s ≥ r,
        (∀ n, (∑ i ∈ range n,
          (|smoothed R (i+1) - δ * smoothedTail R (i+1)| / s^(i+1) -
            |smoothed R (i+1) - δ * smoothedTail R (i+1)|)) ≤ δ/8) ∧
        ∀ n, (∑ i ∈ range n,
          |smoothed R (i+1) - δ * smoothedTail R (i+1)| / s^(i+1)) ≤ 1-δ/8 := by
  obtain ⟨c, hc, mp, mt⟩ := smoothed_common_moment h hs hb hm
  apply exists_damped_budget_of_moment
    (P := fun i => smoothed R (i+1))
    (T := fun i => smoothedTail R (i+1)) (b := c)
    (smoothed_pos h ho) (fun i => smoothedTail_nonneg h hs (i+1)) _ _ hc
    ((summable_nat_add_iff (f := fun i => smoothed R i * c^i) 1).mpr mp)
    ((summable_nat_add_iff (f := fun i => smoothedTail R i * c^i) 1).mpr mt)
  · intro n
    have e := (smoothed_hasSum h hs).summable.sum_le_tsum (range (n+1))
      (fun i _ => smoothed_nonneg h i)
    rw [(smoothed_hasSum h hs).tsum_eq, sum_range_succ', smoothed_zero hz,
      add_zero] at e
    exact e
  · have e : smoothed R 1 = R 1 / 2 := by simp [smoothed, sum_range_succ, hz]
    have rle : R 1 ≤ 1 := by
      have hh := hs.summable.sum_le_tsum {1} (fun i _ => h i)
      simpa [hs.tsum_eq] using hh
    simp only [smoothedTail, show 0+1+1 = 2 by omega, sum_range_succ,
      sum_range_zero, smoothed_zero hz, zero_add, e]
    linarith

end FixFree


end
