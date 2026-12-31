module

public import FixFree.Ratios
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Log

@[expose] public section


open Filter
namespace FixFree

/-- A logarithmic number of multiplicities with linearly many choices each
has subexponential cost, uniformly in the sense of any fixed base b > 1. -/
theorem sparse_eventually_le_pow (C : ℕ) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop,
      ((C : ℝ) * (n + 1)) ^ (C * (Nat.log 2 (n+1) + 1)) ≤ b ^ n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb0 : 0 < b := by linarith
  have hlog := Real.log_pos hb
  let K := 4 * ((C : ℝ) + 1) / Real.log 2
  have hK : 0 < K := by unfold K; positivity
  have small := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < Real.log b / (2*K) by positivity)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ n + 1 by linarith)
      tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually small, eventually_ge_atTop C, eventually_ge_atTop 1]
    with n hs hc hn
  let x := (n : ℝ) + 1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 2 ≤ x := by unfold x; linarith
  have hx0 : 0 < x := by linarith
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have hl0 := h2.trans_le hl
  change ‖Real.log x ^ (2 : ℝ)‖ ≤ _ * ‖x ^ (1 : ℝ)‖ at hs
  rw [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), abs_of_pos hx0, div_mul_eq_mul_div] at hs
  have hcost : K * Real.log x ^ 2 ≤ (n : ℝ) * Real.log b := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*K)).mp hs
    have hxn : x ≤ 2 * n := by unfold x; linarith
    linarith [mul_le_mul_of_nonneg_left hxn hlog.le]
  have hd : (2 : ℝ) ^ Nat.log 2 (n+1) ≤ x := by
    unfold x
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hd' := Real.log_le_log (by positivity) hd
  rw [Real.log_pow] at hd'
  have he : (↑(Nat.log 2 (n+1)) + 1 : ℝ) ≤ 2 * Real.log x / Real.log 2 :=
    (le_div_iff₀ h2).mpr (by linarith)
  have hc' : (C : ℝ) ≤ n := by exact_mod_cast hc
  calc
    _ ≤ (x ^ 2) ^ (C * (Nat.log 2 (n+1) + 1)) := by
      apply pow_le_pow_left₀ (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by unfold x; linarith) hx0.le
    _ ≤ b ^ n := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      refine le_trans ?_ hcost
      calc
        _ ≤ ((C : ℝ) + 1) * (2 * Real.log x / Real.log 2) * (2 * Real.log x) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (by linarith) he (by positivity) (by positivity)
        _ = _ := by unfold K; ring

/-- Weighted sparse counts are summable. The alphabet size is absorbed in C. -/
theorem summable_sparse {C : ℕ} {a : ℕ → ℝ} {ρ r : ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hbound : ∀ n, a n ≤ ((C : ℝ) * (n + 1)) ^ (C * (Nat.log 2 (n+1) + 1)))
    (hρ : 0 < ρ) (hr : ρ < r) :
    Summable (fun n => a n * (ρ/r)^n) := by
  have hr0 := hρ.trans hr
  obtain ⟨b, hb, hbr⟩ := exists_between ((one_lt_div hρ).mpr hr)
  have hb0 : 0 < b := by linarith
  have ht : b * (ρ/r) < 1 := by
    rw [← mul_div_assoc, div_lt_one hr0]
    exact (lt_div_iff₀ hρ).mp hbr
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by positivity) ht)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [sparse_eventually_le_pow C hb] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha n) (by positivity)), mul_pow]
  exact mul_le_mul_of_nonneg_right ((hbound n).trans hn) (by positivity)

/-- Natural-valued count version, with the bound entirely in ℕ. -/
theorem summable_sparse_counts {C : ℕ} {a : ℕ → ℕ} {ρ r : ℝ}
    (hbound : ∀ n, a n ≤ (C * (n+1)) ^ (C * (Nat.log 2 (n+1) + 1)))
    (hρ : 0 < ρ) (hr : ρ < r) :
    Summable (fun n => (a n : ℝ) * (ρ/r)^n) := by
  refine summable_sparse (C := C) (fun n => by positivity) (fun n => ?_) hρ hr
  exact_mod_cast hbound n

end FixFree


end
