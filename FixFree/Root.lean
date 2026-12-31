module

public import FixFree.Blocks
public import FixFree.Ratios
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section


/-! A positive real root of the first-return generating function.
The majorant is uniform on the closed interval [0, 61/100]. -/

namespace FixFree.ReturnPaths

open Finset Set

theorem root_radius :
    (0 : ℝ) < 61/100 ∧ (61/100 : ℝ) < 1 ∧
      (61/100 : ℝ)^2 / (1-61/100) < 1 := by norm_num

/-- Uniform domination gives continuity of the return series on a closed interval. -/
theorem continuousOn_returnSeries (q : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hs : r^2/(1-r) < 1) :
    ContinuousOn (fun x : ℝ => ∑' n, (R q n : ℝ)*x^n) (Icc 0 r) := by
  apply continuousOn_tsum (u := fun n => (R q n : ℝ)*r^n)
  · intro n
    exact (continuous_const.mul (continuous_id.pow n)).continuousOn
  · exact (R_majorant q hr hr1 hs).1
  · intro n x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) (Nat.cast_nonneg _)

/-- Twelve odd return weights and the extra return of weight six exceed one. -/
theorem one_lt_returnSeries {q : ℕ} (hq : 2 ≤ q) :
    1 < ∑' n, (R q n : ℝ)*(61/100 : ℝ)^n := by
  classical
  let s : Finset ℕ := {1,3,5,7,9,11,13,15,17,19,21,23,6}
  have hc (n : ℕ) (hn : n ∈ s) : (1 : ℝ) ≤ R q n := by
    have hp : 0 < R q n := by
      by_cases h : n = 6
      · subst n
        exact R_six_pos hq
      · have hn' : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨
            n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 6 := by
          simpa [s] using hn
        obtain ⟨j, hj⟩ : ∃ j : ℕ, n = 1 + 2*j := by
          refine ⟨n / 2, ?_⟩
          omega
        rw [hj]
        exact R_odd_pos hq j
    exact_mod_cast hp
  have hfinite : (1 : ℝ) < ∑ n ∈ s, (61/100 : ℝ)^n := by
    norm_num [s]
  have hcoeff : ∑ n ∈ s, (61/100 : ℝ)^n ≤
      ∑ n ∈ s, (R q n : ℝ)*(61/100 : ℝ)^n := by
    apply sum_le_sum
    intro n hn
    simpa using mul_le_mul_of_nonneg_right (hc n hn) (by positivity : (0 : ℝ) ≤ (61/100 : ℝ)^n)
  exact hfinite.trans_le (hcoeff.trans
    ((R_majorant q root_radius.1 root_radius.2.1 root_radius.2.2).1.sum_le_tsum s
      (fun n _ => by positivity)))

/-- Existence of a normalized first-return distribution inside a majorant radius. -/
theorem exists_return_root {q : ℕ} (hq : 2 ≤ q) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < r ∧ r < 1 ∧ r^2/(1-r) < 1 ∧
      HasSum (fun n => (R q n : ℝ)*ρ^n) 1 := by
  let r : ℝ := 61/100
  have hr : 0 < r := root_radius.1
  have hr1 : r < 1 := root_radius.2.1
  have hs : r^2/(1-r) < 1 := root_radius.2.2
  have hz : (∑' n, (R q n : ℝ)*(0 : ℝ)^n) = 0 := by
    have ht (n : ℕ) : (R q n : ℝ)*(0 : ℝ)^n = 0 := by
      cases n <;> simp
    simp_rw [ht]
    exact tsum_zero
  obtain ⟨ρ, hρ, heq⟩ := intermediate_value_Ioo hr.le
    (continuousOn_returnSeries q hr hr1 hs) (show (1 : ℝ) ∈
      Ioo (∑' n, (R q n : ℝ)*(0 : ℝ)^n) (∑' n, (R q n : ℝ)*r^n) from
        ⟨by rw [hz]; norm_num, one_lt_returnSeries hq⟩)
  refine ⟨ρ, r, hρ.1, hρ.2, hr1, hs, ?_⟩
  have hm := (R_abs_majorant q hr hr1 hs (show |ρ| ≤ r by
    rw [abs_of_pos hρ.1]; exact hρ.2.le)).1.of_abs
  exact heq ▸ hm.hasSum

end FixFree.ReturnPaths


end
