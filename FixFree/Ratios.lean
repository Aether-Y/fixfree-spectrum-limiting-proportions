module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


open Filter Topology
namespace FixFree

/-- Counts divided by the common exponential scale. -/
def ExpApprox (x : ℕ → ℝ) (a r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |x n - a| ≤ C*r^n

variable {x y : ℕ → ℝ} {a b r : ℝ}

theorem ExpApprox.limit (h : ExpApprox x a r) (hr : 0 ≤ r) (hs : r < 1) :
    Tendsto x atTop (𝓝 a) := by
  obtain ⟨C, _, hc⟩ := h
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _ ) hc
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hs).const_mul C)

theorem ExpApprox.quot (hx : ExpApprox x a r) (hy : ExpApprox y b r)
    (hr : 0 ≤ r) (hs : r < 1) (hb : 0 < b) :
    ExpApprox (fun n => x n / y n) (a / b) r := by
  have hl := hy.limit hr hs
  obtain ⟨C, hC, hc⟩ := hx
  obtain ⟨D, hD, hd⟩ := hy
  refine ⟨(C + |a / b| * D) / (b/2), by positivity, ?_⟩
  filter_upwards [hc, hd, hl.eventually (lt_mem_nhds (show b/2 < b by linarith))] with n h k l
  have hn : 0 < y n := by linarith
  rw [show x n / y n - a / b = ((x n-a) - (a/b)*(y n-b)) / y n by field_simp; ring,
      abs_div, abs_of_pos hn, div_mul_eq_mul_div _ (b/2)]
  apply div_le_div₀ (by positivity) _ (by linarith : 0 < b/2) l.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, add_mul, mul_assoc]
  exact add_le_add h (mul_le_mul_of_nonneg_left k (abs_nonneg _))





theorem three_ratios {D F P : ℕ → ℝ} {c f p : ℝ}
    (hr : 0 ≤ r) (hs : r < 1) (hc : 0 < c) (hp : 0 ≤ p) (gap : p < f)
    (den : ExpApprox D c r) (ff : ExpApprox F (c*f) r) (pal : ExpApprox P (c*p) r) :
    (∀ᶠ n in atTop, 0 < D n ∧ 0 < F n) ∧
    ExpApprox (fun n => F n / D n) f r ∧
    ExpApprox (fun n => P n / D n) p r ∧
    ExpApprox (fun n => P n / F n) (p/f) r := by
  have hf := hp.trans_lt gap
  have hcf := mul_pos hc hf
  refine ⟨((den.limit hr hs).eventually (lt_mem_nhds hc)).and
    ((ff.limit hr hs).eventually (lt_mem_nhds hcf)), ?_, ?_, ?_⟩
  · simpa only [mul_div_cancel_left₀ _ hc.ne'] using ff.quot den hr hs hc
  · simpa only [mul_div_cancel_left₀ _ hc.ne'] using pal.quot den hr hs hc
  · simpa only [mul_div_mul_left _ _ hc.ne'] using pal.quot ff hr hs hcf

end FixFree


end
