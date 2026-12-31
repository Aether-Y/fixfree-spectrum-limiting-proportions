module

public import FixFree.Cumulative

@[expose] public section


open Filter
namespace FixFree

def Rates (D F P : ℕ → ℝ) (f p r : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < D n ∧ 0 < F n) ∧
  ExpApprox (fun n => F n / D n) f r ∧
  ExpApprox (fun n => P n / D n) p r ∧
  ExpApprox (fun n => P n / F n) (p/f) r

noncomputable def total (x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), x i

variable {D F P : ℕ → ℝ} {c f p ρ r : ℝ}

theorem unscale (hρ : 0 < ρ)
    (h : Rates (fun n => ρ^n * D n) (fun n => ρ^n * F n) (fun n => ρ^n * P n) f p r) :
    Rates D F P f p r := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hp (n : ℕ) : 0 < ρ^n := pow_pos hρ _
  refine ⟨?_, ?_⟩
  · filter_upwards [h1] with n hn
    exact ⟨pos_of_mul_pos_right hn.1 (hp n).le, pos_of_mul_pos_right hn.2 (hp n).le⟩
  · simpa only [mul_div_mul_left _ _ (hp _).ne'] using
      (And.intro h2 (And.intro h3 h4))

/-- Index n is the common admissible budget. The finite initial exceptions
can be arbitrary, since all three estimates hold only eventually. -/
theorem exact_and_total (hρ : 0 < ρ) (hg : ρ < r) (hr : r < 1)
    (hc : 0 < c) (hp : 0 ≤ p) (gap : p < f)
    (den : ExpApprox (fun n => ρ^n * D n) c r)
    (ff : ExpApprox (fun n => ρ^n * F n) (c*f) r)
    (pal : ExpApprox (fun n => ρ^n * P n) (c*p) r) :
    Rates D F P f p r ∧ Rates (total D) (total F) (total P) f p r := by
  have h := (hρ.trans hg).le
  refine ⟨unscale hρ (three_ratios h hr hc hp gap den ff pal), unscale hρ ?_⟩
  have a := ff.cumulative_sum hρ.le hg hr
  have b := pal.cumulative_sum hρ.le hg hr
  rw [mul_comm c, mul_div_assoc, mul_comm f] at a
  rw [mul_comm c, mul_div_assoc, mul_comm p] at b
  exact three_ratios h hr (div_pos hc (sub_pos.mpr (hg.trans hr))) hp gap
    (den.cumulative_sum hρ.le hg hr) a b

end FixFree


end
