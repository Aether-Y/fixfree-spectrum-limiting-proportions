module

public import FixFree.LowerPadding
public import FixFree.ThreeQuarters

@[expose] public section


namespace FixFree

/-- The two-layer obstruction from the extension manuscript can be consumed
by the fixed-mass rate obstruction whenever its denominator padding fits. -/
theorem two_layer_lower_head_forces_lt_one
    {q a s t : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (ht : 0 < t) (hfit : 2 * t ≤ s)
    (hmass : scaledMass q (twoLayer q t (q^t / 2)) * q^(s - 2*t) < a)
    {θ f p : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hf : f ≤ 1)
    (hrates : spectrumRates q a s f p θ) : f < 1 := by
  have hlen : (twoLayer q t (q^t / 2)).length = 2 * t :=
    two_layer_length q (q^t / 2) ht
  have hbad : ¬ realizes q false (twoLayer q t (q^t / 2), []) :=
    two_layer_obstruction q (q^t / 2) ht
  exact infeasible_shorter_spectrum_forces_lt_one hq ha hs hlen hfit
    hmass hbad hθ hθ1 hf hrates

/-- Convert the real Kraft-ratio form of a shorter-spectrum bound into the
integer padded-mass inequality consumed by the lower-head obstruction. -/
theorem two_layer_ratio_to_padded_mass
    {q a s t M : ℕ} (hq : 0 < q) (hfit : 2 * t ≤ s)
    (hfrac : (M : ℝ) / (q : ℝ)^(2*t) < (a : ℝ) / (q : ℝ)^s) :
    M * q^(s - 2*t) < a := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : (q : ℝ)^s = (q : ℝ)^(2*t) * (q : ℝ)^(s - 2*t) := by
    rw [← pow_add]
    congr 1
    omega
  have hfrac' :
      ((M : ℝ) * (q : ℝ)^(s - 2*t)) / (q : ℝ)^s <
        (a : ℝ) / (q : ℝ)^s := by
    calc
      ((M : ℝ) * (q : ℝ)^(s - 2*t)) / (q : ℝ)^s =
          (M : ℝ) / (q : ℝ)^(2*t) := by
        rw [hpow]
        field_simp
      _ < (a : ℝ) / (q : ℝ)^s := hfrac
  have hreal : (M : ℝ) * (q : ℝ)^(s - 2*t) < (a : ℝ) := by
    have hh := (div_lt_iff₀ (by positivity)).mp hfrac'
    calc
      (M : ℝ) * (q : ℝ)^(s - 2*t) < (a : ℝ) / (q : ℝ)^s * (q : ℝ)^s := hh
      _ = (a : ℝ) := by field_simp
  exact_mod_cast hreal
/-- The real-ratio form directly yields the strict rate loss. -/
theorem two_layer_ratio_forces_lt_one
    {q a s t : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (ht : 0 < t) (hfit : 2 * t ≤ s)
    (hfrac :
      (scaledMass q (twoLayer q t (q^t / 2)) : ℝ) / (q : ℝ)^(2*t) <
        (a : ℝ) / (q : ℝ)^s)
    {θ f p : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hf : f ≤ 1)
    (hrates : spectrumRates q a s f p θ) : f < 1 := by
  apply two_layer_lower_head_forces_lt_one hq ha hs ht hfit
    (two_layer_ratio_to_padded_mass (by omega) hfit hfrac) hθ hθ1 hf hrates
end FixFree




end
