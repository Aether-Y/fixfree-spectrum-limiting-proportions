module

public import FixFree.Main
public import FixFree.HalfDensity

@[expose] public section


/-!
Bridge theorem for the compact paper `paper/fixfree-spectrum-ieee/main.tex`.

`Main.main_rates` proves the stronger exponential estimates used by the
simplified manuscript. This file records the exact interface stated in the
compact paper, including the half-Kraft conclusion `f = 1`.
-/

namespace FixFree

open Filter Topology
noncomputable section

/-- A full limit has the same value on every fixed arithmetic residue class. -/
theorem tendsto_nat_affine {x : ℕ → ℝ} {L : ℝ}
    (hx : Tendsto x atTop (𝓝 L)) (d r : ℕ) (hd : 0 < d) :
    Tendsto (fun n => x (d * n + r)) atTop (𝓝 L) := by
  apply hx.comp
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  have hmul : n ≤ d * n := Nat.le_mul_of_pos_left n hd
  omega

 theorem paper_main_rates {q : ℕ} (hq : 2 ≤ q) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ a s : ℕ, 0 < a → a < q^s →
      ∃ f p : ℝ, 0 < f ∧ 0 ≤ p ∧ p ≤ f ∧ f ≤ 1 ∧
        spectrumRates q a s f p θ ∧
        (2 * a ≤ q^s → f = 1) := by
  obtain ⟨θ, hθ, hθ1, hall⟩ := main_rates hq
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro a s ha hs
  obtain ⟨f, p, hp, hpf, hf, hrates⟩ := hall a s ha hs
  have hfpos : 0 < f := lt_of_le_of_lt hp hpf
  have hple : p ≤ f := hpf.le
  by_cases hhalf : 2 * a ≤ q^s
  · have hcounts := half_counts hq hhalf
    have hden_eq : cumulativeCount q a s (realizes q false) =
        cumulativeCount q a s anySpec := hcounts.1
    have hratio_one :
        Tendsto (fun n => cumulativeCount q a s (realizes q false) n /
          cumulativeCount q a s anySpec n) atTop (𝓝 (1 : ℝ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hrates.1.1] with n hn
      rw [hden_eq]
      exact (div_self hn.1.ne').symm
    have hratio_f := hrates.1.2.1.limit (le_of_lt hθ) hθ1
    have hf_eq : f = 1 := tendsto_nhds_unique hratio_f hratio_one
    refine ⟨f, p, hfpos, hp, hple, hf, ?_, ?_⟩
    · simpa [hf_eq] using hrates
    · exact fun _ => hf_eq
  · exact ⟨f, p, hfpos, hp, hple, hf, hrates, fun h => (hhalf h).elim⟩


/-- The `Rates` package exposes the three ordinary limits used in the paper. -/
theorem rates_limits {D F P : ℕ → ℝ} {f p θ : ℝ}
    (h : Rates D F P f p θ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    Tendsto (fun n => F n / D n) atTop (𝓝 f) ∧
    Tendsto (fun n => P n / D n) atTop (𝓝 p) ∧
    Tendsto (fun n => P n / F n) atTop (𝓝 (p / f)) := by
  exact ⟨h.2.1.limit hθ hθ1, h.2.2.1.limit hθ hθ1,
    h.2.2.2.limit hθ hθ1⟩

/-- Direct limit form of the compact paper's main theorem. -/
theorem paper_main_limits {q : ℕ} (hq : 2 ≤ q) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ a s : ℕ, 0 < a → a < q^s →
      ∃ f p : ℝ, 0 < f ∧ 0 ≤ p ∧ p ≤ f ∧ f ≤ 1 ∧
        Tendsto (fun m => cumulativeCount q a s (realizes q false) m /
          cumulativeCount q a s anySpec m) atTop (𝓝 f) ∧
        Tendsto (fun m => cumulativeCount q a s (realizes q true) m /
          cumulativeCount q a s anySpec m) atTop (𝓝 p) ∧
        Tendsto (fun m => cumulativeCount q a s (realizes q true) m /
          cumulativeCount q a s (realizes q false) m) atTop (𝓝 (p / f)) ∧
        (2 * a ≤ q^s → f = 1) := by
  obtain ⟨θ, hθ, hθ1, hall⟩ := paper_main_rates hq
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro a s ha hs
  obtain ⟨f, p, hf, hp, hpf, hf1, hrates, hhalf⟩ := hall a s ha hs
  have hlim := rates_limits hrates.1 (le_of_lt hθ) hθ1
  exact ⟨f, p, hf, hp, hpf, hf1, hlim.1, hlim.2.1, hlim.2.2, hhalf⟩

/-- The three paper ratios have the same limit on every `m mod (q-1)`
subsequence. -/
theorem paper_main_residue_limits {q : ℕ} (hq : 2 ≤ q) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ a s : ℕ, 0 < a → a < q^s →
      ∃ f p : ℝ, 0 < f ∧ 0 ≤ p ∧ p ≤ f ∧ f ≤ 1 ∧
        (Tendsto (fun m => cumulativeCount q a s (realizes q false) m /
          cumulativeCount q a s anySpec m) atTop (𝓝 f)) ∧
        (Tendsto (fun m => cumulativeCount q a s (realizes q true) m /
          cumulativeCount q a s anySpec m) atTop (𝓝 p)) ∧
        (Tendsto (fun m => cumulativeCount q a s (realizes q true) m /
          cumulativeCount q a s (realizes q false) m) atTop (𝓝 (p / f))) ∧
        (∀ r₀ : ℕ,
          Tendsto (fun n => cumulativeCount q a s (realizes q false)
            ((q - 1) * n + r₀) /
            cumulativeCount q a s anySpec ((q - 1) * n + r₀)) atTop (𝓝 f) ∧
          Tendsto (fun n => cumulativeCount q a s (realizes q true)
            ((q - 1) * n + r₀) /
            cumulativeCount q a s anySpec ((q - 1) * n + r₀)) atTop (𝓝 p) ∧
          Tendsto (fun n => cumulativeCount q a s (realizes q true)
            ((q - 1) * n + r₀) /
            cumulativeCount q a s (realizes q false) ((q - 1) * n + r₀))
            atTop (𝓝 (p / f))) ∧
        (2 * a ≤ q^s → f = 1) := by
  obtain ⟨θ, hθ, hθ1, hall⟩ := paper_main_limits hq
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro a s ha hs
  obtain ⟨f, p, hf, hp, hpf, hf1, hD, hP, hPF, hhalf⟩ := hall a s ha hs
  have hd : 0 < q - 1 := by omega
  refine ⟨f, p, hf, hp, hpf, hf1, hD, hP, hPF, ?_, hhalf⟩
  intro r₀
  exact ⟨tendsto_nat_affine hD (q - 1) r₀ hd,
    tendsto_nat_affine hP (q - 1) r₀ hd,
    tendsto_nat_affine hPF (q - 1) r₀ hd⟩

end
end FixFree




end
