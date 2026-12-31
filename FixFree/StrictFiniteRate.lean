module

public import FixFree.StrictFiniteLeading
public import FixFree.Main

@[expose] public section


namespace FixFree

open ReturnPaths Finset Filter Topology
open scoped Classical

variable {q a s : ℕ} {ρ r C : ℝ} {g : ℕ → ℝ}

/-- Conditional rate bridge from strict finite spectra to ordinary unit rate.
The hypotheses are explicit, so this theorem does not identify the missing
strict-finite realization theorem with a global theorem. -/
theorem allStrictFinite_unit_rate
    (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (hp : 0 < ρ) (hg : ρ < r) (hr : r < 1) (hc : 0 < C)
    (hg0 : g 0 = 0)
    (hgpos : ∀ t : ℕ, 0 < t → 0 < g t)
    (hu : ∀ u n : ℕ, |ρ^n * (B q u n : ℝ) - g u| ≤ C * r^n)
    (hAll : AllStrictFiniteRealizable q a s)
    (hbase : ∀ ν, ν ∈ heads q a s → realizes q false (ν, [])) :
    ∃ θ p : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ p ∧ p < 1 ∧
      spectrumRates q a s 1 p θ := by
  let paths_est : ∀ t : ℕ, ExpApprox
      (fun n => ρ^n * (B q t n : ℝ)) (g t) r := by
    intro t
    exact ⟨C, hc.le, Eventually.of_forall (hu t)⟩
  have hden : leading q a s anySpec ρ r
      (∑ ν ∈ heads q a s, g (a - scaledMass q ν) /
        ρ ^ initialWeight q ν) :=
    denominator_of_paths (a := a) (s := s) hq hp (hp.trans hg) paths_est
  have hlead : leading q a s (realizes q false) ρ r
      (∑ ν ∈ heads q a s, g (a - scaledMass q ν) /
        ρ ^ initialWeight q ν) :=
    leading_of_allStrictFiniteRealizable hq hs hp hg hr hc hg0 hu hAll hbase
  obtain ⟨ypal, hpal⟩ := realized_leading hq hs hp hg hr hc hu true
  obtain ⟨θ, hθ, hθ1, hθr⟩ := choose_rate q hr
  have hB : Tendsto (fun n => ρ^n * (B q 1 n : ℝ)) atTop
      (𝓝 (g 1)) :=
    (paths_est 1).limit (hp.trans hg).le hr
  let c : ℝ := ∑ ν ∈ heads q a s, g (a - scaledMass q ν) /
      ρ ^ initialWeight q ν
  have hcpos : 0 < c := by
    have hgn (t : ℕ) : 0 ≤ g t := by
      cases t with
      | zero => simp [hg0]
      | succ n => exact (hgpos (n + 1) (by omega)).le
    apply Finset.sum_pos' (fun ν hν =>
      div_nonneg (hgn _) (by positivity))
    refine ⟨List.replicate s 0, (mem_heads hq).mpr ?_, ?_⟩
    · simp [scaled_zeros, ha.le]
    · exact div_pos (by simpa [scaled_zeros] using hgpos a ha) (by positivity)
  obtain ⟨hres, hgap, hle, hrates⟩ :=
    concrete_ratios hq ha hs hp hg hr hθ hθ1 hθr
      (hgpos 1 Nat.one_pos) hcpos hB hden hlead hpal
  have hres' : spectrumRates q a s 1 (ypal / c) θ := by
    simpa [c, div_self hcpos.ne'] using hrates
  exact ⟨θ, ypal / c, hθ, hθ1, hres, by simpa [c, div_self hcpos.ne'] using hgap, hres'⟩

end FixFree


end
