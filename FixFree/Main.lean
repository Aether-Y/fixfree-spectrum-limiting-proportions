module

public import FixFree.GapLimit
public import FixFree.KeyMass
public import FixFree.BadEstimate

@[expose] public section


namespace FixFree
open ReturnPaths Finset Filter
open scoped Classical

variable {q a s : ℕ} {ρ r C : ℝ} {g : ℕ → ℝ}

theorem realized_leading (hq : 2 ≤ q) (hs : a < q^s)
    (hp : 0 < ρ) (hg : ρ < r) (hr : r < 1) (hc : 0 < C)
    (hu : ∀ u n : ℕ, |ρ^n * (B q u n : ℝ) - g u| ≤ C * r^n)
    (pal : Bool) : ∃ x, leading q a s (realizes q pal) ρ r x := by
  have h (ν : List ℕ) : ∃ x : ℝ, ν ∈ heads q a s → ExpApprox
      (fun n => ρ^n * ((fiber q a n (realizes q pal) ν).card : ℝ)) x r := by
    by_cases hν : ν ∈ heads q a s
    · by_cases h0 : realizes q pal (ν,[])
      · obtain ⟨x,hx⟩ := good_asymptotic hp hg hr hc hu h0 (key_summable hq hs hν hp hg pal)
        exact ⟨_,fun _ => hx.shift hp (hp.trans hg) (initialWeight q ν)⟩
      · refine ⟨0,fun _ => ⟨0,le_rfl,Eventually.of_forall fun n => ?_⟩⟩
        have he : fiber q a n (realizes q pal) ν = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro xs hx
          exact h0 (by simpa using ((mem_filter.mp hx).2.take 0))
        simp [he]
    · exact ⟨0,fun h' => (hν h').elim⟩
  choose x hx using h
  exact ⟨_,leading_of_fibers hq hx⟩

/-- The simultaneous ratio estimates and strict separation on actual finite spectra. -/
theorem main_rates (hq : 2 ≤ q) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ a s : ℕ, 0 < a → a < q^s →
      ∃ f p : ℝ, 0 ≤ p ∧ p < f ∧ f ≤ 1 ∧ spectrumRates q a s f p θ := by
  obtain ⟨ρ,r,hp,hpr,hr,g,hz,hpos,C,hc,hu⟩ := path_asymptotic_uniform hq
  obtain ⟨θ,hθ,hθ',hθr⟩ := choose_rate q hr
  refine ⟨θ,hθ,hθ',?_⟩
  intro a s ha hs
  have paths_est (t : ℕ) : ExpApprox (fun n => ρ^n * (B q t n : ℝ)) (g t) r :=
    ⟨C,hc.le,Eventually.of_forall (hu t)⟩
  have den := denominator_of_paths (a:=a) (s:=s) hq hp (hp.trans hpr) paths_est
  have positive : 0 < ∑ ν ∈ heads q a s, g (a-scaledMass q ν) / ρ^initialWeight q ν := by
    have hn (t : ℕ) : 0 ≤ g t := by
      cases t with
      | zero => exact hz.ge
      | succ n => exact (hpos _ (by omega)).le
    apply Finset.sum_pos' (fun ν _ => div_nonneg (hn _) (by positivity))
    refine ⟨List.replicate s 0,(mem_heads hq).mpr (by simp [scaled_zeros]),?_⟩
    exact div_pos (hpos _ (by rw [scaled_zeros];omega)) (by positivity)
  obtain ⟨x,hx⟩ := realized_leading hq hs hp hpr hr hc hu false
  obtain ⟨y,hy⟩ := realized_leading hq hs hp hpr hr hc hu true
  exact ⟨_,_,concrete_ratios hq ha hs hp hpr hr hθ hθ' hθr (hpos 1 Nat.one_pos)
    positive ((paths_est 1).limit (hp.trans hpr).le hr) den hx hy⟩
end FixFree


end
