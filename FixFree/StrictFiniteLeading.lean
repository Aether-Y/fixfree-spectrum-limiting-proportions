module

public import FixFree.TerminalPath
public import FixFree.KeyMass

@[expose] public section


namespace FixFree

open ReturnPaths Finset Filter
open scoped Classical

variable {q a s : ℕ} {ρ r C : ℝ} {g : ℕ → ℝ}

/-- Conditional leading asymptotics from the manuscript's strict-finite
realizability hypothesis. The path restriction is explicit in the theorem
and prevents malformed continuations from being treated as spectra. -/
theorem leading_of_allStrictFiniteRealizable
    (hq : 2 ≤ q) (hs : a < q^s)
    (hp : 0 < ρ) (hg : ρ < r) (hr : r < 1) (hc : 0 < C)
    (hg0 : g 0 = 0)
    (hu : ∀ u n : ℕ, |ρ^n * (B q u n : ℝ) - g u| ≤ C * r^n)
    (hAll : AllStrictFiniteRealizable q a s)
    (hbase : ∀ ν, ν ∈ heads q a s → realizes q false (ν, [])) :
    leading q a s (realizes q false) ρ r
      (∑ ν ∈ heads q a s, g (a - scaledMass q ν) /
        ρ ^ initialWeight q ν) := by
  apply leading_of_fibers hq
  intro ν hν
  have hνhead := (mem_heads hq).mp hν
  let t := a - scaledMass q ν
  have hmass : scaledMass q ν + t = a := by
    dsimp [t]
    omega
  have hprefix : PathPrefixRealizable q ν t :=
    allStrictFinite_to_pathPrefixRealizable hq hνhead.1 hmass hAll
  have h0 : realizes q false (ν, []) := hbase ν hν
  have hx := good_explicit_of_pathPrefixRealizable hp hg hr hc hu hg0
    hprefix h0 (key_summable hq hs hν hp hg false)
  exact hx.shift hp (hp.trans hg) (initialWeight q ν)

end FixFree


end
