module

public import FixFree.BadEstimate
public import FixFree.StrictFiniteBridge

@[expose] public section


namespace FixFree.ReturnPaths

open Finset
noncomputable section
open scoped Classical

theorem badKey_terminal_of_pathPrefixRealizable
    {q t k v : ℕ} {ν p : List ℕ} {u : ℕ}
    (hcomplete : PathPrefixRealizable q ν t)
    (ha : (p, u) ∈ badKeys q t false ν k v) : u = 0 := by
  obtain ⟨hu, hl, hs, hx⟩ := mem_badKeys.mp ha
  by_contra hu0
  have hU : 0 < u := Nat.pos_of_ne_zero hu0
  have hbad : p ++ badStub u ∈ badPaths q t (v + u) false ν k := hx
  have hfilter := mem_filter.mp hbad
  obtain ⟨hpath, hstart, _⟩ := mem_paths.mp hfilter.1
  have hlen : k ≤ (p ++ badStub u).length := by simp [hl]
  have hstate : startState ((p ++ badStub u).drop k) = u := by
    rw [← hl]
    simp [badStub, hu0, startState]
  have hreal := hcomplete (p ++ badStub u) k hpath hstart hlen
    (by simpa [hstate] using hU)
  have hpass : prefixPassesQ q (realizes q false) ν (p ++ badStub u) k :=
    (prefixPassesQ_realizes_iff q false ν (p ++ badStub u) k).mpr hreal
  exact hfilter.2.2 hpass

theorem badAll_terminal_of_pathPrefixRealizable
    {q t v : ℕ} {ν : List ℕ}
    (hcomplete : PathPrefixRealizable q ν t)
    {a : Sigma (fun _ : ℕ => List ℕ × ℕ)}
    (ha : a ∈ badAll q t false ν v) : a.2.2 = 0 := by
  have htmp : a.1 ≤ v ∧ a.2 ∈ badKeys q t false ν a.1 v := by
    simpa [badAll] using ha
  cases a with
  | mk k pair =>
    cases pair with
    | mk p u => exact badKey_terminal_of_pathPrefixRealizable hcomplete htmp.2

theorem good_explicit_of_pathPrefixRealizable
    {q t : ℕ} {ν : List ℕ} {ρ r C : ℝ} {g : ℕ → ℝ}
    (hp : 0 < ρ) (hg : ρ < r) (hr : r < 1) (hc : 0 < C)
    (hu : ∀ u n : ℕ, |ρ^n * (B q u n : ℝ) - g u| ≤ C * r^n)
    (hg0 : g 0 = 0) (hcomplete : PathPrefixRealizable q ν t)
    (hν : realizes q false (ν, []))
    (hs : Summable (fun v => ((badAll q t false ν v).card : ℝ) * (ρ/r)^v)) :
    ExpApprox (fun n => ρ^n * (((paths q t n).filter
      (fun xs => realizes q false (ν, pathCounts q xs))).card : ℝ)) (g t) r := by
  have hterm (v : ℕ) :
      (∑ a ∈ badAll q t false ν v, ρ^v * g a.2.2) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [badAll_terminal_of_pathPrefixRealizable hcomplete ha, hg0]
    simp
  have hzero : (fun v => ∑ a ∈ badAll q t false ν v, ρ^v * g a.2.2) =
      (fun _ => 0) := funext hterm
  have hsum : (∑' v, ∑ a ∈ badAll q t false ν v, ρ^v * g a.2.2) = 0 := by
    rw [hzero]
    simp
  obtain ⟨_, happrox⟩ := good_explicit hp hg hr hc hu hν hs
  simpa [hsum] using happrox

end
end FixFree.ReturnPaths



end
