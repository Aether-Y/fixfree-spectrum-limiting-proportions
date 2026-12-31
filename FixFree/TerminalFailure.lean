module

public import FixFree.BadEstimate

@[expose] public section


namespace FixFree.ReturnPaths

open Finset
noncomputable section
open scoped Classical

def PrefixRealizable (q : ℕ) (pal : Bool) (ν : List ℕ) : Prop :=
  ∀ (xs : List ℕ) (k : ℕ), k ≤ xs.length →
    0 < startState (xs.drop k) →
    realizes q pal (ν, (pathCounts q xs).take k)

theorem badKey_terminal_of_prefixRealizable
    {q t k v : ℕ} {pal : Bool} {ν p : List ℕ} {u : ℕ}
    (hcomplete : PrefixRealizable q pal ν)
    (ha : (p, u) ∈ badKeys q t pal ν k v) :
    u = 0 := by
  obtain ⟨hu, hl, hs, hx⟩ := mem_badKeys.mp ha
  by_contra hu0
  have hU : 0 < u := Nat.pos_of_ne_zero hu0
  have hbad : p ++ badStub u ∈ badPaths q t (v + u) pal ν k := hx
  have hfail := (mem_filter.mp hbad).2
  have hlen : k ≤ (p ++ badStub u).length := by
    simp [hl]
  have hstub : badStub u = [u] := by simp [badStub, hu0]
  have hstate : startState ((p ++ badStub u).drop k) = u := by
    rw [← hl, hstub]
    simp [startState]
  have hreal := hcomplete (p ++ badStub u) k hlen (by simpa [hstate] using hU)
  have hpass : prefixPassesQ q (realizes q pal) ν (p ++ badStub u) k :=
    (prefixPassesQ_realizes_iff q pal ν (p ++ badStub u) k).mpr hreal
  exact hfail.2 hpass

theorem badAll_terminal_of_prefixRealizable
    {q t v : ℕ} {pal : Bool} {ν : List ℕ}
    (hcomplete : PrefixRealizable q pal ν)
    {a : Sigma (fun _ : ℕ => List ℕ × ℕ)}
    (ha : a ∈ badAll q t pal ν v) :
    a.2.2 = 0 := by
  have htmp : a.1 ≤ v ∧ a.2 ∈ badKeys q t pal ν a.1 v := by
    simpa [badAll] using ha
  have hkey : a.2 ∈ badKeys q t pal ν a.1 v := htmp.2
  cases a with
  | mk k pair =>
    cases pair with
    | mk p u =>
      exact badKey_terminal_of_prefixRealizable hcomplete hkey

/-- If every positive-residual prefix is realizable, all leading first-failure
terms vanish at state zero. Consequently the local continuation count has the
same normalized leading constant as the unrestricted path count. -/
theorem good_explicit_of_prefixRealizable
    {q t : ℕ} {pal : Bool} {ν : List ℕ} {ρ r C : ℝ} {g : ℕ → ℝ}
    (hp : 0 < ρ) (hg : ρ < r) (hr : r < 1) (hc : 0 < C)
    (hu : ∀ u n : ℕ, |ρ^n * (B q u n : ℝ) - g u| ≤ C * r^n)
    (hg0 : g 0 = 0)
    (hcomplete : PrefixRealizable q pal ν)
    (hν : realizes q pal (ν, []))
    (hs : Summable (fun v => ((badAll q t pal ν v).card : ℝ) * (ρ/r)^v)) :
    ExpApprox (fun n => ρ^n * (((paths q t n).filter
      (fun xs => realizes q pal (ν, pathCounts q xs))).card : ℝ)) (g t) r := by
  have hterm (v : ℕ) :
      (∑ a ∈ badAll q t pal ν v, ρ^v * g a.2.2) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [badAll_terminal_of_prefixRealizable hcomplete ha, hg0]
    simp
  have hzero : (fun v => ∑ a ∈ badAll q t pal ν v, ρ^v * g a.2.2) =
      (fun _ => 0) := funext hterm
  have hsum : (∑' v, ∑ a ∈ badAll q t pal ν v, ρ^v * g a.2.2) = 0 := by
    rw [hzero]
    simp
  obtain ⟨_, happrox⟩ := good_explicit hp hg hr hc hu hν hs
  simpa [hsum] using happrox

end
end FixFree.ReturnPaths


end
