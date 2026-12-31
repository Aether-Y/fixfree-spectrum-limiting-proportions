module

public import FixFree.Main

@[expose] public section


/-!
The obstruction half of Corollary 1. A nonrealizable finite spectrum below
the target mass occupies one positive Perron head, and every continuation
over that head is excluded from the ordinary numerator.

The converse direction still needs a uniform estimate showing that terminal
first failures have zero limiting density when every strict subtarget
truncation is realizable.

The predicate below fixes the denominator depth to `s`, matching the existing
`heads` and `fiber` decomposition. The paper quantifies over every finite
spectrum, including vectors whose support extends past `s`. Translating that
statement requires a proved trailing-zero padding lemma and compatibility
under replacing `(a,s)` by `(a*q^d,s+d)`.
-/

namespace FixFree

open Filter Finset Topology ReturnPaths
open scoped Classical

/-- A finite length vector at the chosen denominator depth has mass below the
target when its integer numerator is strictly smaller than `a`. -/
def lowerHead (q a s : ℕ) (ν : List ℕ) : Prop :=
  ν.length = s ∧ scaledMass q ν < a

/-- Fixed-depth form of universal realizability below the target mass. -/
def allLowerHeadsRealizable (q a s : ℕ) : Prop :=
  ∀ ν : List ℕ, lowerHead q a s ν → realizes q false (ν, [])

theorem infeasible_head_forces_rate_lt_one
    {q a s : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (ν : List ℕ) (hνlen : ν.length = s)
    (hνmass : scaledMass q ν < a)
    (hνbad : ¬ realizes q false (ν, [])) :
    ∃ θ f p : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ p ∧ p < f ∧ f < 1 ∧
      spectrumRates q a s f p θ := by
  obtain ⟨ρ, r, hρ, hρr, hr, g, hg0, hgpos, C, hC, hu⟩ :=
    path_asymptotic_uniform hq
  have paths_est (t : ℕ) :
      ExpApprox (fun n => ρ ^ n * (B q t n : ℝ)) (g t) r :=
    ⟨C, hC.le, Eventually.of_forall (hu t)⟩
  have hdenLead := denominator_of_paths (a := a) (s := s) hq hρ
    (hρ.trans hρr) paths_est

  have hνhead : ν ∈ heads q a s := by
    apply (mem_heads hq).mpr
    exact ⟨hνlen, hνmass.le⟩
  let c : ℝ :=
    ∑ μ ∈ heads q a s, g (a - scaledMass q μ) / ρ ^ initialWeight q μ
  have hgNonneg (t : ℕ) : 0 ≤ g t := by
    cases t with
    | zero => simp [hg0]
    | succ n => exact (hgpos _ (by omega)).le
  have hc : 0 < c := by
    apply Finset.sum_pos' (fun μ hμ =>
      div_nonneg (hgNonneg _) (by positivity))
    refine ⟨List.replicate s 0,
      (mem_heads hq).mpr ⟨by simp, ?_⟩, ?_⟩
    · simp [scaled_zeros]
    · exact div_pos (hgpos _ (by rw [scaled_zeros]; omega)) (by positivity)
  have hden : leading q a s anySpec ρ r c := by
    simpa only [c] using hdenLead

  obtain ⟨x, hff⟩ := realized_leading hq hs hρ hρr hr hC hu false
  obtain ⟨y, hpal⟩ := realized_leading hq hs hρ hρr hr hC hu true

  let t := a - scaledMass q ν
  let w := initialWeight q ν
  have ht : 0 < t := by dsimp [t]; omega
  have hνfiber (n : ℕ) : fiber q a n (realizes q false) ν = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro xs hx
    have hreal : realizes q false (ν, pathCounts q xs) := (mem_filter.mp hx).2
    exact hνbad (by simpa using hreal.take 0)

  have hcount_gap (n : ℕ) :
      exactCount q a s anySpec (grid q a n) ≥
        exactCount q a s (realizes q false) (grid q a n) +
          (B q t (n + w) : ℝ) := by
    rw [unrestricted_card hq, fiber_card hq]
    let S := heads q a s
    let A : List ℕ → ℝ := fun μ =>
      (B q (a - scaledMass q μ) (n + initialWeight q μ) : ℝ)
    let F : List ℕ → ℝ := fun μ =>
      ((fiber q a n (realizes q false) μ).card : ℝ)
    have hpoint : A ν = F ν + (B q t (n + w) : ℝ) := by
      simp [A, F, hνfiber, t, w]
    have hrest (μ : List ℕ) (hμ : μ ∈ S.erase ν) : F μ ≤ A μ := by
      apply Nat.cast_le.mpr
      change (fiber q a n (realizes q false) μ).card ≤
        (paths q (a - scaledMass q μ) (n + initialWeight q μ)).card
      apply Finset.card_le_card
      intro z hz
      exact (Finset.mem_filter.mp hz).1
    rw [← Finset.sum_erase_add S A hνhead,
      ← Finset.sum_erase_add S F hνhead]
    change (∑ μ ∈ S.erase ν, A μ) + A ν ≥
      (∑ μ ∈ S.erase ν, F μ) + F ν + (B q t (n + w) : ℝ)
    rw [hpoint]
    linarith [Finset.sum_le_sum hrest]

  have hrpos : 0 < r := hρ.trans hρr
  have hB : Tendsto (fun n => ρ ^ n * (B q 1 n : ℝ)) atTop (𝓝 (g 1)) :=
    (paths_est 1).limit hrpos.le hr
  have hF : Tendsto
      (fun n => ρ ^ n * exactCount q a s (realizes q false) (grid q a n))
      atTop (𝓝 x) := hff.limit hrpos.le hr
  have hP : Tendsto
      (fun n => ρ ^ n * exactCount q a s (realizes q true) (grid q a n))
      atTop (𝓝 y) := hpal.limit hrpos.le hr
  have hBranch := (paths_est t).shift hρ (hρ.trans hρr) w
  have hBranchLimit : Tendsto
      (fun n => ρ ^ n * (B q t (n + w) : ℝ)) atTop (𝓝 (g t / ρ ^ w)) :=
    hBranch.limit hrpos.le hr
  have hBranchPos : 0 < g t / ρ ^ w :=
    div_pos (hgpos t ht) (pow_pos hρ _)
  have hD : Tendsto
      (fun n => ρ ^ n * exactCount q a s anySpec (grid q a n)) atTop (𝓝 c) :=
    hden.limit hrpos.le hr
  have hscaled (n : ℕ) :
      ρ ^ n * (exactCount q a s (realizes q false) (grid q a n) +
        (B q t (n + w) : ℝ)) ≤
      ρ ^ n * exactCount q a s anySpec (grid q a n) := by
    exact mul_le_mul_of_nonneg_left (hcount_gap n) (pow_nonneg hρ.le n)
  have hsumLimit := hF.add hBranchLimit
  have hgap : x + g t / ρ ^ w ≤ c := by
    apply le_of_tendsto_of_tendsto hsumLimit hD
    exact Eventually.of_forall (fun n => by
      simpa only [mul_add] using hscaled n)
  have hstrict : x < c := lt_of_lt_of_le
    (lt_add_of_pos_right x hBranchPos) hgap

  obtain ⟨θ, hθ, hθ1, hρθ⟩ := choose_rate q hr
  have hbase : Tendsto (fun n => ρ ^ n * (B q 1 n : ℝ)) atTop (𝓝 (g 1)) := hB
  have hratios := concrete_ratios hq ha hs hρ hρr hr
    hθ hθ1 hρθ (hgpos 1 Nat.one_pos) hc hbase hden hff hpal
  obtain ⟨hp, hpf, _, hrates⟩ := hratios
  have hf_lt : x / c < 1 := (div_lt_one hc).2 hstrict
  exact ⟨θ, x / c, y / c, hθ, hθ1, hp, hpf, hf_lt, hrates⟩

theorem not_all_lower_heads_forces_rate_lt_one
    {q a s : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (hnot : ¬ allLowerHeadsRealizable q a s) :
    ∃ θ f p : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ p ∧ p < f ∧ f < 1 ∧
      spectrumRates q a s f p θ := by
  unfold allLowerHeadsRealizable at hnot
  obtain ⟨ν, hν⟩ := not_forall.mp hnot
  obtain ⟨⟨hνlen, hνmass⟩, hνbad⟩ := Classical.not_imp.mp hν
  exact infeasible_head_forces_rate_lt_one hq ha hs ν hνlen hνmass hνbad

theorem infeasible_head_rules_out_unit_rate
    {q a s : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (ν : List ℕ) (hνlen : ν.length = s)
    (hνmass : scaledMass q ν < a)
    (hνbad : ¬ realizes q false (ν, []))
    {θ p : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hunit : spectrumRates q a s 1 p θ) : False := by
  obtain ⟨θ₀, f₀, p₀, hθ₀, hθ₀1, _, _, hf₀, hr₀⟩ :=
    infeasible_head_forces_rate_lt_one hq ha hs ν hνlen hνmass hνbad
  have hlim₀ := hr₀.1.2.1.limit hθ₀.le hθ₀1
  have hlim₁ := hunit.1.2.1.limit hθ.le hθ1
  have heq : f₀ = 1 := tendsto_nhds_unique hlim₀ hlim₁
  linarith


/-- Unit limiting rate rules out every infeasible fixed-depth lower head. -/
theorem unit_rate_implies_all_lower_heads_realizable
    {q a s : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    {θ p : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hunit : spectrumRates q a s 1 p θ) :
    allLowerHeadsRealizable q a s := by
  intro ν hν
  rcases hν with ⟨hνlen, hνmass⟩
  by_contra hνbad
  exact infeasible_head_rules_out_unit_rate hq ha hs ν hνlen hνmass
    hνbad hθ hθ1 hunit
/-- A fixed spectrum-rate witness cannot have ordinary limit exactly one
when one lower head is infeasible. -/
theorem infeasible_head_forces_nonunit
    {q a s : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (ν : List ℕ) (hνlen : ν.length = s)
    (hνmass : scaledMass q ν < a)
    (hνbad : ¬ realizes q false (ν, []))
    {θ f p : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hrates : spectrumRates q a s f p θ) : f ≠ 1 := by
  intro hf
  apply infeasible_head_rules_out_unit_rate hq ha hs ν hνlen hνmass hνbad hθ hθ1
  simpa [hf] using hrates

/-- With the standard upper bound f≤1, the same obstruction gives f<1. -/
theorem infeasible_head_forces_lt_one
    {q a s : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (ν : List ℕ) (hνlen : ν.length = s)
    (hνmass : scaledMass q ν < a)
    (hνbad : ¬ realizes q false (ν, []))
    {θ f p : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hf : f ≤ 1) (hrates : spectrumRates q a s f p θ) : f < 1 := by
  exact lt_of_le_of_ne hf (infeasible_head_forces_nonunit hq ha hs ν hνlen
    hνmass hνbad hθ hθ1 hrates)

end FixFree





end
