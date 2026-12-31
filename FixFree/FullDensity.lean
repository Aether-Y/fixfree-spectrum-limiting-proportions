module

public import FixFree.OneCriterion
public import FixFree.StrictFiniteRate
public import FixFree.PaperMain
public import FixFree.ThreeQuarters
public import FixFree.ThreeQuartersExtension

@[expose] public section

namespace FixFree
open Finset Filter Topology ReturnPaths
open scoped Classical
noncomputable section

variable {q a s m : ℕ}

def coreRatio (q a s : ℕ) (m : ℕ) : ℝ :=
  exactCount q a s (realizes q false) m / exactCount q a s anySpec m

def exactUnit (q a s : ℕ) : Prop :=
  Tendsto (fun n => coreRatio q a s (grid q a n)) atTop (𝓝 1)

def cumUnit (q a s : ℕ) : Prop :=
  Tendsto (fun m => cumulativeCount q a s (realizes q false) m /
    cumulativeCount q a s anySpec m) atTop (𝓝 (1 : ℝ))

theorem exact_limit (hq : 2 ≤ q) {θ f p : ℝ} (ht : 0 < θ) (ht' : θ < 1)
    (hspec : spectrumRates q a s f p θ) :
    Tendsto (fun n => coreRatio q a s (grid q a n)) atTop (𝓝 f) := by
  have htend : Tendsto (grid q a) atTop atTop := (grid_strict hq).tendsto_atTop
  have h := (hspec.2.2.1.limit ht.le ht').comp htend
  apply h.congr'
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply, coreRatio, previousExact_grid hq]

def move : Spec → Spec
  | (ν, []) => (ν ++ [0], [])
  | (ν, n :: ns) => (ν ++ [n], ns)

theorem not_nil {ν ns : List ℕ} (hq : 2 ≤ q) (hm : a < m)
    (h : admissible q a s (ν, ns)) (he : size (ν, ns) = m) : ns ≠ [] := by
  intro hz
  subst ns
  have hw := h.2.2
  simp only [List.append_nil, List.length_nil, pow_zero, mul_one] at hw
  simp [size] at he
  have := initialWeight_exact hq ν
  omega

theorem count_step (hq : 2 ≤ q) (hm : a * q < m) (b : Spec → Prop)
    (hb : ∀ u v : Spec, u.1 ++ u.2 = v.1 ++ v.2 → b u → b v) :
    exactCount q a s b m = exactCount q (a * q) (s + 1) b m := by
  have hm' : a < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right a (by omega : 0 < q)) hm
  unfold exactCount
  congr 1
  apply Finset.card_bij (fun v _ => move v)
  · rintro ⟨ν, ns⟩ hv
    obtain ⟨h, he, hb'⟩ := (mem_exact hq).mp hv
    have hn := not_nil hq hm' h he
    cases ns with
    | nil => contradiction
    | cons n ns =>
      rcases h with ⟨hl, ht, hk⟩
      change ν.length = s at hl
      change scaledMass q (ν ++ n :: ns) = a * q ^ (n :: ns).length at hk
      refine (mem_exact hq).mpr ⟨⟨?_, ht.2, ?_⟩, ?_, hb _ _ ?_ hb'⟩
      · simp [move, hl]
      · simpa [move, pow_succ', Nat.mul_assoc] using hk
      · simpa [size, move] using he
      · simp [move]
  · rintro ⟨ν, ns⟩ hv ⟨μ, ms⟩ hw he
    obtain ⟨h, hsize, _⟩ := (mem_exact hq).mp hv
    obtain ⟨g, gsize, _⟩ := (mem_exact hq).mp hw
    have hn := not_nil hq hm' h hsize
    have hk := not_nil hq hm' g gsize
    cases ns with
    | nil => contradiction
    | cons n ns =>
      cases ms with
      | nil => contradiction
      | cons j js =>
        simp only [move, Prod.mk.injEq, List.append_singleton_inj] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        rfl
  · rintro ⟨μ, ns⟩ hw
    obtain ⟨g, ge, gb⟩ := (mem_exact hq).mp hw
    have hn := not_nil hq hm g ge
    have hlen : μ.length = s + 1 := g.1
    have eq : ∃ ν n, μ = ν ++ [n] := by
      cases h : μ.reverse with
      | nil =>
        have hz := congrArg List.reverse h
        simp at hz
        simp [hz] at hlen
      | cons n l =>
        exact ⟨l.reverse, n, by simpa using congrArg List.reverse h⟩
    obtain ⟨ν, n, rfl⟩ := eq
    rcases g with ⟨_, ht, hk⟩
    change scaledMass q ((ν ++ [n]) ++ ns) = a * q * q ^ ns.length at hk
    refine ⟨(ν, n :: ns), (mem_exact hq).mpr ⟨⟨?_, ⟨Or.inr hn, ht⟩, ?_⟩, ?_, hb _ _ ?_ gb⟩, rfl⟩
    · simpa using hlen
    · simpa [pow_succ', Nat.mul_assoc] using hk
    · simpa [size] using ge
    · simp

theorem exactUnit.deeper (h : exactUnit q a s) (hq : 2 ≤ q) :
    exactUnit q (a * q) (s + 1) := by
  unfold exactUnit at *
  apply (h.comp (tendsto_add_atTop_nat a)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have eq : grid q a (n + a) = grid q (a * q) n := by
    rw [grid, grid, Nat.mul_add, Nat.sub_mul q 1 a, one_mul, Nat.mul_comm q a]
    have := Nat.le_mul_of_pos_right a (show 0 < q by omega)
    omega
  have hm : a * q < grid q (a * q) n := by
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hn)
  simp only [Function.comp_apply, eq, coreRatio]
  rw [count_step hq hm (realizes q false) (by
        intro u v e hu
        exact hu.of_prefix ⟨[], by simp [e]⟩),
      count_step hq hm anySpec (by intros; trivial)]

theorem exactUnit.refine_depth (h : exactUnit q a s) (hq : 2 ≤ q) (d : ℕ) :
    exactUnit q (a * q ^ d) (s + d) := by
  induction d with
  | zero => simpa
  | succ d ih => simpa only [pow_succ, ← Nat.mul_assoc, Nat.add_assoc] using ih.deeper hq

theorem necessary (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q ^ s)
    (h : exactUnit q a s) : AllStrictFiniteRealizable q a s := by
  rintro ⟨ν, ns⟩ ⟨hlen, hm⟩
  change ν.length = s at hlen
  change scaledMass q (ν ++ ns) < a * q ^ ns.length at hm
  have hd := h.refine_depth hq ns.length
  have ha' : 0 < a * q ^ ns.length := Nat.mul_pos ha (Nat.pow_pos (by omega))
  have hs' : a * q ^ ns.length < q ^ (s + ns.length) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos (by omega))
  have e : (ν ++ ns).length = s + ns.length := by simp [hlen]
  by_contra hn
  have hbad : ¬ realizes q false (ν ++ ns, []) := by
    intro hx
    exact hn (hx.of_prefix ⟨[], rfl⟩)
  obtain ⟨θ, f, p, ht, ht', _, _, hf, hh⟩ :=
    infeasible_head_forces_rate_lt_one hq ha' hs' _ e hm hbad
  exact hf.ne (tendsto_nhds_unique (exact_limit hq ht ht' hh) hd)

theorem sufficient (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q ^ s)
    (hall : AllStrictFiniteRealizable q a s) : exactUnit q a s := by
  obtain ⟨ρ, r, hp, hg, hr, g, hz, hpos, C, hc, hu⟩ := path_asymptotic_uniform hq
  have paths_est (t : ℕ) : ExpApprox (fun n => ρ ^ n * (B q t n : ℝ)) (g t) r :=
    ⟨C, hc.le, Eventually.of_forall (hu t)⟩
  let c := ∑ ν ∈ heads q a s, g (a - scaledMass q ν) / ρ ^ initialWeight q ν
  have hd : leading q a s anySpec ρ r c :=
    denominator_of_paths hq hp (hp.trans hg) paths_est
  have hcp : 0 < c := by
    have hn (t : ℕ) : 0 ≤ g t := by
      cases t with
      | zero => exact hz.ge
      | succ n => exact (hpos _ (by omega)).le
    apply Finset.sum_pos' (fun ν _ => div_nonneg (hn _) (by positivity))
    refine ⟨List.replicate s 0, (mem_heads hq).mpr (by simp [scaled_zeros]), ?_⟩
    exact div_pos (hpos _ (by rw [scaled_zeros]; omega)) (by positivity)
  have hf : leading q a s (realizes q false) ρ r c := by
    unfold c
    apply leading_of_fibers hq
    intro ν hν
    obtain ⟨hlen, hm⟩ := (mem_heads hq).mp hν
    by_cases h0 : realizes q false (ν, [])
    · have hpref := allStrictFinite_to_pathPrefixRealizable hq hlen
        (Nat.add_sub_of_le hm) hall
      have he := good_explicit_of_pathPrefixRealizable hp hg hr hc hu hz
        hpref h0 (key_summable hq hs hν hp hg false)
      exact he.shift hp (hp.trans hg) (initialWeight q ν)
    · have he : scaledMass q ν = a := by
        by_contra hne
        exact h0 (hall (ν, []) ⟨hlen, by simpa using lt_of_le_of_ne hm hne⟩)
      have hnil (n : ℕ) : fiber q a n (realizes q false) ν = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro xs hx
        exact h0 (by simpa using ((mem_filter.mp hx).2.take 0))
      refine ⟨0, le_rfl, Eventually.of_forall fun n => ?_⟩
      simp [hnil, he, hz]
  have hd' := ExpApprox.limit hd (hp.trans hg).le hr
  have hf' := ExpApprox.limit hf (hp.trans hg).le hr
  have hlim := hf'.div hd' hcp.ne'
  rw [div_self hcp.ne'] at hlim
  apply hlim.congr'
  exact Eventually.of_forall fun n => by
    simp only [Pi.div_apply, coreRatio, mul_div_mul_left _ _ (pow_pos hp n).ne']

/-- Unsplitted vectors of arbitrary length, including all lengths shorter than `s`. -/
def strictBelow (q a s : ℕ) : Prop :=
  ∀ v : List ℕ, scaledMass q v * q ^ s < a * q ^ v.length → realizes q false (v, [])

theorem strict_iff (hq : 2 ≤ q) :
    AllStrictFiniteRealizable q a s ↔ strictBelow q a s := by
  constructor
  · intro h v hv
    let w := v ++ List.replicate s 0
    have hw : w.length = v.length + s := by simp [w]
    have hmass : scaledMass q w < a * q ^ v.length := by
      simpa [w, scaledMass_append, scaled_zeros] using hv
    have hsplit : StrictLowerSpectrum q a s (w.take s, w.drop s) := by
      refine ⟨?_, ?_⟩
      · simp only [List.length_take, hw]
        omega
      · simpa only [List.take_append_drop, List.length_drop, hw, Nat.add_sub_cancel] using hmass
    have hx := h _ hsplit
    apply hx.of_prefix (u := (v, []))
    exact ⟨List.replicate s 0, by simp [w]⟩
  · rintro h ⟨ν, ns⟩ ⟨hl, hm⟩
    change ν.length = s at hl
    change scaledMass q (ν ++ ns) < a * q ^ ns.length at hm
    have hmass : scaledMass q (ν ++ ns) * q ^ s < a * q ^ (ν ++ ns).length := by
      rw [List.length_append, hl, Nat.add_comm s ns.length, pow_add, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (by omega))
    exact (h _ hmass).of_prefix ⟨[], rfl⟩

/-- Theorem 2(i): General q-ary pointwise full-density criterion. -/
theorem full_density_criterion (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q ^ s) :
    (cumUnit q a s ↔ strictBelow q a s) ∧
    (exactUnit q a s ↔ strictBelow q a s) := by
  have hex : exactUnit q a s ↔ AllStrictFiniteRealizable q a s :=
    ⟨necessary hq ha hs, sufficient hq ha hs⟩
  obtain ⟨θ, ht, ht', hall⟩ := main_rates hq
  obtain ⟨f, p, _, _, _, h⟩ := hall a s ha hs
  have h1 := h.1.2.1.limit ht.le ht'
  have h2 := exact_limit hq ht ht' h
  have hcum : cumUnit q a s ↔ exactUnit q a s := by
    constructor
    · intro hc
      have he : f = 1 := tendsto_nhds_unique h1 hc
      rwa [he] at h2
    · intro he
      have hh : f = 1 := tendsto_nhds_unique h2 he
      rwa [hh] at h1
  rw [← strict_iff hq]
  exact ⟨hcum.trans hex, hex⟩

/-- The strict q-ary 3/4 conjecture: every finite q-ary spectrum with Kraft sum < 3/4
admits a q-ary fix-free realization. -/
def strictThreeQuarters (q : ℕ) : Prop :=
  ∀ v : List ℕ, 4 * scaledMass q v < 3 * q ^ v.length → realizes q false (v, [])

/-- Theorem 2(ii): General q-ary equivalence with the strict 3/4 conjecture,
including the single-endpoint collapse for every even alphabet size `q`. -/
theorem qary_three_quarters_criterion (hq : 2 ≤ q) :
    (strictThreeQuarters q ↔
      ∀ a s : ℕ, 0 < a → 4 * a < 3 * q ^ s → cumUnit q a s ∧ exactUnit q a s) ∧
    (Even q →
      (strictThreeQuarters q ↔
        cumUnit q (3 * (q / 2) ^ 2) 2 ∧ exactUnit q (3 * (q / 2) ^ 2) 2)) := by
  constructor
  · constructor
    · intro h34 a s ha h4a
      have hs : a < q ^ s := by omega
      have hcrit := full_density_criterion hq ha hs
      have hsb : strictBelow q a s := by
        intro v hv
        apply h34 v
        have hmul : 4 * (scaledMass q v * q ^ s) < 4 * (a * q ^ v.length) :=
          Nat.mul_lt_mul_of_pos_left hv (by decide)
        have hmul2 : 4 * (a * q ^ v.length) < 3 * q ^ s * q ^ v.length := by
          calc
            4 * (a * q ^ v.length) = (4 * a) * q ^ v.length := by ring
            _ < (3 * q ^ s) * q ^ v.length :=
              Nat.mul_lt_mul_of_pos_right h4a (Nat.pow_pos (by omega))
        have hlt : (4 * scaledMass q v) * q ^ s < (3 * q ^ v.length) * q ^ s := by
          calc
            (4 * scaledMass q v) * q ^ s = 4 * (scaledMass q v * q ^ s) := by ring
            _ < 3 * q ^ s * q ^ v.length := hmul.trans hmul2
            _ = (3 * q ^ v.length) * q ^ s := by ring
        exact Nat.lt_of_mul_lt_mul_right hlt
      exact ⟨hcrit.1.mpr hsb, hcrit.2.mpr hsb⟩
    · intro hall v hv
      have hqpos : 0 < q := by omega
      let s := v.length + 3
      let a := scaledMass q v * q ^ 3 + 1
      have ha : 0 < a := by positivity
      have hq3 : 4 < q ^ 3 := by
        have h8 : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
        omega
      have h4a : 4 * a < 3 * q ^ s := by
        have hstep : 4 * scaledMass q v + 1 ≤ 3 * q ^ v.length := by omega
        calc
          4 * a = (4 * scaledMass q v) * q ^ 3 + 4 := by dsimp [a]; ring
          _ < (4 * scaledMass q v) * q ^ 3 + q ^ 3 := by omega
          _ = (4 * scaledMass q v + 1) * q ^ 3 := by ring
          _ ≤ (3 * q ^ v.length) * q ^ 3 := Nat.mul_le_mul_right _ hstep
          _ = 3 * q ^ s := by dsimp [s]; rw [pow_add]; ring
      have hs : a < q ^ s := by omega
      have hsb := (full_density_criterion hq ha hs).1.mp (hall a s ha h4a).1
      apply hsb v
      dsimp [a, s]
      rw [pow_add]
      have hpos : 0 < q ^ v.length := Nat.pow_pos hqpos
      nlinarith
  · intro heven
    obtain ⟨k, hk⟩ := heven
    have hkpos : 0 < k := by omega
    have hq2 : q / 2 = k := by omega
    let a := 3 * (q / 2) ^ 2
    have ha : 0 < a := by dsimp [a]; rw [hq2]; positivity
    have h4a : 4 * a = 3 * q ^ 2 := by dsimp [a]; rw [hq2, hk]; ring
    have hs : a < q ^ 2 := by omega
    have hcrit := full_density_criterion hq ha hs
    have hiff : strictThreeQuarters q ↔ strictBelow q a 2 := by
      constructor
      · intro h v hv
        apply h v
        have hmul : (4 * scaledMass q v) * q ^ 2 < (3 * q ^ v.length) * q ^ 2 := by
          calc
            (4 * scaledMass q v) * q ^ 2 = 4 * (scaledMass q v * q ^ 2) := by ring
            _ < 4 * (a * q ^ v.length) := Nat.mul_lt_mul_of_pos_left hv (by decide)
            _ = (4 * a) * q ^ v.length := by ring
            _ = (3 * q ^ 2) * q ^ v.length := by rw [h4a]
            _ = (3 * q ^ v.length) * q ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      · intro h v hv
        apply h v
        have hmul : 4 * (scaledMass q v * q ^ 2) < 4 * (a * q ^ v.length) := by
          calc
            4 * (scaledMass q v * q ^ 2) = (4 * scaledMass q v) * q ^ 2 := by ring
            _ < (3 * q ^ v.length) * q ^ 2 := Nat.mul_lt_mul_of_pos_right hv (by positivity)
            _ = (3 * q ^ 2) * q ^ v.length := by ring
            _ = (4 * a) * q ^ v.length := by rw [h4a]
            _ = 4 * (a * q ^ v.length) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
    exact hiff.trans ⟨fun h => ⟨hcrit.1.mpr h, hcrit.2.mpr h⟩, fun h => hcrit.1.mp h.1⟩

/-- Theorem 2(iii): For every q ≥ 2 and every attainable κ > 3/4, the limiting
ordinary fix-free proportion is strictly less than 1. -/
theorem strict_loss_above_three_quarters (hq : 2 ≤ q) {a s : ℕ}
    (ha : 0 < a) (hs : a < q ^ s) (hgt : 3 * q ^ s < 4 * a) :
    ¬ cumUnit q a s ∧ ¬ exactUnit q a s := by
  have hκ : (3 : ℝ) / 4 < (a : ℝ) / (q : ℝ) ^ s := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity), mul_comm (a : ℝ) 4]
    exact_mod_cast hgt
  obtain ⟨t, ht, hbad, hlt⟩ := exists_two_layer_obstruction hq hκ
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlen := two_layer_length q (q ^ t / 2) ht
  have hmass_nat : scaledMass q (twoLayer q t (q ^ t / 2)) * q ^ s <
      a * q ^ (twoLayer q t (q ^ t / 2)).length := by
    rw [hlen]
    have hmul := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ (2 * t))
      (by positivity : (0 : ℝ) < (q : ℝ) ^ s)).mp hlt
    exact_mod_cast hmul
  have hnot : ¬ strictBelow q a s := by
    intro hsb
    exact hbad (hsb _ hmass_nat)
  have hcrit := full_density_criterion hq ha hs
  exact ⟨fun hc => hnot (hcrit.1.mp hc), fun he => hnot (hcrit.2.mp he)⟩

end
end FixFree

end
