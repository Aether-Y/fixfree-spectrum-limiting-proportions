module

public import FixFree.Enumeration

@[expose] public section


open Filter
namespace FixFree

variable {U : ℕ → ℝ} {c r : ℝ}

/-- Absorb the finitely many exceptional indices without changing the rate. -/
theorem ExpApprox.all_indices (h : ExpApprox U c r) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |U n - c| ≤ C * r^n := by
  obtain ⟨D, hD, hd⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hd
  let f := fun i => |U i - c| / r^i
  have hf : ∀ i, 0 ≤ f i := fun i => by unfold f; positivity
  have hs := Finset.sum_nonneg (s := Finset.range N) (fun i _ => hf i)
  refine ⟨D + ∑ i ∈ Finset.range N, f i, add_nonneg hD hs, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · apply (div_le_iff₀ (pow_pos hr n)).mp
    exact (Finset.single_le_sum (fun i _ => hf i) (Finset.mem_range.mpr hn)).trans
      (le_add_of_nonneg_left hD)
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hs) (pow_nonneg hr.le n))

/-- The multiplier K is shared by every left kernel and every admissible rate.
Only the displayed weighted absolute moment depends on the kernel. -/
theorem ExpApprox.conv_left_uniform (h : ExpApprox U c r) (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {A : ℕ → ℝ} {b t : ℝ}, 1 < b →
      Summable (fun i => |A i| * b^i) → max r (1 / b) < t → t < 1 →
      ∀ n, |conv A U n - (∑' i, A i) * c| ≤ (∑' i, |A i| * b^i) * K * t^n := by
  obtain ⟨C, hC, hU⟩ := h.all_indices hr
  let K := C + |c|
  have hK : 0 ≤ K := add_nonneg hC (abs_nonneg _)
  refine ⟨K, hK, ?_⟩
  intro A b t hb hA ht ht1 n
  obtain ⟨hrt, hbt⟩ := max_lt_iff.mp ht
  have ht0 := hr.trans hrt
  have hb0 := zero_lt_one.trans hb
  have htb := (div_lt_iff₀ hb0).mp hbt
  have hsum : Summable A := by
    apply Summable.of_abs
    exact Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i =>
      le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hb.le)) hA
  have hw : ∀ i : ℕ, 0 ≤ |A i| * b^i := fun i => by positivity
  let V := fun i => if i ≤ n then U (n-i) else 0
  have herr (i : ℕ) : |V i - c| ≤ b^i * (K * t^n) := by
    have hp : 1 ≤ t^i * b^i := by
      rw [← mul_pow]
      exact one_le_pow₀ htb.le
    by_cases hi : i ≤ n
    · simp only [V, if_pos hi]
      calc
        _ ≤ C * r^(n-i) := hU _
        _ ≤ K * t^(n-i) := mul_le_mul (le_add_of_nonneg_right (abs_nonneg c))
          (pow_le_pow_left₀ hr.le hrt.le _) (by positivity) hK
        _ ≤ K * t^(n-i) * (t^i * b^i) := le_mul_of_one_le_right (by positivity) hp
        _ = b^i * (K * t^n) := by
          rw [mul_assoc K, ← mul_assoc (t^(n-i)), ← pow_add, Nat.sub_add_cancel hi]
          ring
    · simp only [V, if_neg hi, zero_sub, abs_neg]
      have hp' := hp.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ht0.le ht1.le (le_of_not_ge hi)) (pow_nonneg hb0.le i))
      calc
        _ ≤ K := le_add_of_nonneg_left hC
        _ ≤ K * (t^n * b^i) := le_mul_of_one_le_right hK hp'
        _ = _ := by ring
  -- Compare against partial sums past n, then pass to the limit.
  apply le_of_tendsto ((tendsto_const_nhds.sub
    (hsum.hasSum.tendsto_sum_nat.mul_const c)).abs)
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  have heq : conv A U n = ∑ i ∈ Finset.range m, A i * V i := by
    unfold conv
    rw [← Finset.sum_subset (Finset.range_mono hm) (f := fun i => A i * V i)
      (by
        intro i _ hi
        have hni : ¬ i ≤ n := fun hle => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp [V, hni])]
    exact Finset.sum_congr rfl fun i hi => by
      simp [V, Nat.le_of_lt_succ (Finset.mem_range.mp hi)]
  rw [heq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range m, |A i| * b^i * (K * t^n) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (herr i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_assoc (∑' i, |A i| * b^i)]
      exact mul_le_mul_of_nonneg_right (hA.sum_le_tsum _ (fun i _ => hw i)) (by positivity)

open ReturnPaths Finset

/-- The majorant in simplified/paths.tex is uniform since b^t ≤ 1. -/
theorem arrival_bound {q t : ℕ} {ρ b : ℝ} (ht : 0 < t) (hp : 0 < ρ)
    (hb : ρ < b) (hu : b < 1) (hs : b^2/(1-b) < 1) :
    (∑' i, |arrival q t ρ i| * (b/ρ)^i) ≤ 1 / (1-b^2/(1-b)) := by
  calc
    _ = ∑' i, (A q t i : ℝ) * b^i := by
      apply tsum_congr
      intro i
      rw [arrival, abs_of_nonneg (by positivity), mul_assoc, ← mul_pow,
        mul_div_cancel₀ _ hp.ne']
    _ ≤ _ := (A_majorant q ht (hp.trans hb) hu hs).2.trans
      (div_le_div_of_nonneg_right (pow_le_one₀ (hp.trans hb).le hu.le)
        (sub_nonneg.mpr hs.le))

/-- Uniform version of path_asymptotic, including the empty path at t = n = 0. -/
theorem path_asymptotic_uniform {q : ℕ} (hq : 2 ≤ q) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < r ∧ r < 1 ∧ ∃ g : ℕ → ℝ, g 0 = 0 ∧
      (∀ t, 0 < t → 0 < g t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t n : ℕ, |ρ^n * (B q t n : ℝ) - g t| ≤ C * r^n := by
  obtain ⟨ρ,b,hp,hb,hu,hs,hl⟩ := exists_return_root hq
  have he : 1 < b/ρ := (one_lt_div hp).mpr hb
  have hm : Summable (fun i => law q ρ i * (b/ρ)^i) := by
    apply (R_majorant q (hp.trans hb) hu hs).1.congr
    intro i
    rw [law,mul_assoc,←mul_pow,mul_div_cancel₀ _ hp.ne']
  obtain ⟨c,d,hd,hd',hc⟩ := renewal_limit (law_nonneg q hp) (by simp [law])
    (law_odd hq hp) hl he hm (green_renewal hq ρ)
  have hpos := green_limit_pos hq hp hl hd hd' hc
  have hl' : 1 / (b/ρ) < 1 := (div_lt_one (zero_lt_one.trans he)).mpr he
  obtain ⟨r,hr,hr'⟩ := exists_between
    (max_lt (hb.trans hu) (max_lt hd' hl'))
  obtain ⟨hpr,ht⟩ := max_lt_iff.mp hr
  let g (t : ℕ) := if t = 0 then 0 else (∑' i, arrival q t ρ i)*c
  refine ⟨ρ,r,hp,hpr,hr',g,by simp [g],?_,?_⟩
  · intro t h
    rw [show g t = _ from if_neg h.ne']
    apply mul_pos _ hpos
    have sp : Summable (arrival q t ρ) := by
      have ha := arrival_moment q h hp hb hu hs
      apply Summable.of_nonneg_of_le _ _ ha
      · intro i; unfold arrival; positivity
      · intro i; exact (le_abs_self _).trans (le_mul_of_one_le_right
          (abs_nonneg _) (one_le_pow₀ he.le))
    have hx : [t] ∈ blocks q t t := by
      simp [blocks,mem_paths,ResidualPath,startState,h]
    have ha : 0 < A q t t := card_pos.mpr ⟨_,hx⟩
    exact sp.tsum_pos (fun i => by unfold arrival; positivity) t (by unfold arrival; positivity)
  · obtain ⟨K,hK,hconv⟩ := hc.conv_left_uniform hd
    obtain ⟨D,hD,hzero⟩ := (zero_state q ρ r).all_indices (hp.trans hpr)
    let M := 1 / (1-b^2/(1-b))
    have hM : 0 < M := one_div_pos.mpr (sub_pos.mpr hs)
    refine ⟨1 + D + M*K, by positivity, ?_⟩
    intro t n
    have hn := (pow_pos (hp.trans hpr) n).le
    by_cases hz : t = 0
    · subst t
      simp only [g, if_true]
      exact (hzero n).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left zero_le_one).trans
          (le_add_of_nonneg_right (mul_nonneg hM.le hK))) hn)
    have h := Nat.pos_of_ne_zero hz
    rw [show g t = _ from if_neg hz, mul_comm, green_identity hq h]
    exact (hconv he (arrival_moment q h hp hb hu hs) ht hr' n).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (arrival_bound (q := q) h hp hb hu hs) hK).trans
          (le_add_of_nonneg_left (add_nonneg zero_le_one hD))) hn)

end FixFree


end
