module

public import FixFree.ConvAlg

@[expose] public section


open Filter
namespace FixFree

variable {A U : ℕ → ℝ} {c r b t : ℝ}

/-- Absorb the finitely many exceptional indices without changing the rate. -/
theorem global_error (h : ExpApprox U c r) (hr : 0 < r) :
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

/-- A single rate controls both the convolution and the omitted tail.
The constant is independent of the choice of t in the indicated interval. -/
theorem ExpApprox.conv_left (h : ExpApprox U c r) (hr : 0 < r) (_hr1 : r < 1)
    (hb : 1 < b) (hA : Summable (fun i => |A i| * b^i))
    (ht : max r (1 / b) < t) (ht1 : t < 1) :
    ExpApprox (conv A U) ((∑' i, A i) * c) t := by
  obtain ⟨C, hC, hU⟩ := global_error h hr
  obtain ⟨hrt, hbt⟩ := max_lt_iff.mp ht
  have ht0 := hr.trans hrt
  have hb0 := zero_lt_one.trans hb
  have htb := (div_lt_iff₀ hb0).mp hbt
  have hsum : Summable A := by
    apply Summable.of_abs
    exact Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i =>
      le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hb.le)) hA
  let K := C + |c|
  have hK : 0 ≤ K := add_nonneg hC (abs_nonneg _)
  have hw : ∀ i : ℕ, 0 ≤ |A i| * b^i := fun i => by positivity
  refine ⟨(∑' i, |A i| * b^i) * K, mul_nonneg (tsum_nonneg hw) hK,
    Eventually.of_forall fun n => ?_⟩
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

end FixFree


end
