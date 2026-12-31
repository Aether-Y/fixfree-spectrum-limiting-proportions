module

public import FixFree.Damping
public import FixFree.Ratios

@[expose] public section


namespace FixFree
open Filter

theorem small_head {P T : ℕ → ℝ} (hp : ∀ i, 0 < P i)
    (ht : ∀ i, 0 ≤ T i) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i < N, δ * T i ≤ P i := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
  | succ N ih =>
    obtain ⟨d, hd, hs, h⟩ := ih
    have hN : 0 < T N + 1 := by linarith [ht N]
    let δ := min d (P N / (T N + 1))
    have hδ : 0 < δ := lt_min hd (div_pos (hp N) hN)
    refine ⟨δ, hδ, le_trans (min_le_left _ _) hs, ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (ht i)).trans (h i hi)
    · have t : δ * (T i + 1) ≤ P i := (le_div_iff₀ hN).mp (min_le_right _ _)
      linarith

/-- Only summability of T is needed to choose the damping parameter. -/
theorem exists_damping {P T : ℕ → ℝ} (hp : ∀ i, 0 < P i)
    (ht : ∀ i, 0 ≤ T i) (hs : Summable T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ n,
      (∑ i ∈ Finset.range n, max (δ * T i - P i) 0) ≤ δ / 8 := by
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add T).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))).exists
  obtain ⟨δ, hd, small, head⟩ := small_head hp ht N
  refine ⟨δ, hd, small, fun n => ?_⟩
  let f := fun i => max (δ * T i - P i) 0
  have hz : ∑ i ∈ Finset.range N, f i = 0 :=
    Finset.sum_eq_zero fun i hi => max_eq_right (sub_nonpos.mpr (head i (Finset.mem_range.mp hi)))
  have htail := ((summable_nat_add_iff N).mpr hs).sum_le_tsum (Finset.range n)
    (fun i _ => ht (i + N))
  calc
    _ ≤ ∑ i ∈ Finset.range (N + n), f i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left n N))
        (fun _ _ _ => le_max_right _ _)
    _ = ∑ i ∈ Finset.range n, f (N + i) := by rw [Finset.sum_range_add, hz, zero_add]
    _ ≤ δ * ∑ i ∈ Finset.range n, T (i + N) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Nat.add_comm N i]
      exact max_le (sub_le_self _ (hp _).le) (mul_nonneg hd.le (ht _))
    _ ≤ δ * (1 / 8) := mul_le_mul_of_nonneg_left (htail.trans (le_of_lt hN)) hd.le
    _ = δ / 8 := by ring

-- A secant bound uniform in the lag, proved without a convexity import.
theorem pow_secant {x b c : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) (hb : 1 ≤ b)
    (hc : 0 ≤ c) (h : x - 1 ≤ c * (b - 1)) (n : ℕ) :
    x ^ n - 1 ≤ c * (b ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h₁ := mul_le_mul_of_nonneg_left ih hx
    have h₂ := mul_le_mul_of_nonneg_right hxb
      (mul_nonneg hc (sub_nonneg.mpr (one_le_pow₀ hb (n := n))))
    linarith only [h₁, h₂, h]

/-- A single exponential moment controls every partial sum, uniformly
for all larger radii below one. -/
theorem exists_tilt {E : ℕ → ℝ} {b ε : ℝ} (hb : 1 < b) (he : 0 < ε)
    (hm : Summable fun i => |E i| * b ^ (i+1)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ s ≥ r, ∀ n,
      (∑ i ∈ Finset.range n, (|E i| / s^(i+1) - |E i|)) ≤ ε := by
  let M := ∑' i, |E i| * b ^ (i+1)
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hM : 0 ≤ M := tsum_nonneg fun i => by positivity
  have hM' : 0 < M + 1 := by positivity
  let c := min 1 (ε / (M + 1))
  have hc : 0 < c := lt_min zero_lt_one (div_pos he hM')
  have hce : c * (M + 1) ≤ ε := (le_div_iff₀ hM').mp (min_le_right _ _)
  let x := 1 + c * (b - 1)
  have hx : 1 < x := lt_add_of_pos_right _ (mul_pos hc (sub_pos.mpr hb))
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hxb : x ≤ b := by
    have h := mul_le_mul_of_nonneg_right (show c ≤ 1 from min_le_left _ _) (sub_nonneg.mpr hb.le)
    unfold x
    linarith
  refine ⟨x⁻¹, inv_pos.mpr hx0, inv_lt_one_of_one_lt₀ hx, ?_⟩
  intro s hs n
  have hsx : s⁻¹ ≤ x := by simpa using one_div_le_one_div_of_le (inv_pos.mpr hx0) hs
  have hs0 := (inv_pos.mpr hx0).trans_le hs
  calc
    _ ≤ ∑ i ∈ Finset.range n, c * (|E i| * b ^ (i+1)) := by
      apply Finset.sum_le_sum
      intro i _
      have h := pow_secant (inv_pos.mpr hs0).le (hsx.trans hxb) hb.le hc.le
        (show s⁻¹ - 1 ≤ c * (b - 1) by unfold x at hsx; linarith) (i+1)
      rw [div_eq_mul_inv, ← inv_pow]
      linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (E i)),
        mul_nonneg hc.le (abs_nonneg (E i))]
    _ ≤ c * M := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hm.sum_le_tsum _ (fun i _ => by positivity)) hc.le
    _ ≤ ε := by linarith

/-- Convert the eventual bound used by Ratios into an exponential moment. -/
theorem ExpApprox.exists_moment {T : ℕ → ℝ} {q : ℝ} (h : ExpApprox T 0 q)
    (hq : 0 ≤ q) (hq' : q < 1) (ht : ∀ i, 0 ≤ T i) :
    ∃ b : ℝ, 1 < b ∧ Summable (fun i => T i * b^(i+1)) := by
  obtain ⟨C, _, hc⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  let b := 2 / (1 + q)
  have hpos : 0 < 1 + q := by positivity
  have hb : 1 < b := (lt_div_iff₀ hpos).mpr (by linarith)
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hqb : q * b < 1 := by
    unfold b
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    linarith
  have hg := (summable_geometric_of_lt_one (mul_nonneg hq hb0.le) hqb).mul_left (C * b)
  refine ⟨b, hb, (summable_nat_add_iff N).mp ?_⟩
  apply Summable.of_nonneg_of_le _ _ ((summable_nat_add_iff N).mpr hg)
  · exact fun i => mul_nonneg (ht _) (by positivity)
  · intro i
    have hi := hN (i + N) (Nat.le_add_left _ _)
    rw [sub_zero, abs_of_nonneg (ht _)] at hi
    calc
      _ ≤ C * q^(i+N) * b^(i+N+1) := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by rw [mul_pow, pow_succ b]; ring

/-- P and T are indexed from lag one. The partial mass bound suffices.
The same damping works if the radius is increased to absorb another error. -/
theorem exists_damped_budget_of_moment {P T : ℕ → ℝ} {b : ℝ}
    (hp : ∀ i, 0 < P i) (ht : ∀ i, 0 ≤ T i)
    (mass : ∀ n, (∑ i ∈ Finset.range n, P i) ≤ 1) (h0 : 1/2 ≤ T 0)
    (hb : 1 < b) (hP : Summable fun i => P i * b^(i+1))
    (hT : Summable fun i => T i * b^(i+1)) :
    ∃ δ r : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < r ∧ r < 1 ∧
      (∀ n, (∑ i ∈ Finset.range n, max (δ*T i-P i) 0) ≤ δ/8) ∧
      ∀ s ≥ r, (∀ n, (∑ i ∈ Finset.range n,
        (|P i-δ*T i| / s^(i+1) - |P i-δ*T i|)) ≤ δ/8) ∧
        ∀ n, (∑ i ∈ Finset.range n, |P i-δ*T i| / s^(i+1)) ≤ 1-δ/8 := by
  have hs : Summable T := Summable.of_nonneg_of_le ht
    (fun i => le_mul_of_one_le_right (ht i) (one_le_pow₀ hb.le)) hT
  obtain ⟨δ, hd, small, loss⟩ := exists_damping hp ht hs
  have hm : Summable (fun i => |P i - δ*T i| * b^(i+1)) := by
    have hb0 := zero_lt_one.trans hb
    apply Summable.of_nonneg_of_le _ _ (hP.add (hT.mul_left δ))
    · intro i
      positivity
    · intro i
      have h : |P i - δ*T i| ≤ P i + δ*T i :=
        abs_sub_le_iff.mpr (by constructor <;> linarith [hp i, mul_nonneg hd.le (ht i)])
      calc
        _ ≤ (P i + δ*T i) * b^(i+1) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring
  obtain ⟨r, hr, hr', tilt⟩ := exists_tilt hb (show 0 < δ/8 by positivity) hm
  have tail (n : ℕ) : 1/2 ≤ ∑ i ∈ Finset.range (n+1), T i := by
    rw [Finset.sum_range_succ']
    exact h0.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => ht _))
  exact ⟨δ, r, hd, small, hr, hr', loss, fun s hsr =>
    ⟨tilt s hsr, damped_budget hd mass tail loss (tilt s hsr) small⟩⟩

/-- For a genuine tail, P (i+1) = T i - T (i+1), so the domination
below is automatic. No separate decay assumption on P is needed. -/
theorem exists_damped_budget {P T : ℕ → ℝ} {q : ℝ}
    (hp : ∀ i, 0 < P i) (ht : ∀ i, 0 ≤ T i)
    (mass : ∀ n, (∑ i ∈ Finset.range n, P i) ≤ 1) (h0 : 1/2 ≤ T 0)
    (dom : ∀ i, P (i+1) ≤ T i)
    (decay : ExpApprox T 0 q) (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ δ r : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < r ∧ r < 1 ∧
      ∀ n, (∑ i ∈ Finset.range n, |P i-δ*T i| / r^(i+1)) ≤ 1-δ/8 := by
  obtain ⟨b, hb, hT⟩ := decay.exists_moment hq hq' ht
  have hb0 := zero_lt_one.trans hb
  have hP : Summable (fun i => P i * b^(i+1)) := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_nonneg_of_le _ _ (hT.mul_left b)
    · exact fun i => mul_nonneg (hp _).le (by positivity)
    · intro i
      calc
        _ ≤ T i * b^(i+1+1) := mul_le_mul_of_nonneg_right (dom i) (by positivity)
        _ = _ := by rw [pow_succ b (i+1)]; ring
  obtain ⟨δ, r, hd, small, hr, hr', _, h⟩ :=
    exists_damped_budget_of_moment hp ht mass h0 hb hP hT
  exact ⟨δ, r, hd, small, hr, hr', (h r le_rfl).2⟩

end FixFree


end
