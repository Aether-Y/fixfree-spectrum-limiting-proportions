module

public import FixFree.Certificate
public import FixFree.Smoothed

@[expose] public section


namespace FixFree
open Finset

variable {R U X B : ℕ → ℝ} {b : ℝ}

theorem smooth_impulse_law
    (law : ∀ n, U n = impulse n + conv R U n) (n : ℕ) :
    U n = (impulse n + (1/2)*R n) + conv (smoothed R) U n := by
  have e : smoothed R = fun i => (1/2) * (R i + conv R R i) := by
    funext i
    change (R i + conv R R i)/2 = _
    ring
  have h := congrArg (fun Y => conv R Y n) (funext law)
  change conv R U n = conv R (fun i => impulse i + conv R U i) n at h
  rw [conv_add_right, conv_impulse] at h
  rw [e, conv_smul_left, conv_add_left, conv_assoc]
  linarith only [law n, h]

-- A weighted absolute sum bounds both a coefficient and, when the
-- total is zero, the partial sum ending at that coefficient.
theorem zero_sum_bounds (hb : 1 < b) (hs : HasSum B 0)
    (hm : Summable fun i => B i * b^i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |B n| ≤ C * b⁻¹^n ∧ |total B n| ≤ C * b⁻¹^n := by
  have hb0 := zero_lt_one.trans hb
  let F := fun i => |B i * b^i|
  let C := ∑' i, F i
  have hf : Summable F := hm.abs
  refine ⟨C, tsum_nonneg (fun _ => abs_nonneg _), fun n => ?_⟩
  have bound (i : ℕ) (hi : n ≤ i) : |B i| * b^n ≤ F i := by
    unfold F
    rw [abs_mul, abs_of_pos (pow_pos hb0 i)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hi) (abs_nonneg _)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb0 n),
    le_div_iff₀ (pow_pos hb0 n)]
  refine ⟨(bound n le_rfl).trans (hf.le_tsum n (fun _ _ => abs_nonneg _)), ?_⟩
  let G := fun k => B (k+(n+1)) * b^n
  have hg : Summable G := ((summable_nat_add_iff (n+1)).mpr hs.summable).mul_right _
  have ht : total B n = -(∑' k, B (k+(n+1))) := by
    have e := hs.summable.sum_add_tsum_nat_add (n+1)
    rw [hs.tsum_eq] at e
    exact eq_neg_of_add_eq_zero_left e
  rw [ht, abs_neg, ← abs_of_pos (pow_pos hb0 n), ← abs_mul, ← tsum_mul_right]
  have hf' := (summable_nat_add_iff (n+1)).mpr hf
  have up : (∑' k, F (k+(n+1))) ≤ C := by
    have e := hf.sum_add_tsum_nat_add (n+1)
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)) e.le
  have bd (k : ℕ) : |G k| ≤ F (k+(n+1)) := by
    unfold G
    rw [abs_mul, abs_of_pos (pow_pos hb0 n)]
    exact bound _ (by omega)
  apply abs_le.mpr
  constructor
  · have lo := (hg.neg.tsum_le_tsum (fun k => (neg_le_abs _).trans (bd k)) hf').trans up
    rw [tsum_neg] at lo
    exact neg_le.mp lo
  · exact (hg.tsum_le_tsum (fun k => (le_abs_self _).trans (bd k)) hf').trans up

theorem split_lag (P : ℕ → ℝ) (X : ℕ → ℝ) (n : ℕ) :
    conv P X n = (∑ i ∈ range n, P (i+1)*X (n-1-i)) + P 0 * X n := by
  cases n with
  | zero => simp
  | succ n => rw [conv_succ, Nat.add_sub_cancel]; rfl

-- T₀ = 1, so adding δ times the tail equation gives diagonal 1 + δ.
theorem damped_decay {P : ℕ → ℝ} {δ r C : ℝ}
    (hz : P 0 = 0) (law : ∀ n, X n = B n + conv P X n)
    (hd : 0 < δ) (hr : 0 < r) (hc : 0 ≤ C)
    (bounds : ∀ n, |B n| ≤ C*r^n ∧ |total B n| ≤ C*r^n)
    (budget : ∀ n, (∑ i ∈ range n,
      |P (i+1) - δ*(1-total P (i+1))| / r^(i+1)) ≤ 1-δ/8) :
    ExpApprox X 0 r := by
  let E := fun i => P (i+1) - δ*(1-total P (i+1))
  have hp : 0 < 1+δ := by positivity
  apply lag_contraction (e := fun i => E i / (1+δ)) hr hc (show 0 < δ/8 by positivity)
  · intro n
    refine le_trans (sum_le_sum ?_) (budget n)
    intro i _
    rw [abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right
      (div_le_self (abs_nonneg _) (by linarith)) (by positivity)
  intro n
  simp only [sub_zero, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have h := law n
  have t := tail_renewal law n
  rw [split_lag, hz, zero_mul, add_zero] at h
  rw [split_lag, show total P 0 = 0 by simp [total, hz], sub_zero, one_mul] at t
  have eq : X n - (∑ i ∈ range n, E i * X (n-1-i)) / (1+δ) =
      (B n + δ * total B n) / (1+δ) := by
    rw [sub_div' hp.ne', div_left_inj' hp.ne']
    simp only [E, sub_mul, mul_assoc, sum_sub_distrib, ← Finset.mul_sum] at t ⊢
    linarith only [h, congrArg (fun y => δ*y) t]
  rw [← div_eq_mul_inv, eq, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hd]
  linarith only [(bounds n).1, mul_le_mul_of_nonneg_left (bounds n).2 hd.le]

/-- Exponential convergence of the renewal sequence for unit forcing.
The clock is consumed weight, and positivity is required at every odd lag. -/
theorem renewal_limit (h : ∀ i, 0 ≤ R i) (hz : R 0 = 0)
    (ho : ∀ j, 0 < R (2*j+1)) (hs : HasSum R 1)
    (hb : 1 < b) (hm : Summable fun i => R i * b^i)
    (law : ∀ n, U n = impulse n + conv R U n) :
    ∃ a r : ℝ, 0 < r ∧ r < 1 ∧ ExpApprox U a r := by
  obtain ⟨δ, r, hd, _, hr, hr1, _, budget⟩ :=
    smoothed_exists_damped_budget_of_moment h hz ho hs hb hm
  obtain ⟨c, hc, _, mt⟩ := smoothed_common_moment h hs hb hm
  let T := smoothedTail R
  have ht : ∀ i, 0 ≤ T i := smoothedTail_nonneg h hs
  have st : Summable T := Summable.of_nonneg_of_le ht
    (fun i => le_mul_of_one_le_right (ht i) (one_le_pow₀ hc.le)) mt
  have pos := st.tsum_pos ht 0 (by simp [T, smoothedTail, smoothed_zero hz])
  let a := (1 + (1/2)*1) / (∑' i, T i)
  let B := fun i => impulse i + (1/2)*R i - a*T i
  have hi : HasSum impulse 1 := by
    change HasSum (fun i : ℕ => if i = 0 then (1 : ℝ) else 0) 1
    exact hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  have sb : HasSum B 0 := by
    have e := (hi.add (hs.mul_left (1/2))).sub (st.hasSum.mul_left a)
    rw [show a * (∑' i, T i) = 1 + (1/2)*1 from div_mul_cancel₀ _ pos.ne', sub_self] at e
    exact e
  let d := min b c
  have hd1 : 1 < d := lt_min hb hc
  have hd0 := zero_lt_one.trans hd1
  have mr : Summable (fun i => R i * d^i) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (h i) (by positivity))
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0.le (min_le_left b c) i) (h i)) hm
  have mt' : Summable (fun i => T i * d^i) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (ht i) (by positivity))
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0.le (min_le_right b c) i) (ht i)) mt
  have mb : Summable (fun i => B i * d^i) := by
    refine ((hi.summable.add (mr.mul_left (1/2))).sub (mt'.mul_left a)).congr ?_
    intro i
    simp only [B, sub_mul, add_mul, mul_assoc]
    cases i <;> simp
  obtain ⟨C, hC, bd⟩ := zero_sum_bounds hd1 sb mb
  let s := max r d⁻¹
  have hsr : r ≤ s := le_max_left _ _
  refine ⟨a, s, hr.trans_le hsr, max_lt hr1 (inv_lt_one_of_one_lt₀ hd1), ?_⟩
  have centered (n : ℕ) :
      U n - a = B n + conv (smoothed R) (fun k => U k - a) n := by
    have e : conv (smoothed R) (fun k => U k - a) n =
        conv (smoothed R) U n - total (smoothed R) n * a := by
      simp only [conv, total, mul_sub, sum_sub_distrib, sum_mul]
    rw [e]
    change U n - a = impulse n + (1/2)*R n - a*(1-total (smoothed R) n) + _
    linarith only [smooth_impulse_law law n]
  have bounds (n : ℕ) : |B n| ≤ C*s^n ∧ |total B n| ≤ C*s^n := by
    have u := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_pos.mpr hd0).le (show d⁻¹ ≤ s from le_max_right _ _) n) hC
    exact ⟨(bd n).1.trans u, (bd n).2.trans u⟩
  simpa only [ExpApprox, sub_zero] using
    damped_decay (smoothed_zero hz) centered hd (hr.trans_le hsr) hC bounds (budget s hsr).2

end FixFree


end
