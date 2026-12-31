module

public import FixFree.BadSeries
public import FixFree.UniformError

@[expose] public section


/-! Exponential error for the first-failure expansion in simplified/extensions.tex. -/
namespace FixFree.ReturnPaths

open Filter Finset
open scoped Classical

lemma key_error {q : ℕ} {ρ r C : ℝ} {g : ℕ → ℝ}
    (hp : 0 < ρ) (hr0 : 0 < r) (hr : r < 1) (hc : 0 < C)
    (hu : ∀ u n : ℕ, |ρ^n * (B q u n : ℝ) - g u| ≤ C * r^n)
    (hb : ∀ u, |g u| ≤ C + 1) (n v u : ℕ) :
    |(if v ≤ n then ρ^n * (B q u (n-v) : ℝ) else 0) - ρ^v * g u| ≤
      (ρ/r)^v * ((C+1) * r^n) := by
  have he : (ρ/r)^v * r^v = ρ^v := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero v hr0.ne')]
  split
  next h =>
    have hn : ρ^n = ρ^v * ρ^(n-v) := by rw [← pow_add, Nat.add_sub_of_le h]
    rw [hn, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (pow_pos hp v)]
    calc
      _ ≤ ρ^v * ((C+1) * r^(n-v)) := mul_le_mul_of_nonneg_left
        ((hu u _).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (by positivity)
      _ = _ := by
        rw [← he, show r^n = r^v * r^(n-v) by rw [← pow_add, Nat.add_sub_of_le h]]
        ring
  next h =>
    rw [zero_sub, abs_neg, abs_mul, abs_of_pos (pow_pos hp v)]
    calc
      _ ≤ ρ^v * (C+1) := mul_le_mul_of_nonneg_left (hb u) (by positivity)
      _ = (ρ/r)^v * ((C+1) * r^v) := by rw [← he]; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr0.le hr.le (le_of_not_ge h)) (by positivity)) (by positivity)

theorem good_explicit {q t : ℕ} {pal : Bool} {ν : List ℕ} {ρ r C : ℝ} {g : ℕ → ℝ}
    (hp : 0 < ρ) (hg : ρ < r) (hr : r < 1) (hc : 0 < C)
    (hu : ∀ u n : ℕ, |ρ^n * (B q u n : ℝ) - g u| ≤ C * r^n)
    (hν : realizes q pal (ν, []))
    (hs : Summable (fun v => ((badAll q t pal ν v).card : ℝ) * (ρ/r)^v)) :
    Summable (fun v => ∑ a ∈ badAll q t pal ν v, ρ^v * g a.2.2) ∧
    ExpApprox (fun n => ρ^n * (((paths q t n).filter
      (fun xs => realizes q pal (ν, pathCounts q xs))).card : ℝ)) (g t - ∑' v, ∑ a ∈ badAll q t pal ν v, ρ^v * g a.2.2) r := by
  have hr0 := hp.trans hg
  have hb (u : ℕ) : |g u| ≤ C + 1 := by
    have h := hu u 0
    rw [pow_zero, pow_zero, one_mul, mul_one, abs_sub_comm] at h
    have h0 : (B q u 0 : ℝ) ≤ 1 := by
      by_cases hz : u = 0
      · simp [hz]
      · simp [B_lt (q := q) (Nat.pos_of_ne_zero hz)]
    exact (abs_le.mpr (by
      obtain ⟨hl, hu'⟩ := abs_le.mp h
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (B q u 0)]))
  let S := badAll q t pal ν
  let W := fun v => ((S v).card : ℝ) * (ρ/r)^v
  let A := fun v => ∑ a ∈ S v, ρ^v * g a.2.2
  have hw (v) : 0 ≤ W v := by unfold W; positivity
  have hA : Summable A := by
    apply Summable.of_abs
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ (hs.mul_right (C+1))
    intro v
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ S v, (ρ/r)^v * (C+1) := by
        apply sum_le_sum
        intro a _
        rw [abs_mul, abs_of_pos (pow_pos hp v)]
        exact mul_le_mul (pow_le_pow_left₀ hp.le
          ((le_div_iff₀ hr0).mpr (mul_le_of_le_one_right hp.le hr.le)) v)
          (hb _) (abs_nonneg _) (by positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  refine ⟨hA, C + (∑' v, W v) * (C+1),
    add_nonneg hc.le (mul_nonneg (tsum_nonneg hw) (by positivity)), Eventually.of_forall fun n => ?_⟩
  let V := fun v => ∑ a ∈ S v,
    if v ≤ n then ρ^n * (B q a.2.2 (n-v) : ℝ) else 0
  have herr (v) : |V v - A v| ≤ W v * ((C+1) * r^n) := by
    unfold V A
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ S v, (ρ/r)^v * ((C+1) * r^n) :=
        sum_le_sum fun a _ => key_error hp hr0 hr hc hu hb n v a.2.2
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  have hbad : |(∑ v ∈ range (n+1), V v) - ∑' v, A v| ≤
      (∑' v, W v) * ((C+1) * r^n) := by
    apply le_of_tendsto ((tendsto_const_nhds.sub hA.hasSum.tendsto_sum_nat).abs)
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    rw [sum_subset (range_mono hm) (f := V) (by
      intro v _ hv
      have hn : ¬ v ≤ n := fun h => hv (mem_range.mpr (Nat.lt_succ_of_le h))
      simp [V, hn]), ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => herr v).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun i _ => hw i)) (by positivity)
  have he := congrArg (Nat.cast : ℕ → ℝ) (badSeries_coeff t n hν)
  push_cast at he
  have hv : (∑ v ∈ range (n+1), V v) =
      ρ^n * ∑ v ∈ range (n+1), ∑ a ∈ S v, (B q a.2.2 (n-v) : ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    simp only [V, if_pos (Nat.le_of_lt_succ (mem_range.mp hv)), mul_sum]
  dsimp only
  rw [eq_sub_of_add_eq he, mul_sub, ← hv, sub_sub_sub_comm, add_mul, mul_assoc (∑' v, W v)]
  exact (abs_sub _ _).trans (add_le_add (hu t n) hbad)

theorem good_asymptotic {q t : ℕ} {pal : Bool} {ν : List ℕ} {ρ r C : ℝ} {g : ℕ → ℝ}
    (hp : 0 < ρ) (hg : ρ < r) (hr : r < 1) (hc : 0 < C)
    (hu : ∀ u n : ℕ, |ρ^n * (B q u n : ℝ) - g u| ≤ C * r^n)
    (hν : realizes q pal (ν, []))
    (hs : Summable (fun v => ((badAll q t pal ν v).card : ℝ) * (ρ/r)^v)) :
    ∃ x, ExpApprox (fun n => ρ^n * (((paths q t n).filter
      (fun xs => realizes q pal (ν, pathCounts q xs))).card : ℝ)) x r := by
  exact ⟨_, (good_explicit hp hg hr hc hu hν hs).2⟩
end FixFree.ReturnPaths



end
