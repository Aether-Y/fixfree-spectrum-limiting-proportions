module

public import FixFree.Transfer

@[expose] public section

open Filter
namespace FixFree

/-- If a normalized unrestricted count has exponential error, subtracting
first-failure contributions with exponential weights preserves a slower rate.
The coefficient b i represents the leading contribution at consumed weight i. -/
theorem failure_transfer {x : ℕ → ℝ} {A b : ℕ → ℝ} {E : ℕ → ℕ → ℝ}
    {a B C r t : ℝ} (hr : 0 < r) (ht : r < t) (hc : 0 ≤ C)
    (base : ∀ n, |A n - a| ≤ C*r^n)
    (tail : ∀ n, |(∑ i ∈ Finset.range (n+1), b i) - B| ≤ C*r^n)
    (err : ∀ n i, i ≤ n → |E n i - b i| ≤ C*r^i*r^(n-i))
    (split : ∀ n, x n = A n - ∑ i ∈ Finset.range (n+1), E n i) :
    ExpApprox x (a-B) t := by
  let K := C*t/(t-r)
  have hp := hr.trans ht
  have hd := sub_pos.mpr ht
  have hk : 0 ≤ K := by unfold K; positivity
  have eq : K*(t-r) = C*t := div_mul_cancel₀ _ hd.ne'
  have hck : C ≤ K := by nlinarith [mul_nonneg hk hr.le]
  have bound (n : ℕ) : (∑ _i ∈ Finset.range (n+1), C*r^n) ≤ K*t^n := by
    induction n with
    | zero => simpa using hck
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul]
      have h1 := mul_le_mul_of_nonneg_right ih hr.le
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ht.le (n+1)) hc
      rw [pow_succ, pow_succ] at h2
      linarith only [h1,h2,congrArg (fun z => z*t^n) eq]
  refine ⟨C+C+K, by positivity, Eventually.of_forall fun n => ?_⟩
  have e : |(∑ i ∈ Finset.range (n+1), E n i) -
      (∑ i ∈ Finset.range (n+1), b i)| ≤ K*t^n := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (bound n))
    intro i hi
    have h : i ≤ n := by simpa using hi
    simpa only [mul_assoc, ← pow_add, Nat.add_sub_of_le h] using err n i h
  rw [split]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ht.le n) hc
  exact abs_le.mpr (by
    obtain ⟨l,u⟩ := abs_le.mp e
    obtain ⟨l',u'⟩ := abs_le.mp (base n)
    obtain ⟨l'',u''⟩ := abs_le.mp (tail n)
    constructor <;> linarith)

end FixFree


end
