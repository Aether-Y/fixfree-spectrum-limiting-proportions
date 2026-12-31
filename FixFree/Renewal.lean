module

public import FixFree.Convolution

@[expose] public section


namespace FixFree
open Filter

/-- Index by consumed weight. A finite approximate inverse for the
tail polynomial gives an error recurrence with signed coefficients.
Index i denotes a lag of i+1, never a single Markov step. -/
theorem lag_contraction {x e : ℕ → ℝ} {a r C δ : ℝ}
    (hr : 0 < r) (hc : 0 ≤ C) (hd : 0 < δ)
    (budget : ∀ n, (∑ i ∈ Finset.range n, |e i| / r^(i+1)) ≤ 1-δ)
    (recurrence : ∀ n, |x n - a -
      ∑ i ∈ Finset.range n, e i * (x (n-1-i) - a)| ≤ C*r^n) :
    ExpApprox x a r := by
  let K := C/δ
  have hk : 0 ≤ K := div_nonneg hc hd.le
  have he : K*δ = C := div_mul_cancel₀ _ hd.ne'
  refine ⟨K,hk,Eventually.of_forall fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let S := ∑ i ∈ Finset.range n, e i * (x (n-1-i) - a)
    have bound : |S| ≤ (1-δ)*(K*r^n) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (budget n) (by positivity))
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (ih (n-1-i) (by omega)) (abs_nonneg _)).trans ?_
      have hn : r^n = r^(i+1)*r^(n-1-i) := by
        rw [← pow_add, show i+1+(n-1-i) = n by omega]
      rw [hn]
      exact le_of_eq (by field_simp)
    have h := recurrence n
    change |x n - a - S| ≤ _ at h
    have h' := abs_add_le (x n - a - S) S
    rw [sub_add_cancel] at h'
    linarith only [h',h,bound,congrArg (fun z => z*r^n) he]

end FixFree


end
