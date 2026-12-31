module

public import FixFree.Sparse

@[expose] public section


namespace FixFree

/-- The exponential word bound at first failure forces logarithmic depth
in the consumed weight, including when the weight is zero. -/
theorem key_depth {q : ℕ} (_hq : 2 ≤ q) (a s : ℕ) :
    ∃ L : ℕ, ∀ v k : ℕ,
      2 ^ (k / 2) ≤ 2 * (q ^ s) ^ 2 * (a + q * (v + q * v)) →
      k ≤ L * (Nat.log 2 (v + 1) + 1) := by
  let C := 2 * (q ^ s) ^ 2 * (a + q * (1 + q))
  let d := Nat.log 2 C + 1
  refine ⟨2 * (d + 1), ?_⟩
  intro v k hk
  let n := Nat.log 2 (v + 1) + 1
  have hC : C < 2 ^ d := Nat.lt_pow_succ_log_self (by decide) C
  have hv : v + 1 < 2 ^ n := Nat.lt_pow_succ_log_self (by decide) (v + 1)
  have hpow : 2 ^ (k / 2) < 2 ^ (d + n) := by
    calc
      _ ≤ _ := hk
      _ ≤ C * (v + 1) := by
        unfold C
        rw [mul_assoc _ _ (v + 1)]
        apply Nat.mul_le_mul_left
        nlinarith [Nat.zero_le (a * v), Nat.zero_le (q * q)]
      _ < 2 ^ d * (v + 1) := Nat.mul_lt_mul_of_pos_right hC (Nat.succ_pos v)
      _ ≤ 2 ^ (d + n) := by
        rw [pow_add 2 d n]
        exact Nat.mul_le_mul_left _ hv.le
  have hhalf : k / 2 < d + n := by
    by_contra! h
    exact hpow.not_ge (Nat.pow_le_pow_right (by decide) h)
  have hn : 1 ≤ n := Nat.succ_pos _
  change k ≤ 2 * (d + 1) * n
  nlinarith [show k < 2 * (d + n) by omega, Nat.mul_le_mul_left d hn]

end FixFree


end
