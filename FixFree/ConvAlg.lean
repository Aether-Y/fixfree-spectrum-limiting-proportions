module

public import FixFree.Ratios
public import FixFree.Transfer

@[expose] public section


/-!
# Finite convolution algebra

The coefficient identities used for first-return and first-failure series in
`simplified/paths.tex` and `simplified/extensions.tex`. All sums are finite.
The cumulative operator `total` is the existing one from `FixFree.Transfer`.
-/

namespace FixFree

/-- The Cauchy convolution of two real sequences, including index zero. -/
noncomputable def conv (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), x i * y (n-i)

/-- The sequence supported at zero, with value one there. -/
def impulse (n : ℕ) : ℝ := if n = 0 then 1 else 0

@[simp] theorem conv_zero (x y : ℕ → ℝ) : conv x y 0 = x 0 * y 0 := by
  simp [conv]

/-- Separate the zeroth term and shift the first sequence. -/
theorem conv_succ (x y : ℕ → ℝ) (n : ℕ) :
    conv x y (n+1) = conv (fun i => x (i+1)) y n + x 0 * y (n+1) := by
  unfold conv
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_add_right, Nat.sub_zero]

theorem conv_add_left (x y z : ℕ → ℝ) (n : ℕ) :
    conv (fun i => x i + y i) z n = conv x z n + conv y z n := by
  simp [conv, add_mul, Finset.sum_add_distrib]

theorem conv_add_right (x y z : ℕ → ℝ) (n : ℕ) :
    conv x (fun i => y i + z i) n = conv x y n + conv x z n := by
  simp [conv, mul_add, Finset.sum_add_distrib]

theorem conv_smul_left (a : ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    conv (fun i => a * x i) y n = a * conv x y n := by
  simp only [conv, Finset.mul_sum, mul_assoc]

theorem conv_comm (x y : ℕ → ℝ) (n : ℕ) : conv x y n = conv y x n := by
  rw [conv, ← Finset.sum_range_reflect (fun i => x i * y (n-i)) (n+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hi', mul_comm]

theorem conv_assoc (x y z : ℕ → ℝ) (n : ℕ) :
    conv (conv x y) z n = conv x (conv y z) n := by
  induction n generalizing x y z with
  | zero => simp [mul_assoc]
  | succ n ih =>
    rw [conv_succ, conv_succ x (conv y z)]
    have h : (fun i => conv x y (i+1)) =
        (fun i => conv (fun j => x (j+1)) y i + x 0 * y (i+1)) := by
      funext i
      exact conv_succ x y i
    rw [h, conv_add_left, conv_smul_left, ih, conv_zero, conv_succ y z]
    ring

@[simp] theorem impulse_zero : impulse 0 = 1 := by simp [impulse]

@[simp] theorem impulse_succ (n : ℕ) : impulse (n+1) = 0 := by simp [impulse]

@[simp] theorem impulse_conv (x : ℕ → ℝ) (n : ℕ) : conv impulse x n = x n := by
  simp [conv, impulse, ite_mul]

@[simp] theorem conv_impulse (x : ℕ → ℝ) (n : ℕ) : conv x impulse n = x n := by
  rw [conv_comm, impulse_conv]

/-- Partial summation is convolution with the constant sequence one. -/
theorem total_eq_conv_one (x : ℕ → ℝ) (n : ℕ) :
    total x n = conv x (fun _ => 1) n := by
  simp [total, conv]

/-- Partial summation can be applied to either factor of a convolution. -/
theorem total_conv (x y : ℕ → ℝ) (n : ℕ) :
    total (conv x y) n = conv x (total y) n := by
  calc
    total (conv x y) n = conv (conv x y) (fun _ => 1) n :=
      total_eq_conv_one (conv x y) n
    _ = conv x (conv y (fun _ => 1)) n := conv_assoc x y (fun _ => 1) n
    _ = conv x (total y) n := by
      have h : conv y (fun _ => 1) = total y :=
        funext fun k => (total_eq_conv_one y k).symm
      rw [h]

theorem conv_total_left (x y : ℕ → ℝ) (n : ℕ) :
    conv (total x) y n = total (conv x y) n := by
  calc
    conv (total x) y n = conv y (total x) n := conv_comm (total x) y n
    _ = total (conv y x) n := (total_conv y x n).symm
    _ = total (conv x y) n := by
      have h : conv y x = conv x y := funext fun k => conv_comm y x k
      rw [h]

theorem conv_total_right (x y : ℕ → ℝ) (n : ℕ) :
    conv x (total y) n = total (conv x y) n :=
  (total_conv x y n).symm

/-- The triangular partial-sum identity in explicit summation form. -/
theorem total_conv_eq_sum (x y : ℕ → ℝ) (n : ℕ) :
    total (conv x y) n =
      ∑ i ∈ Finset.range (n+1), x i * total y (n-i) := by
  rw [total_conv]
  rfl

end FixFree



end
