module

public import Std

@[expose] public section


namespace FixFree

/-- At offset i the truncation passes, but the next one fails. -/
def failureStep {α : Type} (A : Nat → α → Bool) (i : Nat) (x : α) : Bool :=
  A i x && !(A (i+1) x)

theorem splitStep {α : Type} (xs : List α) (p r : α → Bool)
    (down : ∀ x, r x = true → p x = true) :
    xs.countP r + xs.countP (fun x => p x && !(r x)) = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hr : r x with
    | true => simp [down x hr]; omega
    | false => cases hp : p x <;> simp <;> omega

/-- Finite coefficient identity. Take xs to be all continuations of a fixed
weight, A i to test through s+i, padding terminated paths by zeros. -/
theorem firstFailurePartition {α : Type} (xs : List α) (A : Nat → α → Bool)
    (start : ∀ x ∈ xs, A 0 x = true)
    (down : ∀ i x, A (i+1) x = true → A i x = true) (N : Nat) :
    xs.countP (A N) +
      ((List.range N).map fun i => xs.countP (failureStep A i)).sum = xs.length := by
  induction N with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
    clear down
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [start x (by simp), ih (fun y hy => start y (by simp [hy]))]
  | succ n ih =>
    have step : xs.countP (A (n+1)) + xs.countP (failureStep A n) = xs.countP (A n) := (splitStep xs (A n) (A (n+1)) (down n))
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

/-- One entry per word, with repetitions for equal lengths. The ordinary
tail Kraft sum is multiplied by q^T. -/
def tailMass (q T : Nat) (lengths : List Nat) : Nat :=
  (lengths.map fun j => if T / 2 < j then q ^ (T-j) else 0).sum

theorem tailMass_le (q T : Nat) (hq : 0 < q) (ls : List Nat) :
    tailMass q T ls ≤ ls.length * q ^ (T - (T / 2 + 1)) := by
  induction ls with
  | nil => simp [tailMass]
  | cons j ls ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    unfold tailMass at *
    rw [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    split
    · exact Nat.pow_le_pow_right hq (by omega)
    · exact Nat.zero_le _

/-- Ordinary inequality of Lemma failure, with 1-κ = d/D and denominators
cleared, implies the strict word bound in the proof of (badseries). -/
theorem ordinaryFailureWords {q T d D : Nat} (hq : 2 ≤ q) (hT : 2 ≤ T)
    (ls : List Nat)
    (failure : d^2 * q^T < 2 * D^2 * tailMass q T ls) :
    d^2 * q^(T / 2 + 1) < 2 * D^2 * ls.length := by
  apply Nat.lt_of_mul_lt_mul_right (a := q ^ (T - (T / 2 + 1)))
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (show T / 2 + 1 ≤ T by omega),
      Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le failure
    (Nat.mul_le_mul_left _ (tailMass_le q T (by omega) ls))

/-- Palindromic inequality of the same lemma, again with 1-κ = d/D. -/
theorem palindromicFailureWords {q T d D : Nat} (ls : List Nat)
    (failure : d * q^((T+1)/2) < D * ls.countP (fun j => (T+1)/2 < j)) :
    d * q^((T+1)/2) < D * ls.length :=
  Nat.lt_of_lt_of_le failure (Nat.mul_le_mul_left _ List.countP_le_length)

end FixFree



end
