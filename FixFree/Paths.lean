module

public import Std

@[expose] public section


namespace FixFree

/-! Integer form of simplified/paths.tex. The initial vector ν has exactly
s entries (pad it with zeros if necessary). Only the continuation is trimmed.
A path lists departures, so its terminal zero is implicit. -/

/-- Numerator at denominator q^ns.length, with the first entry at depth one. -/
def scaledMass (q : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => n * q ^ ns.length + scaledMass q ns

def Trimmed : List Nat → Prop
  | [] => True
  | n :: ns => (0 < n ∨ ns ≠ []) ∧ Trimmed ns

def FixedSpectrum (q a : Nat) (ν ns : List Nat) : Prop :=
  Trimmed ns ∧ scaledMass q (ν ++ ns) = a * q ^ ns.length

def startState (xs : List Nat) : Nat := xs.headD 0

def ResidualPath (q : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => 0 < x ∧ startState xs ≤ q * x ∧ ResidualPath q xs

def pathCounts (q : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (q * x - startState xs) :: pathCounts q xs

def residuals (q p : Nat) : List Nat → List Nat
  | [] => []
  | n :: ns => p :: residuals q (q * p - n) ns

variable {q a p m : Nat} {ν ns xs : List Nat}

@[simp] theorem pathCounts_length (q : Nat) (xs : List Nat) :
    (pathCounts q xs).length = xs.length := by
  induction xs <;> simp_all [pathCounts]

@[simp] theorem residuals_length (q p : Nat) (ns : List Nat) :
    (residuals q p ns).length = ns.length := by
  induction ns generalizing p <;> simp_all [residuals]

theorem scaledMass_append (q : Nat) (ν ns : List Nat) :
    scaledMass q (ν ++ ns) = scaledMass q ν * q ^ ns.length + scaledMass q ns := by
  induction ν with
  | nil => simp [scaledMass]
  | cons n ν ih =>
    simp only [List.cons_append, scaledMass, List.length_append, Nat.pow_add, ih,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem trimmed_pos (hq : 2 ≤ q) (ht : Trimmed ns) (hne : ns ≠ []) :
    0 < scaledMass q ns := by
  induction ns with
  | nil => contradiction
  | cons n ns ih =>
    obtain ⟨h, ht'⟩ := ht
    rw [scaledMass]
    rcases h with hn | hns
    · have := Nat.mul_pos hn (Nat.pow_pos (n := ns.length) (show 0 < q by omega))
      omega
    · have := ih ht' hns
      omega

theorem recoverPath (hq : 2 ≤ q) (ht : Trimmed ns)
    (he : scaledMass q ns = p * q ^ ns.length) :
    ResidualPath q (residuals q p ns) ∧ startState (residuals q p ns) = p ∧
    pathCounts q (residuals q p ns) = ns := by
  induction ns generalizing p with
  | nil => simp [scaledMass] at he; subst p; simp [residuals, ResidualPath, startState, pathCounts]
  | cons n ns ih =>
    have hp : 0 < p := by
      have h := trimmed_pos hq ht (by simp)
      apply Nat.pos_of_ne_zero
      intro hz
      simp [show p = 0 by omega] at he
      omega
    rw [scaledMass, List.length_cons, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm p q] at he
    have hn : n ≤ q * p := Nat.le_of_mul_le_mul_right
      (show n * q ^ ns.length ≤ q * p * q ^ ns.length by omega) (Nat.pow_pos (by omega))
    have ht' : Trimmed ns := ht.2
    obtain ⟨hv, hs, hc⟩ := ih (p := q * p - n) ht' (by rw [Nat.sub_mul]; omega)
    rw [residuals, ResidualPath, pathCounts, hs, hc]
    exact ⟨⟨hp, Nat.sub_le _ _, hv⟩, rfl, by rw [Nat.sub_sub_self hn]⟩

theorem recoverCounts (hq : 2 ≤ q) (hv : ResidualPath q xs) :
    Trimmed (pathCounts q xs) ∧
    scaledMass q (pathCounts q xs) = startState xs * q ^ xs.length ∧
    residuals q (startState xs) (pathCounts q xs) = xs := by
  induction xs with
  | nil => simp [pathCounts, Trimmed, scaledMass, startState, residuals]
  | cons x xs ih =>
    obtain ⟨hx, hb, hv'⟩ := hv
    obtain ⟨ht, he, hr⟩ := ih hv'
    rw [pathCounts]
    change Trimmed _ ∧ scaledMass _ _ = x * q ^ (x :: xs).length ∧ residuals q x _ = _
    refine ⟨⟨?_, ht⟩, ?_, ?_⟩
    · cases xs with
      | nil => left; exact Nat.mul_pos (by omega) hx
      | cons y ys => right; simp [pathCounts]
    · rw [scaledMass, pathCounts_length, he, ← Nat.add_mul, Nat.sub_add_cancel hb,
        List.length_cons, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm q x]
    · rw [residuals, Nat.sub_sub_self hb, hr]

/-- Recover the initial residual without assuming that the initial vector fits. -/
theorem FixedSpectrum.toPath (hq : 2 ≤ q) (h : FixedSpectrum q a ν ns) :
    scaledMass q ν ≤ a ∧
    ResidualPath q (residuals q (a - scaledMass q ν) ns) ∧
    startState (residuals q (a - scaledMass q ν) ns) = a - scaledMass q ν ∧
    pathCounts q (residuals q (a - scaledMass q ν) ns) = ns := by
  obtain ⟨ht, he⟩ := h
  rw [scaledMass_append] at he
  exact ⟨Nat.le_of_mul_le_mul_right (he ▸ Nat.le_add_right _ _ : scaledMass q ν * q ^ ns.length ≤
    a * q ^ ns.length) (Nat.pow_pos (by omega)), recoverPath hq ht (by rw [Nat.sub_mul]; omega)⟩

theorem ResidualPath.toSpectrum (hq : 2 ≤ q) (hv : ResidualPath q xs)
    (h : scaledMass q ν + startState xs = a) :
    FixedSpectrum q a ν (pathCounts q xs) ∧
    residuals q (a - scaledMass q ν) (pathCounts q xs) = xs := by
  obtain ⟨ht, he, hr⟩ := recoverCounts hq hv
  refine ⟨⟨ht, ?_⟩, ?_⟩
  · rw [scaledMass_append, pathCounts_length, he, ← Nat.add_mul, h]
  · rw [show a - scaledMass q ν = startState xs by omega, hr]

theorem ResidualPath.length_le_weight (hv : ResidualPath q xs) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, _, ht⟩ := hv
    have := ih ht
    rw [List.length_cons, List.sum_cons]
    omega

theorem ResidualPath.weight_budget (hq : 2 ≤ q) (hv : ResidualPath q xs) :
    (pathCounts q xs).sum = startState xs + (q - 1) * xs.sum := by
  induction xs with
  | nil => simp [pathCounts, startState]
  | cons x xs ih =>
    obtain ⟨_, hb, ht⟩ := hv
    have hx := Nat.mul_le_mul_right x (show 1 ≤ q by omega)
    rw [Nat.one_mul] at hx
    rw [pathCounts, List.sum_cons, ih ht, List.sum_cons, Nat.mul_add, Nat.sub_one_mul q x]
    change _ = x + _
    omega

def initialWeight (q : Nat) (ν : List Nat) : Nat :=
  (scaledMass q ν - ν.sum) / (q - 1)

theorem power_split (q r : Nat) (hq : 2 ≤ q) :
    ∃ b, q ^ r = 1 + (q - 1) * b := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b + q ^ r, ?_⟩
    rw [Nat.pow_succ', Nat.mul_add, ← Nat.add_assoc, ← hb, Nat.sub_one_mul]
    have := Nat.mul_le_mul_right (q ^ r) (show 1 ≤ q by omega)
    rw [Nat.one_mul] at this
    omega

theorem initialWeight_exact (hq : 2 ≤ q) (ν : List Nat) :
    scaledMass q ν = ν.sum + (q - 1) * initialWeight q ν := by
  induction ν with
  | nil => simp [scaledMass, initialWeight]
  | cons n ν ih =>
    obtain ⟨b, hb⟩ := power_split q ν.length hq
    have he : scaledMass q (n :: ν) =
        (n :: ν).sum + (q - 1) * (n * b + initialWeight q ν) := by
      rw [scaledMass, hb, ih, List.sum_cons, Nat.mul_add, Nat.mul_one,
        Nat.mul_left_comm n (q - 1), Nat.mul_add]
      omega
    unfold initialWeight
    rw [he, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]

/-- The additive form avoids truncating W - wν when W < wν. -/
theorem ResidualPath.total_budget (hq : 2 ≤ q) (hv : ResidualPath q xs)
    (h : scaledMass q ν + startState xs = a) :
    (ν ++ pathCounts q xs).sum + (q - 1) * initialWeight q ν =
      a + (q - 1) * xs.sum := by
  rw [List.sum_append, hv.weight_budget hq]
  have := initialWeight_exact hq ν
  omega

/-- Exact cutoff even for m < a, including the empty path. -/
theorem ResidualPath.cutoff_all (hq : 2 ≤ q) (hv : ResidualPath q xs) (ν : List Nat) :
    (ν ++ pathCounts q xs).sum ≤ m ↔
      ν.sum + startState xs ≤ m ∧
      xs.sum ≤ (m - (ν.sum + startState xs)) / (q - 1) := by
  rw [List.sum_append, hv.weight_budget hq, Nat.le_div_iff_mul_le (by omega),
    Nat.mul_comm xs.sum]
  omega

/-- For m ≥ a the common floor is a natural number. -/
theorem ResidualPath.cutoff_iff (hq : 2 ≤ q) (hv : ResidualPath q xs)
    (h : scaledMass q ν + startState xs = a) (hm : a ≤ m) :
    (ν ++ pathCounts q xs).sum ≤ m ↔
      xs.sum ≤ (m - a) / (q - 1) + initialWeight q ν := by
  have hd : 0 < q - 1 := by omega
  have := hv.total_budget hq h
  rw [← Nat.sub_le_iff_le_add, Nat.le_div_iff_mul_le hd, Nat.mul_comm,
    Nat.mul_sub]
  omega

theorem FixedSpectrum.length_bound (hq : 2 ≤ q) (hs : FixedSpectrum q a ν ns)
    (hm : a ≤ m) (hc : (ν ++ ns).sum ≤ m) :
    (ν ++ ns).length ≤ ν.length + ((m - a) / (q - 1) + initialWeight q ν) := by
  obtain ⟨hf, hv, hp, hr⟩ := hs.toPath hq
  have h : scaledMass q ν + startState (residuals q (a - scaledMass q ν) ns) = a := by omega
  have hb := Nat.le_trans hv.length_le_weight ((hv.cutoff_iff hq h hm).mp (by rwa [hr]))
  rw [residuals_length] at hb
  rw [List.length_append]
  exact Nat.add_le_add_left hb _

end FixFree


end
