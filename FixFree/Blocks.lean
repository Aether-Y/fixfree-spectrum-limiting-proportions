module

public import FixFree.ReturnPaths

@[expose] public section


/-! First-return witnesses and the absolute majorant in simplified/paths.tex. -/

namespace FixFree.ReturnPaths

open Finset

variable {q t n : ℕ} {r : ℝ}

/-- The implicit final state 1 is not charged. -/
theorem R_odd_pos (hq : 2 ≤ q) (j : ℕ) : 0 < R q (1 + 2 * j) := by
  have hp : ∀ k t : ℕ, 0 < t → ResidualPath q (t :: List.replicate k 2) := by
    intro k
    induction k with
    | zero => intro t ht; simp [ResidualPath, startState, ht]
    | succ k ih =>
      intro t ht
      rw [List.replicate_succ]
      exact ⟨ht, hq.trans (Nat.le_mul_of_pos_right q ht), ih 2 (by decide)⟩
  apply card_pos.mpr
  refine ⟨1 :: List.replicate j 2, mem_blocks.mpr ⟨⟨hp j 1 Nat.one_pos, rfl, ?_⟩, ?_⟩⟩
  · simp [List.sum_replicate, Nat.mul_comm]
  · simp [List.mem_replicate]

theorem R_six_pos (hq : 2 ≤ q) : 0 < R q 6 := by
  apply card_pos.mpr
  refine ⟨[1,2,3], mem_blocks.mpr ?_⟩
  simp [ResidualPath, startState]
  omega

theorem A_lt (h : n < t) : A q t n = 0 := by
  have he : paths q t n = ∅ := card_eq_zero.mp (B_lt h)
  simp [A, blocks, he]

/-- Drop the successor bound by allowing states 2 through qt+1.
The index preceding these states accounts for the empty continuation. -/
theorem step_le (q t n : ℕ) (ht : 0 < t) :
    A q t (t+n) ≤ (if n = 0 then 1 else 0) +
      ∑ i ∈ range (q*t), A q (2+i) n := by
  let f := fun i => (blocks q (2+i) n).image (List.cons t)
  have sub : blocks q t (t+n) ⊆
      (paths q 0 n).image (List.cons t) ∪ (range (q*t)).biUnion f := by
    intro l hl
    obtain ⟨⟨hp, hs, hw⟩, ha⟩ := mem_blocks.mp hl
    cases l with
    | nil => exact (ht.ne' hs.symm).elim
    | cons x l =>
      change x = t at hs
      subst x
      have hw' : l.sum = n := Nat.add_left_cancel (by simpa only [List.sum_cons] using hw)
      rcases hp with ⟨_, hb, hv⟩
      cases l with
      | nil =>
        exact mem_union_left _ (mem_image.mpr ⟨[], mem_paths.mpr ⟨hv, rfl, hw'⟩, rfl⟩)
      | cons y ys =>
        change y ≤ q*t at hb
        simp only [List.tail_cons, List.mem_cons, not_or] at ha
        have hy : 0 < y := hv.1
        exact mem_union_right _ (mem_biUnion.mpr ⟨y-2, mem_range.mpr (by omega),
          mem_image.mpr ⟨y :: ys, mem_blocks.mpr
            ⟨⟨hv, show y = 2+(y-2) by omega, hw'⟩, ha.2⟩, rfl⟩⟩)
  rw [← B_zero q n]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    card_image_le (card_biUnion_le.trans ?_)))
  exact sum_le_sum fun i _ => card_image_le

theorem geo (hr : 0 < r) (hr1 : r < 1) (m : ℕ) :
    ∑ i ∈ range m, r^(2+i) ≤ r^2/(1-r) := by
  simp only [pow_add, ← mul_sum]
  rw [geom_sum_eq hr1.ne m, show r-1 = -(1-r) by ring, div_neg, ← neg_div,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith [mul_nonneg (sq_nonneg r) (pow_nonneg hr.le m)]

theorem A_partial_le (q : ℕ) (ht : 0 < t) (hr : 0 < r) (hr1 : r < 1)
    (hs : r^2/(1-r) < 1) (N : ℕ) :
    ∑ n ∈ range N, (A q t n : ℝ)*r^n ≤ r^t/(1-r^2/(1-r)) := by
  have hd := sub_pos.mpr hs
  induction N using Nat.strong_induction_on generalizing t with
  | ind N ih =>
    by_cases h : N ≤ t
    · rw [sum_eq_zero (fun i hi => by
        rw [A_lt ((mem_range.mp hi).trans_le h), Nat.cast_zero, zero_mul])]
      positivity
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ N by omega)
    rw [sum_range_add, sum_eq_zero (fun i hi => by
      rw [A_lt (mem_range.mp hi), Nat.cast_zero, zero_mul]), zero_add]
    let d := 1-r^2/(1-r)
    calc
      _ ≤ ∑ n ∈ range m, r^t * ((if n = 0 then (1:ℝ) else 0) +
          ∑ i ∈ range (q*t), (A q (2+i) n : ℝ)*r^n) := by
        apply sum_le_sum
        intro n _
        have hb := Nat.cast_le (α := ℝ) |>.mpr (step_le q t n ht)
        rw [Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hb
        refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ r^(t+n))).trans_eq ?_
        rw [pow_add, ← sum_mul]
        by_cases hn : n = 0
        · simp [hn, mul_comm]
        · rw [if_neg hn]; ring
      _ ≤ r^t * (1 + r^2/(1-r)/d) := by
        rw [← mul_sum, sum_add_distrib, sum_comm (s := range m) (t := range (q*t))]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · simp only [sum_ite_eq', mem_range]
          split <;> simp
        · refine (sum_le_sum fun i _ => ih m (by omega) (show 0 < 2+i by omega)).trans ?_
          simp only [div_eq_mul_inv, ← sum_mul]
          simp only [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right (geo hr hr1 _) hd.le
      _ = _ := by
        unfold d
        have h1r : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
        have h1rr : (1 : ℝ) - r - r ^ 2 ≠ 0 := by
          have : r ^ 2 < 1 - r := (div_lt_one (sub_pos.mpr hr1)).mp hs
          linarith
        field_simp [h1r, h1rr]
        ring

theorem A_majorant (q : ℕ) (ht : 0 < t) (hr : 0 < r) (hr1 : r < 1)
    (hs : r^2/(1-r) < 1) :
    Summable (fun n => (A q t n : ℝ)*r^n) ∧
    ∑' n, (A q t n : ℝ)*r^n ≤ r^t/(1-r^2/(1-r)) := by
  have h := A_partial_le q ht hr hr1 hs
  exact ⟨summable_of_sum_range_le (fun n => by positivity) h,
    Real.tsum_le_of_sum_range_le (fun n => by positivity) h⟩

theorem R_majorant (q : ℕ) (hr : 0 < r) (hr1 : r < 1) (hs : r^2/(1-r) < 1) :
    Summable (fun n => (R q n : ℝ)*r^n) ∧
    ∑' n, (R q n : ℝ)*r^n ≤ r/(1-r^2/(1-r)) := by
  simpa only [R, pow_one] using A_majorant q Nat.one_pos hr hr1 hs

theorem R_abs_majorant (q : ℕ) (hr : 0 < r) (hr1 : r < 1)
    (hs : r^2/(1-r) < 1) {z : ℝ} (hz : |z| ≤ r) :
    Summable (fun n => |(R q n : ℝ)*z^n|) ∧
    ∑' n, |(R q n : ℝ)*z^n| ≤ r/(1-r^2/(1-r)) := by
  have h (N : ℕ) : ∑ n ∈ range N, |(R q n : ℝ)*z^n| ≤ r/(1-r^2/(1-r)) := by
    have hb := A_partial_le q Nat.one_pos hr hr1 hs N
    rw [pow_one] at hb
    refine (sum_le_sum fun i _ => ?_).trans hb
    rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz i) (Nat.cast_nonneg _)
  exact ⟨summable_of_sum_range_le (fun _ => abs_nonneg _) h,
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) h⟩

end FixFree.ReturnPaths


end
