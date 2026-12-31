module

public import FixFree.Root
public import FixFree.PalCapacityBinary
public import FixFree.PalCapacityMassBound
public import FixFree.GapQuantitative
public import FixFree.Main

@[expose] public section

namespace FixFree

open Finset Filter Topology ReturnPaths
open scoped Classical
noncomputable section

/-- Tightened one-step bound for first-return blocks from state 1:
every successor state `y ≥ 2` satisfies `y ≤ q`, giving at most `q - 1` terms. -/
theorem step_le_one (q n : ℕ) :
    A q 1 (1 + n) ≤ (if n = 0 then 1 else 0) +
      ∑ i ∈ range (q - 1), A q (2 + i) n := by
  let f := fun i => (blocks q (2 + i) n).image (List.cons 1)
  have sub : blocks q 1 (1 + n) ⊆
      (paths q 0 n).image (List.cons 1) ∪ (range (q - 1)).biUnion f := by
    intro l hl
    obtain ⟨⟨hp, hs, hw⟩, ha⟩ := mem_blocks.mp hl
    cases l with
    | nil => exact (Nat.one_pos.ne' hs.symm).elim
    | cons x l =>
      change x = 1 at hs
      subst x
      have hw' : l.sum = n := Nat.add_left_cancel (by simpa only [List.sum_cons] using hw)
      rcases hp with ⟨_, hb, hv⟩
      cases l with
      | nil =>
        exact mem_union_left _ (mem_image.mpr ⟨[], mem_paths.mpr ⟨hv, rfl, hw'⟩, rfl⟩)
      | cons y ys =>
        change y ≤ q * 1 at hb
        simp only [List.tail_cons, List.mem_cons, not_or] at ha
        have hy : 0 < y := hv.1
        have hy2 : 2 ≤ y := by omega
        exact mem_union_right _ (mem_biUnion.mpr ⟨y - 2, mem_range.mpr (by omega),
          mem_image.mpr ⟨y :: ys, mem_blocks.mpr
            ⟨⟨hv, show y = 2 + (y - 2) by omega, hw'⟩, ha.2⟩, rfl⟩⟩)
  rw [← B_zero q n]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    card_image_le (card_biUnion_le.trans ?_)))
  exact sum_le_sum fun i _ => card_image_le

/-- Explicit upper bound on the first-return series `R q` from the finite sum
of majorants over `u = 2, ..., q`. -/
theorem returnSeries_le_finite_majorant (q : ℕ) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hs : r ^ 2 / (1 - r) < 1) :
    ∑' n, (R q n : ℝ) * r ^ n ≤
      r * (1 + (∑ i ∈ range (q - 1), r ^ (2 + i)) / (1 - r ^ 2 / (1 - r))) := by
  have hd : 0 < 1 - r ^ 2 / (1 - r) := sub_pos.mpr hs
  have hsum := (R_majorant q hr hr1 hs).1
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro N
  cases N with
  | zero =>
    simp only [range_zero, sum_empty]
    have hnonneg : 0 ≤ ∑ i ∈ range (q - 1), r ^ (2 + i) :=
      sum_nonneg fun _ _ => by positivity
    positivity
  | succ m =>
    rw [sum_range_succ']
    have h0 : R q 0 = 0 := by
      unfold R A
      have : blocks q 1 0 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro l hl
        obtain ⟨⟨_, hstart, hsum0⟩, _⟩ := mem_blocks.mp hl
        cases l with
        | nil => simp [startState] at hstart
        | cons x xs =>
          simp only [startState, List.headD_cons] at hstart
          simp only [List.sum_cons] at hsum0
          omega
      simp [this]
    rw [h0, Nat.cast_zero, zero_mul, add_zero]
    calc
      ∑ k ∈ range m, (R q (k + 1) : ℝ) * r ^ (k + 1)
          ≤ ∑ k ∈ range m, r * ((if k = 0 then (1 : ℝ) else 0) +
              ∑ i ∈ range (q - 1), (A q (2 + i) k : ℝ) * r ^ k) := by
        apply sum_le_sum
        intro k _
        have hb : (A q 1 (1 + k) : ℝ) ≤ (if k = 0 then (1 : ℝ) else 0) +
            ∑ i ∈ range (q - 1), (A q (2 + i) k : ℝ) := by
          have := Nat.cast_le (α := ℝ) |>.mpr (step_le_one q k)
          simpa using this
        have hstep : (R q (k + 1) : ℝ) * r ^ (k + 1) ≤
            ((if k = 0 then (1 : ℝ) else 0) +
              ∑ i ∈ range (q - 1), (A q (2 + i) k : ℝ)) * (r * r ^ k) := by
          rw [R, show k + 1 = 1 + k by omega, pow_add, pow_one]
          exact mul_le_mul_of_nonneg_right hb (by positivity)
        refine hstep.trans_eq ?_
        rw [mul_comm _ (r * r ^ k), mul_assoc, mul_add]
        congr 1
        rw [mul_sum]
        congr 1
        · by_cases hk : k = 0 <;> simp [hk]
        · apply sum_congr rfl; intro i _; ring
      _ ≤ r * (1 + (∑ i ∈ range (q - 1), r ^ (2 + i)) / (1 - r ^ 2 / (1 - r))) := by
        rw [← mul_sum, sum_add_distrib, sum_comm (s := range m) (t := range (q - 1))]
        apply mul_le_mul_of_nonneg_left _ hr.le
        apply add_le_add
        · simp only [sum_ite_eq', mem_range]
          split <;> simp
        · refine (sum_le_sum fun i _ => A_partial_le q (by omega) hr hr1 hs m).trans ?_
          simp only [div_eq_mul_inv, ← sum_mul]
          exact le_rfl

theorem returnSeries_half_lt_one {q : ℕ} (_hq : 2 ≤ q) :
    ∑' n, (R q n : ℝ) * (1 / 2 : ℝ) ^ n < 1 := by
  have hle := returnSeries_le_finite_majorant q
    (r := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hgeo : ∑ i ∈ range (q - 1), (1 / 2 : ℝ) ^ (2 + i) < 1 / 2 := by
    simp only [pow_add, ← mul_sum]
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (q - 1) := by positivity
    have hrew : (1 / 2 : ℝ) ^ 2 * (((1 / 2 : ℝ) ^ (q - 1) - 1) / ((1 / 2 : ℝ) - 1)) =
        1 / 2 - (1 / 2) * (1 / 2 : ℝ) ^ (q - 1) := by ring
    rw [hrew]
    linarith
  have hcalc : (1 / 2 : ℝ) * (1 + (∑ i ∈ range (q - 1), (1 / 2 : ℝ) ^ (2 + i)) /
      (1 - (1 / 2 : ℝ) ^ 2 / (1 - 1 / 2))) < 1 := by
    norm_num
    linarith
  exact hle.trans_lt hcalc

theorem returnSeries_binary_27_50_lt_one :
    ∑' n, (R 2 n : ℝ) * (27 / 50 : ℝ) ^ n < 1 := by
  have hle := returnSeries_le_finite_majorant 2
    (r := 27 / 50) (by norm_num) (by norm_num) (by norm_num)
  have hcalc : (27 / 50 : ℝ) *
      (1 + (∑ i ∈ range (2 - 1), (27 / 50 : ℝ) ^ (2 + i)) /
        (1 - (27 / 50 : ℝ) ^ 2 / (1 - 27 / 50))) < 1 := by
    norm_num
  exact hle.trans_lt hcalc

/-- Proposition 4(ii): Explicit Perron root enclosures for all `q ≥ 2` and `q = 2`. -/
theorem perron_root_enclosures {q : ℕ} (hq : 2 ≤ q) :
    (∃ ρ : ℝ, 1 / 2 < ρ ∧ ρ < 61 / 100 ∧ HasSum (fun n => (R q n : ℝ) * ρ ^ n) 1) ∧
    (q = 2 → ∃ ρ : ℝ, 27 / 50 < ρ ∧ ρ < 61 / 100 ∧ HasSum (fun n => (R 2 n : ℝ) * ρ ^ n) 1) := by
  have hcont : ContinuousOn (fun x : ℝ => ∑' n, (R q n : ℝ) * x ^ n) (Set.Icc 0 (61 / 100)) :=
    continuousOn_returnSeries q (by norm_num) (by norm_num) (by norm_num)
  have hhi : 1 < ∑' n, (R q n : ℝ) * (61 / 100 : ℝ) ^ n := one_lt_returnSeries hq
  constructor
  · have hcont' := hcont.mono (Set.Icc_subset_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl)
    obtain ⟨ρ, hρ, heq⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 61 / 100) hcont'
      ⟨returnSeries_half_lt_one hq, hhi⟩
    have hm := (R_abs_majorant q (r := 61 / 100) (by norm_num) (by norm_num) (by norm_num)
      (show |ρ| ≤ 61 / 100 by rw [abs_of_pos (by linarith [hρ.1])]; exact hρ.2.le)).1.of_abs
    exact ⟨ρ, hρ.1, hρ.2, heq ▸ hm.hasSum⟩
  · rintro rfl
    have hcont' := hcont.mono (Set.Icc_subset_Icc (by norm_num : (0 : ℝ) ≤ 27 / 50) le_rfl)
    obtain ⟨ρ, hρ, heq⟩ := intermediate_value_Ioo (by norm_num : (27 / 50 : ℝ) ≤ 61 / 100) hcont'
      ⟨returnSeries_binary_27_50_lt_one, hhi⟩
    have hm := (R_abs_majorant 2 (r := 61 / 100) (by norm_num) (by norm_num) (by norm_num)
      (show |ρ| ≤ 61 / 100 by rw [abs_of_pos (by linarith [hρ.1])]; exact hρ.2.le)).1.of_abs
    exact ⟨ρ, hρ.1, hρ.2, heq ▸ hm.hasSum⟩

/-- Proposition 4(i): First-palindrome capacity dichotomy between `q = 2` and `q ≥ 3`,
together with the explicit upper bound `Bq q a ≤ 2 / (q * (q - 1))`. -/
theorem pal_capacity_dichotomy {q : ℕ} (hq : 2 ≤ q) (a : Fin q) :
    (q = 2 → Bq q a = 1 / 2 ∧ ∀ k ≤ 2, palCapacity q k a = 1) ∧
    (3 ≤ q → Bq q a ≤ 2 / ((q : ℝ) * (q - 1 : ℝ)) ∧ Bq q a < 1 / (q : ℝ) ∧
      ∀ k < q, palCapacity q k a < 1) := by
  constructor
  · rintro rfl
    exact ⟨Bq_binary_eq_half a, fun k hk => palCapacity_binary_eq_one a hk⟩
  · intro hq3
    exact ⟨Bq_le_two_div_q_mul_pred hq a,
      by
        by_cases h3 : q = 3
        · subst q; exact Bq_lt_one_div_of_three a
        · exact Bq_lt_one_div_of_four_le (by omega) a,
      fun k hk => palCapacity_lt_one_of_three_le hq3 a hk⟩

end
end FixFree

end
