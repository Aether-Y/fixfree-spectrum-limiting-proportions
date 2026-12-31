module

public import FixFree.PalNecessary
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section


namespace FixFree

open Finset
noncomputable section

def palCylinder {q : ℕ} (N : ℕ) (w : List (Fin q)) :
    Finset (List (Fin q)) :=
  (wordsAt q (N - w.length)).image (w ++ ·)

theorem palCylinder_card {q N : ℕ} {w : List (Fin q)}
    (_hw : w.length ≤ N) :
    (palCylinder N w).card = q ^ (N - w.length) := by
  unfold palCylinder
  rw [Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_left h),
    wordsAt_card]

theorem palCylinder_mem {q N : ℕ} {w z : List (Fin q)}
    (hw : w.length ≤ N) (hz : z ∈ palCylinder N w) :
    z.length = N ∧ w <+: z := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨by rw [List.length_append, in_wordsAt.mp ht, Nat.add_sub_of_le hw], ⟨t, rfl⟩⟩

noncomputable def firstPalThrough {q : ℕ} (a : Fin q) (N : ℕ) :
    Finset (List (Fin q)) :=
  (range (N + 1)).biUnion (firstPalAt a)

theorem mem_firstPalThrough {q : ℕ} {a : Fin q} {N : ℕ}
    {w : List (Fin q)} :
    w ∈ firstPalThrough a N ↔ FirstPal a w ∧ w.length ≤ N := by
  constructor
  · intro hw
    obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hlen, hfirst⟩ := mem_firstPalAt.mp hwj
    exact ⟨hfirst, by rw [hlen]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩
  · rintro ⟨hfirst, hlen⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hlen), ?_⟩
    exact mem_firstPalAt.mpr ⟨rfl, hfirst⟩

theorem firstPalThrough_cylinders_disjoint {q : ℕ} {a : Fin q} {N : ℕ}
    {x y : List (Fin q)} (hx : x ∈ firstPalThrough a N)
    (hy : y ∈ firstPalThrough a N) (hne : x ≠ y) :
    Disjoint (palCylinder N x) (palCylinder N y) := by
  apply Finset.disjoint_left.mpr
  intro z hzx hzy
  obtain ⟨_, px⟩ := palCylinder_mem (mem_firstPalThrough.mp hx).2 hzx
  obtain ⟨_, py⟩ := palCylinder_mem (mem_firstPalThrough.mp hy).2 hzy
  rcases le_total x.length y.length with hlen | hlen
  · exact hne (firstPal_prefixFree a (mem_firstPalThrough.mp hx).1
      (mem_firstPalThrough.mp hy).1 (List.prefix_of_prefix_length_le px py hlen))
  · exact hne ((firstPal_prefixFree a (mem_firstPalThrough.mp hy).1
      (mem_firstPalThrough.mp hx).1 (List.prefix_of_prefix_length_le py px hlen)).symm)

theorem firstPalThrough_kraft {q : ℕ} (a : Fin q) (N : ℕ) :
    ∑ w ∈ firstPalThrough a N, ((q : ℝ) ^ w.length)⁻¹ ≤ 1 / q := by
  classical
  have hq : 0 < q := Nat.zero_lt_of_lt a.isLt
  have hqR : (q : ℝ) ≠ 0 := by positivity
  let S := firstPalThrough a N
  have hlen : ∀ w ∈ S, w.length ≤ N := by
    intro w hw
    exact (mem_firstPalThrough.mp hw).2
  have hdisj : Set.PairwiseDisjoint (S : Set (List (Fin q))) (palCylinder N) := by
    rintro x hx y hy hne
    exact firstPalThrough_cylinders_disjoint hx hy hne
  by_cases hN : N = 0
  · have hS : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hlen' := (mem_firstPalThrough.mp hw).2
      have hfirst := (mem_firstPalThrough.mp hw).1
      have hfirstlen := hfirst.2.1
      omega
    have hS' : firstPalThrough a N = ∅ := by simpa [S] using hS
    rw [hS']
    simp only [Finset.sum_empty]
    positivity
  let fixedFirstLevel : Finset (List (Fin q)) :=
    (wordsAt q (N - 1)).image (fun t => a :: t)
  have hfixed_card : fixedFirstLevel.card = q ^ (N - 1) := by
    dsimp [fixedFirstLevel]
    rw [Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
      wordsAt_card]
  have hsubset : S.biUnion (palCylinder N) ⊆ fixedFirstLevel := by
    intro z hz
    obtain ⟨w, hw, hz⟩ := Finset.mem_biUnion.mp hz
    have hzlen := (palCylinder_mem (hlen w hw) hz).1
    have hpref := (palCylinder_mem (hlen w hw) hz).2
    have hfirst := (mem_firstPalThrough.mp hw).1.1
    have ha : [a] <+: z := hfirst.trans hpref
    cases z with
    | nil => simp at ha
    | cons b t =>
      have hab : a = b := by simpa using ha
      subst b
      apply Finset.mem_image.mpr
      refine ⟨t, in_wordsAt.mpr ?_, rfl⟩
      simp only [List.length_cons] at hzlen ⊢
      omega
  have hcount : (S.biUnion (palCylinder N)).card =
      ∑ w ∈ S, q ^ (N - w.length) := by
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro w hw
    exact palCylinder_card (hlen w hw)
  have hbound : (∑ w ∈ S, q ^ (N - w.length)) ≤ q ^ (N - 1) := by
    calc
      _ = (S.biUnion (palCylinder N)).card := hcount.symm
      _ ≤ fixedFirstLevel.card := Finset.card_le_card hsubset
      _ = q ^ (N - 1) := hfixed_card
  have hreal :
      ∑ w ∈ S, (q : ℝ) ^ (N - w.length) ≤ (q : ℝ) ^ (N - 1) := by
    exact_mod_cast hbound
  have hscale :
      (∑ w ∈ S, ((q : ℝ) ^ w.length)⁻¹) =
        ((q : ℝ) ^ N)⁻¹ * ∑ w ∈ S, (q : ℝ) ^ (N - w.length) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [pow_sub₀ _ hqR (hlen w hw)]
    field_simp
  rw [hscale]
  have hpos : 0 < (q : ℝ) ^ N := by positivity
  have hnorm : ((q : ℝ) ^ N)⁻¹ * (q : ℝ) ^ (N - 1) = 1 / q := by
    have hpN : (q : ℝ) ^ N = (q : ℝ) ^ (N - 1 + 1) := by
      congr 1
      omega
    rw [hpN, pow_succ]
    field_simp [hqR]
  calc
    ((q : ℝ) ^ N)⁻¹ * ∑ w ∈ S, (q : ℝ) ^ (N - w.length)
        ≤ ((q : ℝ) ^ N)⁻¹ * (q : ℝ) ^ (N - 1) :=
          mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hpos.le)
    _ = 1 / q := hnorm

theorem firstPal_mass_partial {q : ℕ} (a : Fin q) (N : ℕ) :
    ∑ j ∈ range (N + 1),
      ((firstPalAt a j).card : ℝ) * ((q : ℝ) ^ j)⁻¹ ≤ 1 / q := by
  classical
  have hdecomp :
      (∑ w ∈ firstPalThrough a N, ((q : ℝ) ^ w.length)⁻¹) =
        ∑ j ∈ range (N + 1),
          ∑ w ∈ firstPalAt a j, ((q : ℝ) ^ w.length)⁻¹ := by
    simpa [firstPalThrough] using
      (Finset.sum_biUnion
        (s := range (N + 1)) (t := firstPalAt a)
        (f := fun w => ((q : ℝ) ^ w.length)⁻¹)
        (by
          intro i hi j hj hne
          apply Finset.disjoint_left.mpr
          intro w hwi hwj
          have hiw := (mem_firstPalAt.mp hwi).1
          have hjw := (mem_firstPalAt.mp hwj).1
          exact hne (hiw.symm.trans hjw)))
  have hlevels : ∀ j ∈ range (N + 1),
      (∑ w ∈ firstPalAt a j, ((q : ℝ) ^ w.length)⁻¹) =
        ((firstPalAt a j).card : ℝ) * ((q : ℝ) ^ j)⁻¹ := by
    intro j hj
    calc
      _ = ∑ _w ∈ firstPalAt a j, ((q : ℝ) ^ j)⁻¹ := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [(mem_firstPalAt.mp hw).1]
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    _ = ∑ w ∈ firstPalThrough a N, ((q : ℝ) ^ w.length)⁻¹ := by
      rw [hdecomp]
      apply Finset.sum_congr rfl
      intro j hj
      exact (hlevels j hj).symm
    _ ≤ 1 / q := firstPalThrough_kraft a N

theorem firstPal_mass_term_eq {q : ℕ} (a : Fin q) (j : ℕ) :
    ((firstPalAt a j).card : ℝ) * (q : ℝ) ^ (-(j : ℤ)) =
      ((firstPalAt a j).card : ℝ) * ((q : ℝ) ^ j)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

theorem firstPal_mass_summable (q : ℕ) (a : Fin q) :
    Summable (fun j : ℕ =>
      ((firstPalAt a j).card : ℝ) * (q : ℝ) ^ (-(j : ℤ))) := by
  have hterm : ∀ j : ℕ, 0 ≤
      ((firstPalAt a j).card : ℝ) * (q : ℝ) ^ (-(j : ℤ)) := by
    intro j
    rw [firstPal_mass_term_eq a j]
    positivity
  apply summable_of_sum_range_le (c := 1 / (q : ℝ)) hterm
  intro N
  have hp := firstPal_mass_partial a (N - 1)
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : N - 1 + 1 = N := by omega
    rw [hN'] at hp
    calc
      ∑ j ∈ range N,
          ((firstPalAt a j).card : ℝ) * (q : ℝ) ^ (-(j : ℤ))
          = ∑ j ∈ range N,
              ((firstPalAt a j).card : ℝ) * ((q : ℝ) ^ j)⁻¹ := by
                apply Finset.sum_congr rfl
                intro j hj
                exact firstPal_mass_term_eq a j
      _ ≤ 1 / q := hp

theorem Bq_le_one_div (q : ℕ) (a : Fin q) : Bq q a ≤ 1 / q := by
  rw [Bq]
  have hterm : ∀ j : ℕ, 0 ≤
      ((firstPalAt a j).card : ℝ) * (q : ℝ) ^ (-(j : ℤ)) := by
    intro j
    rw [firstPal_mass_term_eq a j]
    positivity
  exact Real.tsum_le_of_sum_range_le (c := 1 / (q : ℝ)) hterm (by
    intro N
    have hp := firstPal_mass_partial a (N - 1)
    by_cases hN : N = 0
    · simp [hN]
    · have hN' : N - 1 + 1 = N := by omega
      rw [hN'] at hp
      calc
        ∑ j ∈ range N,
            ((firstPalAt a j).card : ℝ) * (q : ℝ) ^ (-(j : ℤ))
            = ∑ j ∈ range N,
                ((firstPalAt a j).card : ℝ) * ((q : ℝ) ^ j)⁻¹ := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  exact firstPal_mass_term_eq a j
        _ ≤ 1 / q := hp)

end
end FixFree




end
