module

public import FixFree.BadSeries
public import FixFree.Sparse

@[expose] public section


/-! Counting first-failure segments in (sparse) of simplified/extensions.tex. -/

namespace FixFree.ReturnPaths

open Finset
noncomputable section
open scoped Classical

variable {q t k v L : ℕ} {pal : Bool} {ν : List ℕ}

def boxes (v : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => (range (v + 1) ×ˢ boxes v k).image fun a => a.1 :: a.2

lemma mem_boxes {p : List ℕ} (hl : p.length = k) (hs : p.sum ≤ v) :
    p ∈ boxes v k := by
  subst k
  induction p with
  | nil => simp [boxes]
  | cons x p ih =>
    rw [List.sum_cons] at hs
    rw [List.length_cons, boxes]
    exact mem_image.mpr ⟨(x, p), mem_product.mpr
      ⟨mem_range.mpr (by omega), ih (by omega)⟩, rfl⟩

lemma card_boxes (v k : ℕ) : (boxes v k).card ≤ (v + 1)^k := by
  induction k with
  | zero => simp [boxes]
  | succ k ih =>
    rw [boxes, pow_succ']
    refine card_image_le.trans ?_
    rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ ih

theorem badKeys_card_le (q t : ℕ) (pal : Bool) (ν : List ℕ) (k v : ℕ) :
    (badKeys q t pal ν k v).card ≤ (v + 1)^k * (q * v + 1) := by
  have sub : badKeys q t pal ν k v ⊆ boxes v k ×ˢ range (q * v + 1) := by
    rintro ⟨p, u⟩ ha
    obtain ⟨hu, hl, hs, _⟩ := mem_badKeys.mp ha
    exact mem_product.mpr ⟨mem_boxes hl hs.le, mem_range.mpr (Nat.lt_succ_of_le hu)⟩
  refine (card_le_card sub).trans ?_
  rw [card_product, card_range]
  exact Nat.mul_le_mul_right _ (card_boxes v k)

/-- The depth tag and the terminal state cost one extra factor each. -/
theorem badAll_card_sparse
    (h : ∀ k p u, (p, u) ∈ badKeys q t pal ν k v →
      k ≤ L * (Nat.log 2 (v + 1) + 1)) :
    (badAll q t pal ν v).card ≤
      ((q + L + 2) * (v + 1)) ^ ((q + L + 2) * (Nat.log 2 (v + 1) + 1)) := by
  let d := Nat.log 2 (v + 1) + 1
  let b := (q + L + 2) * (v + 1)
  have hv : v + 1 ≤ b := by unfold b; nlinarith
  have hu : q * v + 1 ≤ b := by unfold b; nlinarith
  have he : L * d + 2 ≤ (q + L + 2) * d := by unfold d; nlinarith
  rw [badAll, Finset.card_sigma]
  calc
    _ ≤ ∑ _k ∈ range (v + 1), b^(L * d) * b := by
      refine sum_le_sum fun k _ => ?_
      by_cases hn : (badKeys q t pal ν k v).Nonempty
      · obtain ⟨⟨p, u⟩, ha⟩ := hn
        exact (badKeys_card_le q t pal ν k v).trans (Nat.mul_le_mul
          ((Nat.pow_le_pow_right (Nat.succ_pos v) (h k p u ha)).trans
            (Nat.pow_le_pow_left hv _)) hu)
      · simp [not_nonempty_iff_eq_empty.mp hn]
    _ = (v + 1) * (b^(L * d) * b) := by simp
    _ ≤ b * (b^(L * d) * b) := Nat.mul_le_mul_right _ hv
    _ = b^(L * d + 2) := by rw [pow_succ', pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right (lt_of_lt_of_le (Nat.succ_pos v) hv) he

end
end FixFree.ReturnPaths


end
