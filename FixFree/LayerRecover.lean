module

public import FixFree.HalfKraftLayer
public import FixFree.UnitPal

@[expose] public section


namespace FixFree
open Finset

lemma sum_padded_counts (ns : List ℕ) :
    (∑ i ∈ range ns.length, ns[i]?.getD 0) = ns.sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [List.length_cons, sum_range_succ']
    simp [ih, Nat.add_comm]

lemma mass_of_sum_zero (q : ℕ) (ns : List ℕ) (h : ns.sum = 0) :
    scaledMass q ns = 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.sum_cons] at h
    simp [scaledMass, show n = 0 by omega, ih (by omega)]

/-- Recover the bounded length layers of a realization, including trailing zero layers. -/
theorem layer_of_realizes {q : ℕ} {pal : Bool} {ν ns : List ℕ}
    (h : realizes q pal (ν, ns)) :
    ∃ C : Finset (List (Fin q)), LayerCode q (ν ++ ns) C ∧
      (pal = true → Palindromic (fun w => w ∈ C)) ∧ C.card = (ν ++ ns).sum := by
  obtain ⟨C, hne, hf, hp, hc⟩ := h
  let l := ν ++ ns
  change ∀ i : ℕ, (C.filter (fun w => w.length = i+1)).card = l[i]?.getD 0 at hc
  have pos (w) (hw : w ∈ C) : 0 < w.length :=
    List.length_pos_iff.mpr (by rintro rfl; exact hne hw)
  have bound (w) (hw : w ∈ C) : w.length ≤ l.length := by
    by_contra! ht
    have hz := hc (w.length - 1)
    rw [List.getElem?_eq_none (by omega), Option.getD_none, card_eq_zero] at hz
    have hm : w ∈ C.filter (fun x => x.length = w.length - 1 + 1) :=
      mem_filter.mpr ⟨hw, by omega⟩
    rw [hz] at hm
    exact notMem_empty _ hm
  have card : C.card = l.sum := by
    have maps : Set.MapsTo (fun w : List (Fin q) => w.length - 1) C (range l.length) := by
      intro w hw
      apply mem_range.mpr
      change w.length - 1 < l.length
      have := pos w hw
      have := bound w hw
      omega
    rw [card_eq_sum_card_fiberwise maps, ← sum_padded_counts l]
    refine sum_congr rfl fun i _ => ?_
    rw [← hc i]
    congr 1
    exact filter_congr fun w hw => by have := pos w hw; omega
  refine ⟨C, ⟨hne, hf, bound, hc, ?_⟩, hp, card⟩
  change (∑ w ∈ C, q ^ (l.length - w.length)) = scaledMass q l
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst q
    have empty : C = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro (_ | ⟨x, xs⟩) hw
      · exact hne hw
      · exact Fin.elim0 x
    rw [empty, card_empty] at card
    rw [empty, sum_empty, mass_of_sum_zero _ _ card.symm]
  have hk := kraft_tail_of_counts (C := C) hq l 0 (by simpa using hc)
  rw [filter_true_of_mem pos, zero_add, eq_div_iff (by positivity)] at hk
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_sum, ← hk, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [Nat.cast_pow, pow_sub₀ _ (by positivity) (bound w hw), mul_comm]

end FixFree


end
