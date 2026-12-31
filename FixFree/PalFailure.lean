module

public import FixFree.Available
public import FixFree.PalindromeBound

@[expose] public section


namespace FixFree
open Finset

variable {q T : ℕ} {w : List (Fin q)}

def palWordsAt (q T : ℕ) :=
  (wordsAt q T).filter fun w => w.reverse = w

@[simp] theorem in_palWordsAt :
    w ∈ palWordsAt q T ↔ w.length = T ∧ w.reverse = w := by
  simp [palWordsAt]

-- The middle block is empty for even T and a singleton for odd T.
lemma complete_half (u : List (Fin q)) (hu : u.length = (T+1)/2) :
    ∃ w ∈ palWordsAt q T, w.take ((T+1)/2) = u := by
  let a := u.take (T/2)
  let b := u.drop (T/2)
  have hab : a ++ b = u := List.take_append_drop _ _
  have hb : b.length ≤ 1 := by
    simp only [b, List.length_drop]
    omega
  have rb : b.reverse = b := by
    revert hb
    generalize b = z
    match z with
    | [] | [_] => simp
    | _ :: _ :: _ => simp
  refine ⟨u ++ a.reverse, in_palWordsAt.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_reverse, a, List.length_take]
    omega
  · rw [← hab, List.reverse_append, List.reverse_reverse, List.reverse_append, rb,
      List.append_assoc]
  · rw [← hu, List.take_left]

theorem palWordsAt_card (q T : ℕ) : (palWordsAt q T).card = q^((T+1)/2) := by
  apply Nat.le_antisymm (palindrome_count_bound _ fun _ hw => in_palWordsAt.mp hw)
  have sub : wordsAt q ((T+1)/2) ⊆ (palWordsAt q T).image (List.take ((T+1)/2)) :=
    fun u hu => mem_image.mpr (complete_half u (in_wordsAt.mp hu))
  rw [← wordsAt_card]
  exact (card_le_card sub).trans card_image_le

def palShadow (T : ℕ) (x : List (Fin q)) :=
  (palWordsAt q T).filter fun w => x <+: w

-- Truncating x to h letters leaves zero free letters whenever x.length ≥ h.
theorem palShadow_card (T : ℕ) (x : List (Fin q)) :
    (palShadow T x).card ≤ q^((T+1)/2 - x.length) := by
  let h := (T+1)/2
  have inj : Set.InjOn (List.take h) (↑(palShadow T x) : Set (List (Fin q))) := by
    intro u hu v hv he
    obtain ⟨lu, pu⟩ := in_palWordsAt.mp (mem_filter.mp hu).1
    obtain ⟨lv, pv⟩ := in_palWordsAt.mp (mem_filter.mp hv).1
    exact pal_half_eq (by unfold h; omega) lu lv pu pv he
  have sub : (palShadow T x).image (List.take h) ⊆
      (wordsAt q (h - x.length)).image (x.take h ++ ·) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    obtain ⟨hw, hp⟩ := mem_filter.mp hu
    obtain ⟨v, hv⟩ := hp.take h
    refine mem_image.mpr ⟨v, in_wordsAt.mpr ?_, hv⟩
    have len := congrArg List.length hv
    rw [List.length_take, (in_palWordsAt.mp hw).1, List.length_append,
      List.length_take] at len
    unfold h at *
    omega
  rw [← card_image_of_injOn inj, ← wordsAt_card]
  exact (card_le_card sub).trans card_image_le

def palPool (C : Finset (List (Fin q))) (T : ℕ) :=
  (palWordsAt q T).filter fun w => ∀ x ∈ C, ¬ x <+: w

@[simp] theorem in_palPool {C : Finset (List (Fin q))} :
    w ∈ palPool C T ↔ w.length = T ∧ Palindrome w ∧ ∀ x ∈ C, ¬ x <+: w := by
  simp [palPool, Palindrome, and_assoc]

theorem palPool_size (C : Finset (List (Fin q))) (T : ℕ) :
    q^((T+1)/2) ≤ (palPool C T).card + ∑ x ∈ C, q^((T+1)/2 - x.length) := by
  have sub : palWordsAt q T ⊆ palPool C T ∪ C.biUnion (palShadow T) := by
    intro w hw
    by_cases h : w ∈ C.biUnion (palShadow T)
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.mpr ⟨hw, fun x hx hp =>
        h (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hw, hp⟩⟩)⟩)
  rw [← palWordsAt_card]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans
      (sum_le_sum fun x _ => palShadow_card T x)) _))

end FixFree


end
