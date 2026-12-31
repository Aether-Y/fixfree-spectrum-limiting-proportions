module

public import FixFree.PalCapacityBinary
public import FixFree.PalFailure

@[expose] public section


namespace FixFree

open Finset

theorem firstPalAt_card_zero_of_lt_two {q : ℕ} {a : Fin q} {j : ℕ}
    (hj : j < 2) : (firstPalAt a j).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have ⟨_, hfirst⟩ := mem_firstPalAt.mp hw
  have hlen : 2 ≤ w.length := hfirst.2.1
  omega

/-- First-palindrome words of one length are bounded by all palindromes with
the same fixed initial letter. -/
theorem firstPalAt_card_le {q j : ℕ} (a : Fin q) (hj : 2 ≤ j) :
    (firstPalAt a j).card ≤ q ^ (((j + 1) / 2) - 1) := by
  let h := (j + 1) / 2
  have hh : 0 < h := by dsimp [h]; omega
  have hbound : j ≤ 2 * h := by dsimp [h]; omega
  let halves := (firstPalAt a j).image (List.take h)
  have hcard : halves.card = (firstPalAt a j).card := by
    dsimp [halves]
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    obtain ⟨hlx, hpx⟩ := mem_firstPalAt.mp hx
    obtain ⟨hly, hpy⟩ := mem_firstPalAt.mp hy
    exact pal_half_eq hbound hlx hly hpx.2.2.1 hpy.2.2.1 hxy
  have hhalf_len : ∀ z ∈ halves, z.length = h := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [List.length_take, (mem_firstPalAt.mp hw).1]
    exact Nat.min_eq_left (by dsimp [h]; omega)
  have hhalf_head : ∀ z ∈ halves, z.head? = some a := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hprefix := (mem_firstPalAt.mp hw).2.1
    obtain ⟨tail, rfl⟩ := hprefix
    obtain ⟨h', hhEq⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    rw [hhEq]
    simp
  let tails := halves.image List.tail
  have htail_inj : Set.InjOn List.tail (halves : Set (List (Fin q))) := by
    intro x hx y hy hxy
    have hxh := hhalf_head x hx
    have hyh := hhalf_head y hy
    cases x with
    | nil => simp at hxh
    | cons xa xt =>
      cases y with
      | nil => simp at hyh
      | cons ya yt =>
        have hxa : xa = a := by simpa using hxh
        have hya : ya = a := by simpa using hyh
        subst xa
        subst ya
        simp_all
  have htails : tails ⊆ wordsAt q (h - 1) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact in_wordsAt.mpr (by rw [List.length_tail, hhalf_len w hw])
  have hcard_tails : tails.card = halves.card :=
    Finset.card_image_of_injOn htail_inj
  calc
    (firstPalAt a j).card = halves.card := hcard.symm
    _ = tails.card := hcard_tails.symm
    _ ≤ (wordsAt q (h - 1)).card := Finset.card_le_card htails
    _ = q ^ (h - 1) := wordsAt_card q (h - 1)

/-- At length three, excluding the length-two palindrome removes one middle
letter from the q available choices. -/
theorem firstPalAt_three_card_le {q : ℕ} (a : Fin q) :
    (firstPalAt a 3).card ≤ q - 1 := by
  let choices := (univ : Finset (Fin q)).erase a
  let images := choices.image (fun b => [a, b, a])
  have hsubset : firstPalAt a 3 ⊆ images := by
    intro w hw
    obtain ⟨hlen, hfirst⟩ := mem_firstPalAt.mp hw
    obtain ⟨tail, rfl⟩ := hfirst.1
    have htail : tail.length = 2 := by simpa using hlen
    cases tail with
    | nil => simp at htail
    | cons b tail =>
      cases tail with
      | nil => simp at htail
      | cons c rest =>
        cases rest with
        | nil =>
          have hrev := hfirst.2.2.1
          unfold Palindrome at hrev
          have hpal : [c, b, a] = [a, b, c] := by simpa using hrev
          have hac : c = a := by
            have := congrArg (fun w : List (Fin q) => w.head?) hpal
            simpa using this
          have hba : b ≠ a := by
            intro hba
            have hpref : [a, a] <+: [a, b, c] := by simp [hba]
            have hpal2 : Palindrome [a, a] := by simp [Palindrome]
            have hlen2 : 2 ≤ ([a, a] : List (Fin q)).length := by simp
            have hlenlt : ([a, a] : List (Fin q)).length < ([a, b, c] : List (Fin q)).length := by simp
            exact hfirst.2.2.2 [a, a] hpref hlen2 hlenlt hpal2
          apply Finset.mem_image.mpr
          refine ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩, ?_⟩
          simp [hac]
        | cons d rest => simp at htail
  have himage : images.card = q - 1 := by
    have hinj : Function.Injective (fun b : Fin q => [a, b, a]) := by
      intro b c h
      have := congrArg (fun w : List (Fin q) => w[1]?) h
      simpa using this
    calc
      images.card = choices.card := by
        dsimp [images]
        exact Finset.card_image_of_injective choices hinj
      _ = q - 1 := by simp [choices]
  exact (Finset.card_le_card hsubset).trans_eq himage

end FixFree


end
