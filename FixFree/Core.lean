module

public import FixFree.Available

@[expose] public section


namespace FixFree
open Finset

variable {q r k : ℕ} {u : List (Fin q)} {C U : Finset (List (Fin q))}

/-- A fixed layer avoiding the marker at both ends. -/
structure Core (u : List (Fin q)) (r k : ℕ) (C : Finset (List (Fin q))) : Prop where
  marker : u.length = r
  card : C.card = k
  safe : ∀ x ∈ C, x.length = 2*r+1 ∧ ¬ u <+: x ∧ ¬ u <:+ x

/-- The singleton pool removes the two shadows of u from wordsAt q (2*r+1). -/
theorem exists_core (hu : u.length = r)
    (hk : k ≤ q^(2*r+1) - 2*q^(2*r+1-r)) :
    ∃ C, Core u r k C := by
  have bound := pool_size {u} (2*r+1)
  rw [sum_singleton, hu] at bound
  obtain ⟨C, hC, hc⟩ := exists_subset_card_eq
    (show k ≤ (pool {u} (2*r+1)).card by omega)
  exact ⟨C, hu, hc, fun _ hx => pool_safe (hC hx) (mem_singleton_self u)⟩

namespace Core

variable (h : Core u r k C)
include h

theorem longer (h0 : [] ∉ U) (h1 : ∀ x ∈ U, x.length ≠ 1)
    {y} (hy : y ∈ U.image (wrap u)) : 2*r+1 < y.length := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have hn : x.length ≠ 0 := fun e => h0 (List.length_eq_zero_iff.mp e ▸ hx)
  have := h1 x hx
  rw [length_wrap, h.marker]
  omega

theorem union_fixFree (hf : FixFree (fun x => x ∈ U))
    (h0 : [] ∉ U) (h1 : ∀ x ∈ U, x.length ≠ 1) :
    FixFree (fun x => x ∈ C ∪ U.image (wrap u)) := by
  have hw := wrap_fixFree u hf
  have wrapped {x} (hx : x ∈ U.image (wrap u)) : wrapCode u (fun w => w ∈ U) x :=
    mem_image.mp hx
  constructor
  · intro x y hx hy hp
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hp.eq_of_length ((h.safe x hx).1.trans (h.safe y hy).1.symm)
    · obtain ⟨z, _, rfl⟩ := mem_image.mp hy
      have pre : u <+: wrap u z := ⟨z ++ u, by simp [wrap]⟩
      exact ((h.safe x hx).2.1 (List.prefix_of_prefix_length_le pre hp
        (by rw [h.marker, (h.safe x hx).1]; omega))).elim
    · exact (not_le.mpr (((h.safe y hy).1).trans_lt (h.longer h0 h1 hx)) hp.length_le).elim
    · exact hw.1 (wrapped hx) (wrapped hy) hp
  · intro x y hx hy hs
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hs.eq_of_length ((h.safe x hx).1.trans (h.safe y hy).1.symm)
    · obtain ⟨z, _, rfl⟩ := mem_image.mp hy
      have suf : u <:+ wrap u z := ⟨u ++ z, rfl⟩
      exact ((h.safe x hx).2.2 (List.suffix_of_suffix_length_le suf hs
        (by rw [h.marker, (h.safe x hx).1]; omega))).elim
    · exact (not_le.mpr (((h.safe y hy).1).trans_lt (h.longer h0 h1 hx)) hs.length_le).elim
    · exact hw.2 (wrapped hx) (wrapped hy) hs

theorem multiplicity_at_T (h0 : [] ∉ U) (h1 : ∀ x ∈ U, x.length ≠ 1) :
    ((C ∪ U.image (wrap u)).filter (fun w => w.length = 2*r+1)).card = k := by
  suffices (C ∪ U.image (wrap u)).filter (fun w => w.length = 2*r+1) = C by
    rw [this, h.card]
  ext x
  rw [mem_filter, mem_union]
  exact ⟨fun ⟨hx, he⟩ => hx.resolve_right (fun hy => (h.longer h0 h1 hy).ne he.symm),
    fun hx => ⟨Or.inl hx, (h.safe x hx).1⟩⟩

/-- Natural subtraction below the shift counts the empty layer, which is zero. -/
theorem multiplicity (h0 : [] ∉ U) (h1 : ∀ x ∈ U, x.length ≠ 1) (j : ℕ) :
    ((C ∪ U.image (wrap u)).filter (fun w => w.length = j)).card =
      (U.filter (fun w => w.length = j - 2*r)).card + (if j = 2*r+1 then k else 0) := by
  by_cases hj : j = 2*r+1
  · subst j
    have e : U.filter (fun w => w.length = 2*r+1 - 2*r) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hu, he⟩ := mem_filter.mp hx
      exact h1 x hu (by omega)
    simp only [h.multiplicity_at_T h0 h1, e, card_empty, zero_add, if_true]
  have e : C.filter (fun w => w.length = j) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hc, he⟩ := mem_filter.mp hx
    exact hj (he.symm.trans (h.safe x hc).1)
  rw [if_neg hj, add_zero, filter_union, e, empty_union, filter_image,
    card_image_of_injective _ (fun _ _ he => wrap_injective u he)]
  apply congrArg Finset.card
  ext x
  rw [mem_filter, mem_filter, length_wrap, h.marker]
  by_cases hx : x ∈ U
  · have hn : x.length ≠ 0 := fun he => h0 (List.length_eq_zero_iff.mp he ▸ hx)
    simp only [hx, true_and]
    omega
  · simp [hx]

end Core
end FixFree


end
