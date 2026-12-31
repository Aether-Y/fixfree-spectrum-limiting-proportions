module

public import FixFree.Model
public import FixFree.BadSplit

@[expose] public section


namespace FixFree
open Finset

variable {q : ℕ} {pal : Bool} {v u : Spec} {ν ns : List ℕ}

theorem realizes.pal_to_ff (h : realizes q true v) : realizes q false v := by
  obtain ⟨C, he, hf, _, hc⟩ := h
  exact ⟨C, he, hf, by simp, hc⟩

/-- Cut the witnessing code at word length k, retaining the zero padding. -/
theorem realizes.truncate (h : realizes q pal v) (k : ℕ)
    (hu : u.1 ++ u.2 = (v.1 ++ v.2).take k) : realizes q pal u := by
  obtain ⟨C, he, hf, hp, hc⟩ := h
  let D := C.filter (fun w => w.length ≤ k)
  have sub : D ⊆ C := filter_subset _ _
  refine ⟨D, fun hx => he (sub hx), ?_, ?_, ?_⟩
  · constructor
    · intro x y hx hy
      exact hf.1 (sub hx) (sub hy)
    · intro x y hx hy
      exact hf.2 (sub hx) (sub hy)
  · intro e x hx
    exact hp e (sub hx)
  · intro i
    rw [hu, List.getElem?_take]
    by_cases hi : i < k
    · rw [if_pos hi, ← hc i]
      congr 1
      ext w
      simp only [D, mem_filter]
      exact ⟨fun t => ⟨t.1.1, t.2⟩, fun t => ⟨⟨t.1, by rw [t.2]; omega⟩, t.2⟩⟩
    · rw [if_neg hi]
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro w hw
      simp only [D, mem_filter] at hw
      omega

theorem realizes.of_prefix (h : realizes q pal v)
    (hu : (u.1 ++ u.2) <+: (v.1 ++ v.2)) : realizes q pal u := by
  obtain ⟨t, ht⟩ := hu
  apply h.truncate (u.1 ++ u.2).length
  rw [← ht, List.take_append_of_le_length le_rfl, List.take_length]

theorem realizes.take (h : realizes q pal (ν, ns)) (k : ℕ) :
    realizes q pal (ν, ns.take k) :=
  h.truncate (ν.length + k) (List.take_length_add_append k).symm

theorem realizes.prefixClosedTest (h : realizes q pal (ν, [])) :
    PrefixClosedTest q (realizes q pal) ν :=
  ⟨h, fun _ hx j => hx.take j⟩

/-- Truncate the counts, since truncating the states changes the last count. -/
theorem prefixPassesQ_realizes_iff (q : ℕ) (pal : Bool) (ν xs : List ℕ) (k : ℕ) :
    prefixPassesQ q (realizes q pal) ν xs k ↔
      realizes q pal (ν, (pathCounts q xs).take k) := by
  refine ⟨fun h => h k le_rfl, ?_⟩
  intro h j hj
  simpa only [List.take_take, min_eq_left hj] using h.take j

theorem prefixPassesQ_realizes_final (q : ℕ) (pal : Bool) (ν xs : List ℕ)
    {k : ℕ} (hk : xs.length ≤ k) :
    prefixPassesQ q (realizes q pal) ν xs k ↔ realizes q pal (ν, pathCounts q xs) := by
  rw [prefixPassesQ_realizes_iff, List.take_of_length_le (by simpa using hk)]

theorem prefixPassesBool_realizes_iff (q : ℕ) (pal : Bool) (ν xs : List ℕ)
    {k : ℕ} (hk : xs.length ≤ k) :
    prefixPassesBool q (realizes q pal) ν k xs = true ↔
      realizes q pal (ν, pathCounts q xs) := by
  classical
  rw [prefixPassesBool, decide_eq_true_eq, prefixPassesQ_realizes_final q pal ν xs hk]

end FixFree


end
