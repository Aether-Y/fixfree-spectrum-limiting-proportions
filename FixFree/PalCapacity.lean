module

public import FixFree.Available
public import FixFree.Complete

@[expose] public section


namespace FixFree

open Finset
variable {q j : ℕ} {a b : Fin q} {w : Word (Fin q)}

/-- The first palindrome of length at least two on a branch below a. -/
def FirstPal (a : Fin q) : Code (Fin q) := fun w =>
  [a] <+: w ∧ 2 ≤ w.length ∧ Palindrome w ∧
    ∀ u, u <+: w → 2 ≤ u.length → u.length < w.length → ¬ Palindrome u

theorem firstPal_palindromic (a : Fin q) : Palindromic (FirstPal a) :=
  fun _ h => h.2.2.1

theorem FirstPal.eq_of_prefix {v : Word (Fin q)} (hw : FirstPal a w)
    (hv : FirstPal b v) (h : w <+: v) : w = v := by
  rcases h.length_le.eq_or_lt with he | hl
  · exact h.eq_of_length he
  · exact (hv.2.2.2 w h hw.2.1 hl hw.2.2.1).elim

theorem firstPal_prefixFree (a : Fin q) : PrefixFree (FirstPal a) :=
  fun _ _ hx hy => hx.eq_of_prefix hy

theorem firstPal_union_prefixFree (q : ℕ) :
    PrefixFree (fun w => ∃ a : Fin q, FirstPal a w) := by
  rintro x y ⟨_, hx⟩ ⟨_, hy⟩
  exact hx.eq_of_prefix hy

/-- The layer counted by c_j in the capacity criterion. -/
noncomputable def firstPalAt (a : Fin q) (j : ℕ) : Finset (Word (Fin q)) := by
  classical
  exact (wordsAt q j).filter (FirstPal a)

@[simp] theorem mem_firstPalAt :
    w ∈ firstPalAt a j ↔ w.length = j ∧ FirstPal a w := by
  classical
  simp [firstPalAt]

theorem firstPal_finite (a : Fin q) (j : ℕ) :
    {w | FirstPal a w ∧ w.length = j}.Finite := by
  apply (firstPalAt a j).finite_toSet.subset
  intro w hw
  exact mem_firstPalAt.mpr ⟨hw.2, hw.1⟩

theorem map_pal (f : Fin q → Fin q) (h : Palindrome w) :
    Palindrome (w.map f) := by
  unfold Palindrome at *
  rw [← List.map_reverse, h]

/-- Pull a proposed shorter palindrome back along the inverse permutation. -/
theorem FirstPal.map (e : Equiv.Perm (Fin q)) (h : FirstPal a w) :
    FirstPal (e a) (w.map e) := by
  refine ⟨h.1.map e, by simpa using h.2.1, map_pal e h.2.2.1, ?_⟩
  intro u hu hn hl hp
  apply h.2.2.2 (u.map e.symm) _ _ _ (map_pal e.symm hp)
  · simpa [List.map_map, Function.comp_def] using hu.map e.symm
  · simpa using hn
  · simpa using hl

private theorem firstPalAt_card_le (a b : Fin q) (j : ℕ) :
    (firstPalAt a j).card ≤ (firstPalAt b j).card := by
  let e := Equiv.swap a b
  apply card_le_card_of_injOn (List.map e)
  · intro x hx
    obtain ⟨hl, hp⟩ := mem_firstPalAt.mp hx
    exact mem_firstPalAt.mpr ⟨by simpa using hl, by simpa [e] using hp.map e⟩
  · intro x _ y _ h
    simpa [List.map_map, Function.comp_def] using congrArg (List.map e.symm) h

theorem firstPalAt_card_eq (a b : Fin q) (j : ℕ) :
    (firstPalAt a j).card = (firstPalAt b j).card :=
  le_antisymm (firstPalAt_card_le a b j) (firstPalAt_card_le b a j)

/-- Every proper prefix lies in the initial run a b^n. -/
theorem firstPal_replicate (hab : b ≠ a) (n : ℕ) :
    FirstPal a ((a :: List.replicate n b) ++ [a]) := by
  refine ⟨⟨List.replicate n b ++ [a], rfl⟩, by simp, by simp [Palindrome], ?_⟩
  intro u hu hn hl hp
  have p : u <+: a :: List.replicate n b := by
    apply List.prefix_of_prefix_length_le hu ⟨[a], rfl⟩
    simp only [List.length_append, List.length_singleton] at hl
    omega
  match u with
  | [] => simp at hn
  | [c] => simp at hn
  | c :: d :: ds =>
    obtain ⟨rfl, ht⟩ := List.cons_prefix_cons.mp p
    unfold Palindrome at hp
    have tail : c ∈ d :: ds := by
      change c ∈ (c :: d :: ds).tail
      rw [← hp, List.reverse_cons, List.reverse_cons, List.append_assoc]
      cases ds.reverse <;> simp
    exact hab (List.mem_replicate.mp (ht.mem tail)).2.symm

theorem firstPalAt_card_lower (a : Fin q) (hj : 3 ≤ j) :
    q - 1 ≤ (firstPalAt a j).card := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hc : (univ.erase a).card = q - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  rw [← hc]
  apply card_le_card_of_injOn (fun b => (a :: List.replicate (n + 1) b) ++ [a])
  · intro b hb
    exact mem_firstPalAt.mpr ⟨by simp; omega, firstPal_replicate (mem_erase.mp hb).1 _⟩
  · intro b _ c _ h
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
    exact h.2.1

end FixFree


end
