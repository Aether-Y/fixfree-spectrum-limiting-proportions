module

public import FixFree.Words

@[expose] public section


namespace FixFree

universe u
variable {α : Type u} {C S : Code α}

/-- Any subset of the short layer excluding the common marker is allowed. -/
theorem core_union_wrap_fixFree (u : Word α)
    (hlen : ∀ ⦃x⦄, S x → x.length = u.length) (havoid : ¬ S u)
    (hf : FixFree C) : FixFree (fun x => S x ∨ wrapCode u C x) := by
  have sub : ∀ {x}, S x ∨ wrapCode u C x → markerCode u C x := by
    rintro x (hx | hx)
    · exact Or.inl ⟨hlen hx, fun e => havoid (e ▸ hx)⟩
    · exact Or.inr hx
  have h := markerCode_fixFree u hf
  constructor
  · intro x y hx hy
    exact h.1 (sub hx) (sub hy)
  · intro x y hx hy
    exact h.2 (sub hx) (sub hy)

/-- At some finite depth every branch has a codeword as a prefix. -/
def PrefixComplete (C : Code α) : Prop :=
  ∃ n : Nat, ∀ w : Word α, w.length = n → ∃ x, C x ∧ x <+: w

/-- On the branch a b b ... with b different from a, only [a] can be
    a nonempty palindromic prefix. -/
theorem singleton_of_complete_palindromic
    (hp : Palindromic C) (hne : ¬ C []) (hc : PrefixComplete C)
    (a : α) (ha : ∃ b, b ≠ a) : C [a] := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨n, cover⟩ := hc
  cases n with
  | zero =>
    obtain ⟨x, hx, h⟩ := cover [] rfl
    have e : x = [] := h.eq_of_length_le (Nat.zero_le _)
    exact (hne (e ▸ hx)).elim
  | succ n =>
    obtain ⟨x, hx, h⟩ := cover (a :: List.replicate n b) (by simp)
    cases x with
    | nil => exact (hne hx).elim
    | cons c t =>
      obtain ⟨rfl, ht⟩ := List.cons_prefix_cons.mp h
      cases t with
      | nil => exact hx
      | cons d ds =>
        have pal := hp hx
        unfold Palindrome at pal
        rw [List.reverse_cons] at pal
        have tail : c ∈ d :: ds := by
          change c ∈ (c :: d :: ds).tail
          rw [← pal, List.reverse_cons, List.append_assoc]
          cases ds.reverse <;> simp
        exact (hb (List.mem_replicate.mp (ht.mem tail)).2.symm).elim

theorem complete_palindromic_iff_singleton
    (halpha : ∀ a : α, ∃ b, b ≠ a) (hp : Palindromic C)
    (hne : ¬ C []) (hc : PrefixComplete C) (hf : PrefixFree C) (w : Word α) :
    C w ↔ ∃ a, w = [a] := by
  have allLetters := fun a => singleton_of_complete_palindromic hp hne hc a (halpha a)
  constructor
  · intro hw
    cases w with
    | nil => exact (hne hw).elim
    | cons a t => exact ⟨a, (hf (allLetters a) hw ⟨t, rfl⟩).symm⟩
  · rintro ⟨a, rfl⟩
    exact allLetters a

end FixFree


end
