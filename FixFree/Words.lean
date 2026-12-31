module

public import Std

@[expose] public section


namespace FixFree

universe u
abbrev Word (α : Type u) := List α
abbrev Code (α : Type u) := Word α → Prop

variable {α : Type u} {C : Code α} {x y : Word α}

def Palindrome (x : Word α) : Prop := x.reverse = x
def Palindromic (C : Code α) : Prop := ∀ ⦃x⦄, C x → Palindrome x
def PrefixFree (C : Code α) : Prop :=
  ∀ ⦃x y⦄, C x → C y → x <+: y → x = y
def SuffixFree (C : Code α) : Prop :=
  ∀ ⦃x y⦄, C x → C y → x <:+ y → x = y
def FixFree (C : Code α) : Prop := PrefixFree C ∧ SuffixFree C

theorem prefix_iff_suffix_of_palindrome (hx : Palindrome x) (hy : Palindrome y) :
    x <+: y ↔ x <:+ y := by
  unfold Palindrome at hx hy
  constructor <;> intro h <;> simpa only [hx, hy] using h.reverse

theorem fixFree_of_palindromic_prefixFree (hp : Palindromic C) (hf : PrefixFree C) :
    FixFree C := by
  refine ⟨hf, ?_⟩
  intro x y hx hy h
  exact hf hx hy ((prefix_iff_suffix_of_palindrome (hp hx) (hp hy)).mpr h)

def wrap (u x : Word α) : Word α := u ++ x ++ u

@[simp] theorem length_wrap (u x : Word α) :
    (wrap u x).length = x.length + 2 * u.length := by
  simp only [wrap, List.length_append]
  omega

@[simp] theorem reverse_wrap (u x : Word α) :
    (wrap u x).reverse = wrap u.reverse x.reverse := by
  simp [wrap, List.append_assoc]

theorem Palindrome.wrap {u : Word α} (hu : Palindrome u) (hx : Palindrome x) :
    Palindrome (FixFree.wrap u x) := by
  unfold Palindrome at *
  rw [reverse_wrap, hu, hx]

theorem prefix_of_wrap_prefix {u : Word α} (h : wrap u x <+: wrap u y) :
    x <+: y := by
  have hl := h.length_le
  simp only [length_wrap] at hl
  simp only [wrap, List.append_assoc, List.prefix_append_right_inj] at h
  exact List.prefix_of_prefix_length_le ((List.prefix_append x u).trans h)
    (List.prefix_append y u) (by omega)

theorem suffix_of_wrap_suffix {u : Word α} (h : wrap u x <:+ wrap u y) :
    x <:+ y := by
  have hr := h.reverse
  rw [reverse_wrap, reverse_wrap] at hr
  simpa using (prefix_of_wrap_prefix hr).reverse

theorem wrap_injective (u : Word α) (h : wrap u x = wrap u y) : x = y := by
  have hl := congrArg List.length h
  simp only [length_wrap] at hl
  exact (prefix_of_wrap_prefix (u := u) (x := x) (y := y)
    (by rw [h]; exact List.prefix_refl _)).eq_of_length (by omega)

def wrapCode (u : Word α) (C : Code α) : Code α :=
  fun z => ∃ x, C x ∧ wrap u x = z

theorem wrap_fixFree (u : Word α) (hf : FixFree C) : FixFree (wrapCode u C) := by
  constructor
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h
    exact congrArg (wrap u) (hf.1 hx hy (prefix_of_wrap_prefix h))
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h
    exact congrArg (wrap u) (hf.2 hx hy (suffix_of_wrap_suffix h))

/-- The short layer contains every word of the marker length except the marker. -/
def markerCode (u : Word α) (C : Code α) : Code α :=
  fun z => (z.length = u.length ∧ z ≠ u) ∨ wrapCode u C z

theorem markerCode_fixFree (u : Word α) (hf : FixFree C) : FixFree (markerCode u C) := by
  have hw := wrap_fixFree u hf
  have longer : ∀ z, wrapCode u C z → u.length ≤ z.length := by
    rintro _ ⟨w, _, rfl⟩
    rw [length_wrap]
    omega
  constructor
  · intro x y hx hy h
    rcases hx with ⟨lx, nx⟩ | hx <;> rcases hy with ⟨ly, _⟩ | hy
    · exact h.eq_of_length (lx.trans ly.symm)
    · obtain ⟨w, _, rfl⟩ := hy
      have p : u <+: wrap u w := by simp [wrap, List.append_assoc]
      exact absurd ((List.prefix_of_prefix_length_le h p (by omega)).eq_of_length lx) nx
    · exact h.eq_of_length_le (ly ▸ longer x hx : y.length ≤ x.length)
    · exact hw.1 hx hy h
  · intro x y hx hy h
    rcases hx with ⟨lx, nx⟩ | hx <;> rcases hy with ⟨ly, _⟩ | hy
    · exact h.eq_of_length (lx.trans ly.symm)
    · obtain ⟨w, _, rfl⟩ := hy
      have s : u <:+ wrap u w := List.suffix_append _ _
      exact absurd ((List.suffix_of_suffix_length_le h s (by omega)).eq_of_length lx) nx
    · exact h.eq_of_length_le (ly ▸ longer x hx : y.length ≤ x.length)
    · exact hw.2 hx hy h

end FixFree


end
