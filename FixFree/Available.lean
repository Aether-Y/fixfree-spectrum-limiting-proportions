module

public import FixFree.Model

@[expose] public section

namespace FixFree
open Finset
variable {q n k : ℕ} {C : Finset (List (Fin q))}

def wordsAt (q n : ℕ) : Finset (List (Fin q)) :=
  (univ : Finset (Fin n → Fin q)).image List.ofFn

@[simp] theorem in_wordsAt {x : List (Fin q)} : x ∈ wordsAt q n ↔ x.length = n := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  · rintro rfl
    exact mem_image.mpr ⟨x.get,mem_univ _,List.ofFn_get _⟩

@[simp] theorem wordsAt_card (q n : ℕ) : (wordsAt q n).card = q^n := by
  unfold wordsAt
  rw [card_image_of_injective _ List.ofFn_injective, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

def shadow (n : ℕ) (x : List (Fin q)) :=
  let l := wordsAt q (n-x.length)
  l.image (x ++ ·) ∪ l.image (· ++ x)

lemma shadow_card (n : ℕ) (x : List (Fin q)) : (shadow n x).card ≤ 2*q^(n-x.length) := by
  unfold shadow
  refine (card_union_le _ _).trans ?_
  rw [two_mul, ← wordsAt_card q (n-x.length)]
  exact Nat.add_le_add card_image_le card_image_le

def pool (C : Finset (List (Fin q))) (n : ℕ) :=
  wordsAt q n \ C.biUnion (shadow n)

lemma pool_size (C : Finset (List (Fin q))) (n : ℕ) :
    q^n ≤ (pool C n).card + 2*(∑ x ∈ C, q^(n-x.length)) := by
  have bound : (C.biUnion (shadow n)).card ≤ 2*(∑ x ∈ C, q^(n-x.length)) := by
    rw [Finset.mul_sum]
    exact card_biUnion_le.trans (sum_le_sum fun i _ => shadow_card _ _)
  have sub : wordsAt q n ⊆ pool C n ∪ C.biUnion (shadow n) := by
    intro x hx
    by_cases h : x ∈ C.biUnion (shadow n)
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [wordsAt_card] at h
  exact h.trans (Nat.add_le_add_left bound _)

lemma pool_safe {w x : List (Fin q)} (hw : w ∈ pool C n) (hx : x ∈ C) :
    w.length = n ∧ ¬ x <+: w ∧ ¬ x <:+ w := by
  obtain ⟨hl,h⟩ := mem_sdiff.mp hw
  have len := in_wordsAt.mp hl
  have ban : x ∈ C → w ∈ shadow n x → False :=
    fun hx' h' => h (mem_biUnion.mpr ⟨x,hx',h'⟩)
  refine ⟨len,?_,?_⟩
  · rintro ⟨u,rfl⟩
    rw [List.length_append] at len
    exact ban hx (mem_union_left _ (mem_image.mpr ⟨u,in_wordsAt.mpr (by omega),rfl⟩))
  · rintro ⟨u,rfl⟩
    rw [List.length_append] at len
    exact ban hx (mem_union_right _ (mem_image.mpr ⟨u,in_wordsAt.mpr (by omega),rfl⟩))

lemma extend_safe {D : Finset (List (Fin q))} (h : FixFree (fun x => x ∈ C))
    (hl : ∀ x ∈ C, x.length < n) (hd : D ⊆ pool C n) :
    FixFree (fun x => x ∈ C ∪ D) := by
  have len (x) (hx : x ∈ D) := in_wordsAt.mp (mem_sdiff.mp (hd hx)).1
  constructor
  · intro x y hx hy hp
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact h.1 hx hy hp
    · exact ((pool_safe (hd hy) hx).2.1 hp).elim
    · exact (not_le.mpr ((hl y hy).trans_eq (len x hx).symm) hp.length_le).elim
    · exact hp.eq_of_length ((len x hx).trans (len y hy).symm)
  · intro x y hx hy hp
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact h.2 hx hy hp
    · exact ((pool_safe (hd hy) hx).2.2 hp).elim
    · exact (not_le.mpr ((hl y hy).trans_eq (len x hx).symm) hp.length_le).elim
    · exact hp.eq_of_length ((len x hx).trans (len y hy).symm)
end FixFree



end
