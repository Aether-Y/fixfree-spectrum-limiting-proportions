module

public import FixFree.Model

@[expose] public section

namespace FixFree
open Finset

theorem pal_half_eq {α : Type*} {n h : ℕ}
    (hh : n ≤ 2*h) {x y : List α} (hx : x.length = n) (hy : y.length = n)
    (px : x.reverse = x) (py : y.reverse = y)
    (ht : x.take h = y.take h) : x = y := by
  have front (i : ℕ) (hi : i < h) : x[i]? = y[i]? := by
    simpa only [List.getElem?_take,if_pos hi] using congrArg (fun z => z[i]?) ht
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hi hj
  have eq : x[i]? = y[i]? := by
    by_cases hs : i < h
    · exact front i hs
    · have ex := List.getElem?_reverse hi
      have ey := List.getElem?_reverse hj
      rw [px,hx] at ex
      rw [py,hy] at ey
      exact ex.trans ((front _ (by omega)).trans ey.symm)
  simpa only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.some.injEq] using eq

theorem palindrome_count_bound {q n : ℕ} (C : Finset (List (Fin q)))
    (h : ∀ w ∈ C, w.length = n ∧ w.reverse = w) : C.card ≤ q^((n+1)/2) := by
  let k := (n+1)/2
  have e : (C.image (List.take k)).card = C.card := by
    apply card_image_of_injOn
    exact fun x hx y hy eq => pal_half_eq (by unfold k; omega) (h x hx).1
      (h y hy).1 (h x hx).2 (h y hy).2 eq
  have sub : C.image (List.take k) ⊆ (univ : Finset (Fin k → Fin q)).image List.ofFn := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    have he : (w.take k).length = k := by
      rw [List.length_take,(h w hw).1,min_eq_left (by unfold k; omega)]
    generalize w.take k = l at *
    revert he
    generalize k = m
    intro he
    subst m
    exact mem_image.mpr ⟨l.get,mem_univ _,List.ofFn_get _⟩
  have b := card_le_card sub
  rwa [e,card_image_of_injective _ List.ofFn_injective,card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin] at b

theorem realizes_pal_bound {q : ℕ} {v : Spec} (h : realizes q true v) (i : ℕ) :
    (v.1 ++ v.2)[i]?.getD 0 ≤ q^((i+2)/2) := by
  obtain ⟨C,_,_,hp,hc⟩ := h
  rw [← hc]
  exact palindrome_count_bound (n := i+1) _ fun w hw =>
    ⟨(mem_filter.mp hw).2,hp rfl (mem_filter.mp hw).1⟩
end FixFree


end
