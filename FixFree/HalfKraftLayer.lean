module

public import FixFree.Available

@[expose] public section

namespace FixFree
open Finset
variable {q : ℕ}

structure LayerCode (q : ℕ) (ns : List ℕ) (C : Finset (List (Fin q))) : Prop where
  pos : [] ∉ C
  free : FixFree (fun x => x ∈ C)
  bound : ∀ x ∈ C, x.length ≤ ns.length
  counts : ∀ i : ℕ, (C.filter (fun w => w.length = i+1)).card = ns[i]?.getD 0
  units : (∑ x ∈ C, q^(ns.length-x.length)) = scaledMass q ns

lemma layer_extend {ns : List ℕ} {C D : Finset (List (Fin q))} {k : ℕ}
    (h : LayerCode q ns C) (hd : D ⊆ pool C (ns.length+1)) (hk : D.card = k) :
    LayerCode q (ns ++ [k]) (C ∪ D) := by
  have len (x) (hx : x ∈ D) := in_wordsAt.mp (mem_sdiff.mp (hd hx)).1
  have dis : Disjoint C D := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have := h.bound x hx
    have := len x hy
    omega
  constructor
  · intro he
    rcases mem_union.mp he with hl|hl
    · exact h.pos hl
    · simpa using len _ hl
  · exact extend_safe h.free (fun x hx => Nat.lt_succ_of_le (h.bound x hx)) hd
  · intro x hx
    rw [List.length_append,List.length_singleton]
    rcases mem_union.mp hx with hx|hx
    · exact (h.bound x hx).trans (Nat.le_succ _)
    · exact (len x hx).le
  · intro i
    rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),h.counts]
    by_cases he : i = ns.length
    · subst i
      rw [filter_true_of_mem len,hk,List.getElem?_eq_none le_rfl,List.getElem?_append_right le_rfl]
      simp
    have hd0 : (D.filter (fun w => w.length = i+1)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact he (Nat.succ.inj (b.symm.trans (len x a)))
    rw [hd0, Nat.add_zero]
    by_cases hl : i < ns.length
    · rw [List.getElem?_append_left hl]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · rw [List.length_append,List.length_singleton,sum_union dis,scaledMass_append]
    have h1 : (∑ x ∈ C, q^(ns.length+1-x.length)) = scaledMass q ns * q := by
      rw [← h.units,Finset.sum_mul]
      apply sum_congr rfl
      intro x hx
      have := h.bound x hx
      rw [show ns.length+1-x.length = ns.length-x.length+1 by omega,pow_succ]
    have h2 : (∑ x ∈ D, q^(ns.length+1-x.length)) = k := by
      calc
        _ = ∑ _x ∈ D, (1 : ℕ) := sum_congr rfl fun x hx => by simp [len x hx]
        _ = _ := by simp [hk]
    simp [h1,h2,scaledMass]

theorem half_layer (hq : 0 < q) (ns : List ℕ)
    (half : 2 * scaledMass q ns ≤ q^ns.length) :
    ∃ C, LayerCode q ns C := by
  induction ns using List.reverseRecOn with
  | nil =>
    refine ⟨∅, by simp, ?_, by simp, by simp, by simp [scaledMass]⟩
    constructor <;> intro x y hx <;> simp at hx
  | append_singleton ns k ih =>
    simp only [List.length_append,List.length_singleton,scaledMass_append,
      scaledMass,List.length_nil,pow_zero,mul_one,add_zero,pow_one] at half
    have hl : 2 * scaledMass q ns ≤ q^ns.length := by
      apply Nat.le_of_mul_le_mul_right _ hq
      rw [Nat.mul_assoc,←pow_succ]
      omega
    obtain ⟨C,h⟩ := ih hl
    have h1 : (∑ x ∈ C, q^(ns.length+1-x.length)) = scaledMass q ns * q := by
      rw [← h.units,Finset.sum_mul]
      apply sum_congr rfl
      intro x hx
      have := h.bound x hx
      rw [show ns.length+1-x.length = ns.length-x.length+1 by omega,pow_succ]
    have hp := pool_size C (ns.length+1)
    rw [h1] at hp
    obtain ⟨D,hd,hk⟩ := exists_subset_card_eq (show k ≤ (pool C (ns.length+1)).card by omega)
    exact ⟨_,layer_extend h hd hk⟩

theorem half_realizes {v : Spec} (hq : 2 ≤ q)
    (h : 2*scaledMass q (v.1 ++ v.2) ≤ q^(v.1 ++ v.2).length) :
    realizes q false v := by
  obtain ⟨C,hc⟩ := half_layer (by omega) _ h
  exact ⟨C,hc.pos,hc.free,by simp,hc.counts⟩

theorem half_admissible {v : Spec} {a s : ℕ} (hq : 2 ≤ q) (h : admissible q a s v)
    (ha : 2*a ≤ q^s) : realizes q false v := by
  apply half_realizes hq
  rw [h.2.2,List.length_append,h.1,pow_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ ha
end FixFree


end
