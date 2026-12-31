module

public import FixFree.PalFailure
public import FixFree.HalfKraftLayer

@[expose] public section


namespace FixFree
open Finset

lemma palPool_subset_pool {q T : ℕ} {C : Finset (List (Fin q))}
    (hp : Palindromic (fun w => w ∈ C)) : palPool C T ⊆ pool C T := by
  intro w hw
  obtain ⟨hl, pw, safe⟩ := in_palPool.mp hw
  refine mem_sdiff.mpr ⟨in_wordsAt.mpr hl, ?_⟩
  intro h
  obtain ⟨x, hx, hs⟩ := mem_biUnion.mp h
  apply safe x hx
  rcases mem_union.mp hs with left | right
  · obtain ⟨u, _, hu⟩ := mem_image.mp left
    exact ⟨u, hu⟩
  · obtain ⟨u, _, hu⟩ := mem_image.mp right
    exact (prefix_iff_suffix_of_palindrome (hp hx) pw).mpr ⟨u, hu⟩

/-- First failure forces a lower bound on the total number of words through T. -/
theorem pal_failure_words {q T k d D : ℕ} {ns : List ℕ} {C : Finset (List (Fin q))}
    (hq : 0 < q) (hD : 0 < D) (hc : LayerCode q ns C)
    (hp : Palindromic (fun w => w ∈ C)) (ht : T = ns.length + 1)
    (mass : D * scaledMass q (ns ++ [k]) + d * q^T ≤ D * q^T)
    (fail : ¬ realizes q true (ns, [k])) :
    d * q^((T+1)/2) < D * (k + C.card) := by
  have few : (palPool C T).card < k := by
    by_contra! enough
    obtain ⟨B, hb, hk⟩ := exists_subset_card_eq enough
    have sub : B ⊆ pool C (ns.length + 1) := by
      rw [← ht]
      exact hb.trans (palPool_subset_pool hp)
    have ext := layer_extend hc sub hk
    apply fail
    refine ⟨C ∪ B, ext.pos, ext.free, ?_, ext.counts⟩
    intro _ w hw
    rcases mem_union.mp hw with hx | hx
    · exact hp hx
    · exact (in_palPool.mp (hb hx)).2.1
  let h := (T+1)/2
  let r := q^(T-h)
  have hr : 0 < r := pow_pos hq _
  have scale : q^h * r = q^T := by
    unfold r
    rw [← pow_add, show h + (T-h) = T by unfold h; omega]
  -- At denominator q^T, short words cost their Kraft units.
  -- Each longer word blocks at most one palindrome, costing r units.
  have shadowBound : (∑ x ∈ C, q^(h-x.length)) * r ≤
      scaledMass q ns * q + C.card * r := by
    rw [← hc.units, sum_mul, sum_mul, ← smul_eq_mul C.card r,
      ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    by_cases short : x.length ≤ h
    · apply le_add_right
      unfold r
      rw [← pow_add, ← pow_succ, show h-x.length+(T-h) = ns.length-x.length+1 by
        have := hc.bound x hx; unfold h at *; omega]
    · rw [Nat.sub_eq_zero_of_le (by omega : h ≤ x.length), pow_zero, one_mul]
      exact Nat.le_add_left _ _
  have shortage : q^T < scaledMass q (ns ++ [k]) + (k + C.card) * r := by
    have count : q^h < k + ∑ x ∈ C, q^(h-x.length) :=
      lt_of_le_of_lt (palPool_size C T) (Nat.add_lt_add_right few _)
    have bound := Nat.mul_lt_mul_of_pos_right count hr
    rw [scale, add_mul] at bound
    rw [scaledMass_append, List.length_singleton, pow_one, add_mul]
    omega
  apply lt_of_mul_lt_mul_right _ hr.le
  rw [mul_assoc, scale, mul_assoc]
  have strict := Nat.mul_lt_mul_of_pos_left shortage hD
  rw [mul_add] at strict
  omega

end FixFree


end
