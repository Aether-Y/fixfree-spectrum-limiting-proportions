module

public import FixFree.Available
public import FixFree.HalfKraftLayer
public import FixFree.Ratios

@[expose] public section


namespace FixFree
open Finset

variable {q T l : ℕ}

def allowedEnd (S : Finset (List (Fin q))) (l : ℕ)
    (join : List (Fin q) → List (Fin q) → List (Fin q)) :=
  wordsAt q l \ S.biUnion (fun x => (wordsAt q (l-x.length)).image (join x))

lemma allowedEnd_card (S : Finset (List (Fin q))) (l : ℕ)
    (join : List (Fin q) → List (Fin q) → List (Fin q)) :
    q^l - (∑ x ∈ S, q^(l-x.length)) ≤ (allowedEnd S l join).card := by
  unfold allowedEnd
  refine le_trans ?_ (le_card_sdiff _ _)
  rw [wordsAt_card]
  exact Nat.sub_le_sub_left (card_biUnion_le.trans (sum_le_sum fun x _ =>
    card_image_le.trans (wordsAt_card q (l-x.length)).le)) _

/-- The two length-l ends occupy disjoint positions. No freeness is needed
for the union bounds within each end or for the remaining long shadows. -/
theorem ordinary_pool_bound (C : Finset (List (Fin q))) (hl : 2*l ≤ T) :
    q^(T-2*l) * (q^l - (∑ x ∈ C with x.length ≤ l, q^(l-x.length)))^2 ≤
      (pool C T).card + 2*(∑ x ∈ C with l < x.length, q^(T-x.length)) := by
  let S := C.filter (fun x => x.length ≤ l)
  let L := C.filter (fun x => l < x.length)
  let A := allowedEnd S l (fun x u => x ++ u)
  let B := allowedEnd S l (fun x u => u ++ x)
  let M := wordsAt q (T-2*l)
  have lenA {a} (ha : a ∈ A) := in_wordsAt.mp (mem_sdiff.mp ha).1
  have lenB {b} (hb : b ∈ B) := in_wordsAt.mp (mem_sdiff.mp hb).1
  have lenM {m} (hm : m ∈ M) := in_wordsAt.mp hm
  have blocks : (M ×ˢ (A ×ˢ B)).card ≤ (pool C T ∪ L.biUnion (shadow T)).card := by
    apply card_le_card_of_injOn (fun p => p.2.1 ++ (p.1 ++ p.2.2))
    · rintro ⟨m,a,b⟩ hp
      obtain ⟨hm,hab⟩ := mem_product.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      by_cases bad : a ++ (m ++ b) ∈ L.biUnion (shadow T)
      · exact mem_union_right _ bad
      refine mem_union_left _ (mem_sdiff.mpr ⟨in_wordsAt.mpr ?_, ?_⟩)
      · change (a ++ (m ++ b)).length = T
        rw [List.length_append,List.length_append,lenA ha,lenB hb,lenM hm]
        omega
      intro h
      obtain ⟨x,hx,hban⟩ := mem_biUnion.mp h
      by_cases hs : x.length ≤ l
      · have hxS : x ∈ S := mem_filter.mpr ⟨hx,hs⟩
        rcases mem_union.mp hban with hp|hp
        · obtain ⟨u,_,hu⟩ := mem_image.mp hp
          obtain ⟨v,hv⟩ := List.prefix_of_prefix_length_le
            (show x <+: a ++ (m ++ b) from ⟨u,hu⟩) (List.prefix_append _ _)
            (hs.trans (lenA ha).ge)
          have hvlen := lenA ha
          rw [← hv,List.length_append] at hvlen
          exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr
            ⟨x,hxS,mem_image.mpr ⟨v,in_wordsAt.mpr (by omega),hv⟩⟩)
        · obtain ⟨u,_,hu⟩ := mem_image.mp hp
          obtain ⟨v,hv⟩ := List.suffix_of_suffix_length_le
            (show x <:+ a ++ (m ++ b) from ⟨u,hu⟩)
            (show b <:+ a ++ (m ++ b) from ⟨a ++ m,List.append_assoc ..⟩)
            (hs.trans (lenB hb).ge)
          have hvlen := lenB hb
          rw [← hv,List.length_append] at hvlen
          exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr
            ⟨x,hxS,mem_image.mpr ⟨v,in_wordsAt.mpr (by omega),hv⟩⟩)
      · exact bad (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,lt_of_not_ge hs⟩,hban⟩)
    · rintro ⟨m,a,b⟩ hp ⟨n,c,d⟩ hr he
      obtain ⟨hm,hab⟩ := mem_product.mp hp
      obtain ⟨hn,hcd⟩ := mem_product.mp hr
      obtain ⟨rfl,h⟩ := List.append_inj
        (show a ++ (m ++ b) = c ++ (n ++ d) from he)
        ((lenA (mem_product.mp hab).1).trans (lenA (mem_product.mp hcd).1).symm)
      obtain ⟨rfl,rfl⟩ := List.append_inj h ((lenM hm).trans (lenM hn).symm)
      rfl
  rw [card_product,card_product,show M.card = q^(T-2*l) from wordsAt_card ..] at blocks
  rw [sq]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (allowedEnd_card S l (fun x u => x ++ u))
    (allowedEnd_card S l (fun x u => u ++ x)))) (blocks.trans ((card_union_le _ _).trans ?_))
  rw [Finset.mul_sum]
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun x _ => shadow_card T x)) _

/-- If the next layer is impossible, every realization of the preceding
layers has strictly fewer than k available words. -/
theorem ordinary_failure_count {ns : List ℕ} {C : Finset (List (Fin q))} {k : ℕ}
    (hc : LayerCode q ns C) (ht : T = ns.length+1) (hl : 2*l ≤ T)
    (fail : ¬ realizes q false (ns,[k])) :
    q^(T-2*l) * (q^l - (∑ x ∈ C with x.length ≤ l, q^(l-x.length)))^2 <
      k + 2*(∑ x ∈ C with l < x.length, q^(T-x.length)) := by
  have small : (pool C T).card < k := by
    by_contra! h
    rw [ht] at h
    obtain ⟨D,hd,hk⟩ := exists_subset_card_eq h
    have ext := layer_extend hc hd hk
    exact fail ⟨_,ext.pos,ext.free,by simp,ext.counts⟩
  exact (ordinary_pool_bound C hl).trans_lt (Nat.add_lt_add_right small _)

/-- Ordinary first failure, with Kraft slack d/D. The sum counts the old
long words in units of q^(-T), and k is the new multiplicity. -/
theorem ordinary_failure_tail {ns : List ℕ} {C : Finset (List (Fin q))} {k d D : ℕ}
    (hq : 0 < q) (hD : 0 < D) (hc : LayerCode q ns C) (ht : T = ns.length+1)
    (mass : D * scaledMass q (ns ++ [k]) + d * q^T ≤ D * q^T)
    (fail : ¬ realizes q false (ns,[k])) :
    d^2 * q^T < 2 * D^2 * (k + ∑ x ∈ C with T/2 < x.length, q^(T-x.length)) := by
  let l := T/2
  have hl : 2*l ≤ T := by unfold l; omega
  let S := C.filter (fun x => x.length ≤ l)
  let s := ∑ x ∈ S, q^(l-x.length)
  let b := ∑ x ∈ C with l < x.length, q^(T-x.length)
  have short : s * q^(T-l) ≤ scaledMass q (ns ++ [k]) := by
    calc
      _ = ∑ x ∈ S, q^(T-x.length) := by
        unfold s
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro x hx
        have hx' : x.length ≤ l := (mem_filter.mp hx).2
        rw [← pow_add,show l-x.length+(T-l) = T-x.length by omega]
      _ ≤ ∑ x ∈ C, q^(T-x.length) :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ = scaledMass q ns * q := by
        rw [← hc.units,Finset.sum_mul]
        apply sum_congr rfl
        intro x hx
        have := hc.bound x hx
        rw [show T-x.length = ns.length-x.length+1 by omega,pow_succ]
      _ ≤ _ := by simp [scaledMass_append,scaledMass]
  have slack : d*q^l ≤ D*(q^l-s) := by
    have hh : D*s + d*q^l ≤ D*q^l := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (T-l))
      rw [add_mul,mul_assoc,mul_assoc d,mul_assoc D (q^l),← pow_add,
        show l+(T-l) = T by omega]
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left D short) _).trans mass
    rw [Nat.mul_sub]
    omega
  have count : q^(T-2*l)*(q^l-s)^2 < k+2*b := ordinary_failure_count hc ht hl fail
  change d^2 * q^T < 2 * D^2 * (k+b)
  calc
    _ = q^(T-2*l)*(d*q^l)^2 := by
      rw [mul_pow,← pow_mul,← mul_assoc,mul_comm _ (d^2),mul_assoc,← pow_add,
        show T-2*l+l*2 = T by omega]
    _ ≤ q^(T-2*l)*(D*(q^l-s))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left slack _)
    _ = D^2 * (q^(T-2*l)*(q^l-s)^2) := by rw [mul_pow]; ring
    _ < D^2 * (k+2*b) := Nat.mul_lt_mul_of_pos_left count (pow_pos hD _)
    _ ≤ _ := by rw [mul_comm 2 (D^2),mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)

end FixFree


end
