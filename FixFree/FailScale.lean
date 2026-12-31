module

public import FixFree.OrdinaryFailure
public import FixFree.PalTail
public import FixFree.LayerRecover

@[expose] public section


namespace FixFree
open Finset
variable {q T k D d : ℕ} {ns : List ℕ} {pal : Bool}

theorem failed_size (hq : 2 ≤ q) (hD : 0 < D) (hd : 0 < d)
    (ht : T = ns.length+1)
    (mass : D * scaledMass q (ns ++ [k]) + d*q^T ≤ D*q^T)
    (ok : realizes q pal (ns,[])) (fail : ¬ realizes q pal (ns,[k])) :
    2^(T/2) ≤ 2*D^2*(ns.sum+k) := by
  obtain ⟨C,hc,hp,he⟩ := layer_of_realizes ok
  rw [List.append_nil] at hc he
  have hq0 : 0 < q := by omega
  have hpow := Nat.pow_le_pow_left hq (T/2)
  cases pal with
  | true =>
    have hh := pal_failure_words hq0 hD hc (hp rfl) ht mass fail
    rw [he,Nat.add_comm k] at hh
    refine hpow.trans ((Nat.pow_le_pow_right hq0 (show T/2 ≤ (T+1)/2 by omega)).trans ?_)
    exact (Nat.le_mul_of_pos_left _ hd).trans (hh.le.trans (Nat.mul_le_mul_right _ (by nlinarith)))
  | false =>
    have hh := ordinary_failure_tail hq0 hD hc ht mass fail
    let S := C.filter (fun x => T/2 < x.length)
    have b : (∑ x ∈ S, q^(T-x.length)) ≤ ns.sum * q^(T-T/2) := by
      calc
        _ ≤ ∑ _x ∈ S, q^(T-T/2) := sum_le_sum fun x hx =>
          Nat.pow_le_pow_right hq0 (Nat.sub_le_sub_left (mem_filter.mp hx).2.le T)
        _ = S.card * q^(T-T/2) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans he.le)
    apply hpow.trans
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hq0 (T-T/2))
    rw [←pow_add,Nat.add_sub_of_le (by omega),Nat.mul_assoc (2*D^2),add_mul]
    have h1 := Nat.le_mul_of_pos_left (q^T) (pow_pos hd 2)
    have h2 := Nat.le_mul_of_pos_right k (pow_pos hq0 (T-T/2))
    exact h1.trans (hh.le.trans (Nat.mul_le_mul_left _ (by unfold S at b; omega)))
end FixFree


end
