module

public import FixFree.KeyCount
public import FixFree.KeyDepth
public import FixFree.FailScale

@[expose] public section

namespace FixFree.ReturnPaths
open Finset
open scoped Classical
variable {q a s k v u : ℕ} {ν xs p : List ℕ} {pal : Bool}

lemma prefix_scaled {ns rest : List ℕ} (hq : 2 ≤ q) (hs : a < q^s)
    (he : scaledMass q (ns ++ rest) * q^s = a * q^(ns ++ rest).length) :
    q^s * scaledMass q ns + (q^s-a)*q^ns.length ≤ q^s*q^ns.length := by
  rw [scaledMass_append,List.length_append,pow_add q ns.length,add_mul] at he
  have h : q^s * scaledMass q ns ≤ a*q^ns.length := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < q by omega) rest.length)
    rw [mul_comm (q^s),mul_assoc, mul_comm (q^s),mul_assoc a,← mul_assoc (scaledMass q ns)]
    omega
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (q^ns.length) hs.le
  omega

theorem key_mass (hq : 2 ≤ q) (hs : a < q^s) (hν : ν ∈ heads q a s)
    (ha : (p,u) ∈ badKeys q (a-scaledMass q ν) pal ν k v) :
    2^(k/2) ≤ 2*(q^s)^2*(a+q*(v+q*v)) := by
  obtain ⟨hu,hl,hv,hb⟩ := mem_badKeys.mp ha
  obtain ⟨hx,hf⟩ := mem_filter.mp hb
  obtain ⟨hpath,hstart,hw⟩ := mem_paths.mp hx
  obtain ⟨hns,hma⟩ := (mem_heads hq).mp hν
  let xs := pathCounts q (p ++ badStub u)
  have hh : scaledMass q ν + startState (p ++ badStub u) = a := by omega
  have hspec := (hpath.toSpectrum hq hh).1
  have full : scaledMass q (ν ++ xs)*q^s = a*q^(ν ++ xs).length := by
    rw [List.length_append,hns,add_comm s,pow_add,←mul_assoc]
    exact congrArg (· * q^s) hspec.2
  have bound : (ν ++ xs).sum ≤ a+q*(v+q*v) := by
    have he := hpath.total_budget hq hh
    rw [hw] at he
    have hm := Nat.mul_le_mul (Nat.sub_le q 1) (Nat.add_le_add_left hu v)
    unfold xs
    omega
  have hk : 0 < k := by
    by_contra! h
    have e : k = 0 := by omega
    rw [e] at hf
    exact hf.2 hf.1
  let j := k-1
  have ej : k = j+1 := by unfold j; omega
  have hj : j < xs.length := by
    unfold xs; rw [pathCounts_length,List.length_append];omega
  let ns := ν ++ xs.take j
  let z := xs[j]
  have cut : ν ++ xs.take k = ns ++ [z] := by
    rw [ej,List.take_add_one,List.getElem?_eq_getElem hj,← List.append_assoc]; rfl
  have recov : (ns ++ [z]) ++ xs.drop k = ν ++ xs := by
    rw [←cut,List.append_assoc,List.take_append_drop]
  have ok : realizes q pal (ns,[]) := by
    have h := (prefixPassesQ_realizes_iff _ _ _ _ _).mp hf.1
    exact h.of_prefix (by simp [ns,j,xs])
  have fail : ¬realizes q pal (ns,[z]) := by
    intro h
    apply hf.2
    apply (prefixPassesQ_realizes_iff _ _ _ _ _).mpr
    exact h.of_prefix (by change (ν ++ xs.take k) <+: (ns ++ [z]); rw [cut])
  have hm := prefix_scaled (ns:=ns ++ [z]) (rest:=xs.drop k) hq hs (by rw [recov];exact full)
  have h := failed_size hq (pow_pos (by omega : 0 < q) s) (Nat.sub_pos_of_lt hs)
    (T:=(ns ++ [z]).length) (by simp) hm ok fail
  have hs1 : k ≤ (ns ++ [z]).length := by
    simp [ns,List.length_take,min_eq_left hj.le];omega
  rw [←recov,List.sum_append,List.sum_append,List.sum_singleton] at bound
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_div_right hs1)).trans
    (h.trans (Nat.mul_le_mul_left _ (by omega)))

theorem key_summable {ρ r : ℝ} (hq : 2 ≤ q) (hs : a < q^s) (hν : ν ∈ heads q a s)
    (hp : 0 < ρ) (hr : ρ < r) (pal : Bool) :
    Summable (fun v => ((badAll q (a-scaledMass q ν) pal ν v).card : ℝ)*(ρ/r)^v) := by
  obtain ⟨L,hL⟩ := key_depth hq a s
  exact summable_sparse_counts (C:=q+L+2) (fun v => badAll_card_sparse
    (L:=L) fun k _ _ h => hL v k (key_mass hq hs hν h)) hp hr
end FixFree.ReturnPaths




end
