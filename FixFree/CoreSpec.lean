module

public import FixFree.PalindromeBound
public import FixFree.HalfDensity

@[expose] public section


namespace FixFree
open ReturnPaths Finset

def coreSpec (s k : ℕ) (ns : List ℕ) : Spec :=
  (List.replicate s 0,List.replicate (s+4) 0 ++ k :: ns)

variable {q a s k : ℕ} {xs : List ℕ}

theorem core_params (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s) :
    ∃ k : ℕ, k+1 = a*q^(s+5) ∧ q^(s+3) < k ∧
      k ≤ q^(2*(s+2)+1) - 2*q^(2*(s+2)+1-(s+2)) := by
  have h1 : 4*q^(s+3) ≤ q^(s+5) := by
    rw [show s+5 = 2+(s+3) by omega,pow_add q 2]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have h2 := Nat.mul_le_mul_right (q^(s+5)) hs
  rw [Nat.succ_mul,←pow_add] at h2
  have h3 := Nat.le_mul_of_pos_left (q^(s+5)) ha
  have h4 := Nat.pow_pos (n:=s+3) (show 0 < q by omega)
  rw [show 2*(s+2)+1-(s+2) = s+3 by omega, show 2*(s+2)+1 = s+(s+5) by omega]
  exact ⟨a*q^(s+5)-1,by omega,by omega,by omega⟩

theorem core_list (s k : ℕ) (ns : List ℕ) :
    (coreSpec s k ns).1 ++ (coreSpec s k ns).2 =
      List.replicate (2*(s+2)) 0 ++ k :: ns := by
  simp only [coreSpec,←List.append_assoc,←List.replicate_add,show s+(s+4) = 2*(s+2) by omega]

lemma scaled_zeros (q n : ℕ) : scaledMass q (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,scaledMass,ih]

lemma trimmed_pad (n : ℕ) {l : List ℕ} (hne : l ≠ []) (h : Trimmed l) :
    Trimmed (List.replicate n 0 ++ l) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ⟨Or.inr (by simp [hne]),ih⟩

theorem core_admissible (hq : 2 ≤ q) (hk : k+1 = a*q^(s+5))
    (hk' : q^(s+3) < k) (hp : ResidualPath q xs) (ht : startState xs = 1) :
    admissible q a s (coreSpec s k (pathCounts q xs)) := by
  obtain ⟨htr,hm,_⟩ := recoverCounts hq hp
  rw [ht,one_mul] at hm
  refine ⟨List.length_replicate,trimmed_pad (s+4) (List.cons_ne_nil _ _)
    (show Trimmed (k :: pathCounts q xs) from ⟨Or.inl (by omega),htr⟩),?_⟩
  rw [core_list,scaledMass_append,scaled_zeros,zero_mul,zero_add,scaledMass,hm,
    pathCounts_length,←Nat.succ_mul,Nat.succ_eq_add_one,hk,Nat.mul_assoc,←pow_add]
  simp [coreSpec,pathCounts_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem core_not_pal (hk' : q^(s+3) < k) (ns : List ℕ) :
    ¬realizes q true (coreSpec s k ns) := by
  intro h
  have h1 := realizes_pal_bound h (2*(s+2))
  rw [core_list,List.getElem?_append_right (by simp),
    List.length_replicate,Nat.sub_self, show (2*(s+2)+2)/2 = s+3 by omega] at h1
  exact hk'.not_ge h1

theorem inside_half (hq : 2 ≤ q) (hp : ResidualPath q xs) (ht : startState xs = 1) :
    realizes q false ([0],pathCounts q xs) := by
  apply half_admissible (a:=1) (s:=1) hq _ (by simp;omega)
  exact ⟨rfl,(hp.toSpectrum (ν:=[0]) (a:=1) hq (by simp [scaledMass,ht])).1⟩
end FixFree




end
