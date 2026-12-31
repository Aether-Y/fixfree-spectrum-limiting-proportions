module

public import FixFree.CoreSpec
public import FixFree.Core
public import FixFree.Truncate

@[expose] public section

namespace FixFree
open Finset ReturnPaths
variable {q a s k n : ℕ} {xs : List ℕ}

lemma core_realizes (hq : 2 ≤ q) (hk : k ≤ q^(2*(s+2)+1)-2*q^(2*(s+2)+1-(s+2)))
    (hp : ResidualPath q xs) (ht : startState xs = 1) :
    realizes q false (coreSpec s k (pathCounts q xs)) := by
  let u : List (Fin q) := List.replicate (s+2) ⟨0,by omega⟩
  obtain ⟨C,h⟩ := exists_core (u:=u) List.length_replicate hk
  obtain ⟨U,h0,hf,_,hc⟩ := inside_half hq hp ht
  have h1 (x) (hx : x ∈ U) : x.length ≠ 1 := by
    intro he
    have e : (U.filter (fun w => w.length = 1)).card = 0 := hc 0
    exact (notMem_empty x) (card_eq_zero.mp e ▸
      (mem_filter.mpr ⟨hx,he⟩ : x ∈ U.filter (fun w => w.length = 1)))
  refine ⟨C ∪ U.image (wrap u),?_,h.union_fixFree hf h0 h1,by simp,?_⟩
  · intro he
    rcases mem_union.mp he with hx|hx
    · simpa using (h.safe _ hx).1
    · obtain ⟨x,_,e⟩ := mem_image.mp hx
      have he := congrArg List.length e
      simp [h.marker] at he
  · intro i
    rw [h.multiplicity h0 h1,core_list]
    by_cases hi : i < 2*(s+2)
    · rw [List.getElem?_append_left (by simpa using hi),List.getElem?_replicate,
        if_pos hi,if_neg (by omega),show i+1-2*(s+2) = 0 by omega]
      have e : U.filter (fun w => w.length = 0) = ∅ := by
        ext w
        simp only [mem_filter,notMem_empty,iff_false,List.length_eq_zero_iff]
        rintro ⟨hw,rfl⟩
        exact h0 hw
      rw [e]; rfl
    rw [List.getElem?_append_right (by simp;omega),List.length_replicate]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    rw [show 2*(s+2)+j+1-2*(s+2) = j+1 by omega,hc,Nat.add_sub_cancel_left]
    cases j with
    | zero => simp
    | succ j => rw [if_neg (by omega)];simp

theorem gap_injection (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s) :
    ∃ k : ℕ, k+1 = a*q^(s+5) ∧ ∀ n, (B q 1 n : ℝ) +
      exactCount q a s (realizes q true) (k+1+(q-1)*n) ≤
      exactCount q a s (realizes q false) (k+1+(q-1)*n) := by
  obtain ⟨k,hk,hk',hb⟩ := core_params hq ha hs
  refine ⟨k,hk,fun n => ?_⟩
  let m := k+1+(q-1)*n
  let S := exactSet q a s (realizes q false) m
  let P := exactSet q a s (realizes q true) m
  let f := fun xs => coreSpec s k (pathCounts q xs)
  have sub : P ⊆ S := by
    intro v hv
    obtain ⟨h,e,p⟩ := (mem_exact hq).mp hv
    exact (mem_exact hq).mpr ⟨h,e,p.pal_to_ff⟩
  have incl : (paths q 1 n).image f ⊆ S \ P := by
    intro v hv
    obtain ⟨xs,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨hp,ht,hn⟩ := mem_paths.mp hx
    refine mem_sdiff.mpr ⟨(mem_exact hq).mpr
      ⟨core_admissible hq hk hk' hp ht,?_,core_realizes hq hb hp ht⟩,
      fun h => core_not_pal hk' _ ((mem_exact hq).mp h).2.2⟩
    simp [size,f,core_list,List.sum_append,List.sum_replicate,hp.weight_budget hq,ht,hn,m,
      Nat.add_assoc]
  have inj : Set.InjOn f ↑(paths q 1 n) := by
    intro x hx y hy e
    have e' := congrArg Prod.snd e
    simp only [f,coreSpec,List.append_cancel_left_eq,List.cons.injEq,true_and] at e'
    obtain ⟨px,tx,_⟩ := mem_paths.mp hx
    obtain ⟨py,ty,_⟩ := mem_paths.mp hy
    have ex := (recoverCounts hq px).2.2
    rw [tx,←ty,e',(recoverCounts hq py).2.2] at ex
    exact ex.symm
  have e := card_le_card incl
  rw [card_image_of_injOn inj,card_sdiff_of_subset sub] at e
  have l := card_le_card sub
  change ((paths q 1 n).card : ℝ) + P.card ≤ S.card
  exact_mod_cast (show (paths q 1 n).card + P.card ≤ S.card by omega)
end FixFree



end
