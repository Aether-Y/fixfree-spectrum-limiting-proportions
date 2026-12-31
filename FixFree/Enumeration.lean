module

public import FixFree.Normalized
public import FixFree.Root
public import FixFree.Stable
public import FixFree.Combine
public import FixFree.RenewalLimit

@[expose] public section


namespace FixFree
open ReturnPaths Finset Filter

theorem path_asymptotic {q : ℕ} (hq : 2 ≤ q) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < r ∧ r < 1 ∧ ∃ g : ℕ → ℝ, g 0 = 0 ∧
      (∀ t, 0 < t → 0 < g t) ∧
      ∀ t, ExpApprox (fun n => ρ^n * (B q t n : ℝ)) (g t) r := by
  obtain ⟨ρ,b,hp,hb,hu,hs,hl⟩ := exists_return_root hq
  have he : 1 < b/ρ := (one_lt_div hp).mpr hb
  have hm : Summable (fun i => law q ρ i * (b/ρ)^i) := by
    apply (R_majorant q (hp.trans hb) hu hs).1.congr
    intro i
    rw [law,mul_assoc,←mul_pow,mul_div_cancel₀ _ hp.ne']
  obtain ⟨c,d,hd,hd',hc⟩ := renewal_limit (law_nonneg q hp) (by simp [law])
    (law_odd hq hp) hl he hm (green_renewal hq ρ)
  have hpos := green_limit_pos hq hp hl hd hd' hc
  have hl' : 1 / (b/ρ) < 1 := (div_lt_one (zero_lt_one.trans he)).mpr he
  obtain ⟨r,hr,hr'⟩ := exists_between
    (max_lt (hb.trans hu) (max_lt hd' hl'))
  obtain ⟨hpr,ht⟩ := max_lt_iff.mp hr
  let g (t : ℕ) := if t = 0 then 0 else (∑' i, arrival q t ρ i)*c
  refine ⟨ρ,r,hp,hpr,hr',g,by simp [g],?_,?_⟩
  · intro t h
    rw [show g t = _ from if_neg h.ne']
    apply mul_pos _ hpos
    have sp : Summable (arrival q t ρ) := by
      have ha := arrival_moment q h hp hb hu hs
      apply Summable.of_nonneg_of_le _ _ ha
      · intro i; unfold arrival; positivity
      · intro i; exact (le_abs_self _).trans (le_mul_of_one_le_right
          (abs_nonneg _) (one_le_pow₀ he.le))
    have hx : [t] ∈ blocks q t t := by
      simp [blocks,mem_paths,ResidualPath,startState,h]
    have ha : 0 < A q t t := card_pos.mpr ⟨_,hx⟩
    exact sp.tsum_pos (fun i => by unfold arrival; positivity) t (by unfold arrival; positivity)
  · intro t
    by_cases hz : t = 0
    · subst t; simpa [g] using zero_state q ρ r
    have h := Nat.pos_of_ne_zero hz
    have ha := hc.conv_left hd hd' he (arrival_moment q h hp hb hu hs) ht hr'
    have eq : (fun n => ρ^n * (B q t n : ℝ)) = conv (arrival q t ρ) (green q ρ) := by
      funext n
      rw [mul_comm,green_identity hq h]
    rw [eq]
    simpa only [g,if_neg hz] using ha

theorem unrestricted_asymptotic {q : ℕ} (hq : 2 ≤ q) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < r ∧ r < 1 ∧
      ∀ a s : ℕ, 0 < a → ∃ c : ℝ, 0 < c ∧ leading q a s anySpec ρ r c := by
  obtain ⟨ρ,r,hp,hpr,hr,g,hz,hg,h⟩ := path_asymptotic hq
  refine ⟨ρ,r,hp,hpr,hr,?_⟩
  intro a s ha
  refine ⟨_,?_,denominator_of_paths hq hp (hp.trans hpr) h⟩
  have hn (t : ℕ) : 0 ≤ g t := by
    cases t with
    | zero => exact hz.ge
    | succ n => exact (hg _ (by omega)).le
  have he : scaledMass q (List.replicate s 0) = 0 := by
    induction s with
    | zero => rfl
    | succ s ih => simp [List.replicate_succ,scaledMass,ih]
  apply Finset.sum_pos' (fun ν _ => div_nonneg (hn _) (by positivity))
  refine ⟨List.replicate s 0,(mem_heads hq).mpr (by simp [he]),?_⟩
  exact div_pos (hg _ (by rw [he];omega)) (by positivity)

end FixFree



end
