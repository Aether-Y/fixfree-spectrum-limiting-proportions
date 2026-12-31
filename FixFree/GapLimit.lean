module

public import FixFree.GapInjection
public import FixFree.UniformError

@[expose] public section

namespace FixFree
open Filter Topology ReturnPaths
variable {q a s : ℕ} {ρ r x y z : ℝ}

lemma power_increment (hq : 2 ≤ q) (a n : ℕ) : ∃ w, a*q^n = a+(q-1)*w := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+a*q^n,?_⟩
    rw [pow_succ,← mul_assoc,Nat.mul_add, Nat.sub_one_mul q (a*q^n), Nat.mul_comm q (a*q^n)]
    have h := Nat.mul_le_mul_left (a*q^n) (show 1 ≤ q by omega)
    rw [Nat.mul_one] at h
    omega

theorem strict_gap (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (hp : 0 < ρ) (hz : 0 < z)
    (hB : Tendsto (fun n => ρ^n * (B q 1 n : ℝ)) atTop (𝓝 z))
    (hF : Tendsto (fun n => ρ^n * exactCount q a s (realizes q false) (grid q a n)) atTop (𝓝 x))
    (hP : Tendsto (fun n => ρ^n * exactCount q a s (realizes q true) (grid q a n)) atTop (𝓝 y)) :
    y < x := by
  obtain ⟨k,hk,h⟩ := gap_injection hq ha hs
  obtain ⟨w,hw⟩ := power_increment hq a (s+5)
  have l := (hB.const_mul (ρ^w)).add (hP.comp (tendsto_add_atTop_nat w))
  have u := hF.comp (tendsto_add_atTop_nat w)
  have bound : ρ^w*z+y ≤ x := by
    apply le_of_tendsto_of_tendsto l u
    refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply]
    have e : grid q a (n+w) = k+1+(q-1)*n := by rw [grid,Nat.mul_add];omega
    rw [e,add_comm n w,pow_add,←mul_assoc,←mul_add]
    exact mul_le_mul_of_nonneg_left (h n) (by positivity)
  exact (lt_add_of_pos_left _ (mul_pos (pow_pos hp _) hz)).trans_le bound

theorem concrete_ratios (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    (hp : 0 < ρ) (hr : ρ < r) (hu : r < 1)
    {θ c : ℝ} (ht : 0 < θ) (ht' : θ < 1) (hv : r < θ^(q-1))
    (hz : 0 < z) (hc : 0 < c)
    (hB : Tendsto (fun n => ρ^n * (B q 1 n : ℝ)) atTop (𝓝 z))
    (hD : leading q a s anySpec ρ r c)
    (hF : leading q a s (realizes q false) ρ r x)
    (hP : leading q a s (realizes q true) ρ r y) :
    0 ≤ y/c ∧ y/c < x/c ∧ x/c ≤ 1 ∧ spectrumRates q a s (x/c) (y/c) θ := by
  have hn := (hp.trans hr).le
  have f := ExpApprox.limit hF hn hu
  have p := ExpApprox.limit hP hn hu
  have gap := div_lt_div_of_pos_right (strict_gap hq ha hs hp hz hB f p) hc
  have hy : 0 ≤ y := ge_of_tendsto p (Eventually.of_forall fun n => by
    unfold exactCount; positivity)
  have hx : x ≤ c := by
    apply le_of_tendsto_of_tendsto f (ExpApprox.limit hD hn hu)
    refine Eventually.of_forall fun n => mul_le_mul_of_nonneg_left ?_ (pow_pos hp _).le
    unfold exactCount
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro v h
    obtain ⟨hh,he,_⟩ := (mem_exact hq).mp h
    exact (mem_exact hq).mpr ⟨hh,he,trivial⟩
  have b := div_nonneg hy hc.le
  exact ⟨b,gap,(div_le_one hc).mpr hx,spectrum_transfer hq hp hr hu ht ht' hv hc b gap hD
    (by rwa [mul_div_cancel₀ _ hc.ne']) (by rwa [mul_div_cancel₀ _ hc.ne'])⟩
end FixFree



end
