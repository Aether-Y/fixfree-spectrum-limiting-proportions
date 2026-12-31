module

public import FixFree.Clock

@[expose] public section


namespace FixFree
open Filter
noncomputable section
variable {q a s : ℕ} {ρ r θ c f p : ℝ} {D F P D' F' P' : ℕ → ℝ}

theorem Rates.congr (h : Rates D F P f p r) (eD : D =ᶠ[atTop] D')
    (eF : F =ᶠ[atTop] F') (eP : P =ᶠ[atTop] P') : Rates D' F' P' f p r := by
  have aux {x y z w : ℕ → ℝ} {a : ℝ} (h : ExpApprox (fun n => x n / y n) a r)
      (e : x =ᶠ[atTop] z) (e' : y =ᶠ[atTop] w) : ExpApprox (fun n => z n / w n) a r := by
    obtain ⟨C,hC,h⟩ := h
    refine ⟨C,hC,?_⟩
    filter_upwards [e,e',h] with n hx hy hn
    rwa [←hx,←hy]
  refine ⟨?_,aux h.2.1 eF eD,aux h.2.2.1 eP eD,aux h.2.2.2 eP eF⟩
  filter_upwards [eD,eF,h.1] with n hd hf hn
  rwa [←hd,←hf]

def anySpec (_ : Spec) := True
def previousExact (q a s : ℕ) (b : Spec → Prop) (m : ℕ) :=
  exactCount q a s b (grid q a (budget q a m))

lemma previousExact_grid (hq : 2 ≤ q) (b : Spec → Prop) (n : ℕ) :
    previousExact q a s b (grid q a n) = exactCount q a s b (grid q a n) := by
  have he : budget q a (grid q a n) = n := by
    rw [budget,grid,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]
  rw [previousExact,he]

def spectrumRates (q a s : ℕ) (f p θ : ℝ) :=
  Rates (cumulativeCount q a s anySpec) (cumulativeCount q a s (realizes q false))
    (cumulativeCount q a s (realizes q true)) f p θ ∧
  Rates (previousExact q a s anySpec) (previousExact q a s (realizes q false))
    (previousExact q a s (realizes q true)) f p θ

def leading (q a s : ℕ) (b : Spec → Prop) (ρ r c : ℝ) :=
  ExpApprox (fun n => ρ^n * exactCount q a s b (grid q a n)) c r

lemma leading.layer_estimate {b : Spec → Prop} (h : leading q a s b ρ r c) :
    ExpApprox (fun n => ρ^n * layer q a s b n) c r := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with n hn h
  rwa [layer,if_neg hn.ne']

theorem spectrum_transfer (hq : 2 ≤ q)
    (hρ : 0 < ρ) (hg : ρ < r) (hr : r < 1)
    (ht : 0 < θ) (hu : θ < 1) (hv : r < θ^(q-1))
    (hc : 0 < c) (hp : 0 ≤ p) (gap : p < f)
    (den : leading q a s anySpec ρ r c)
    (ff : leading q a s (realizes q false) ρ r (c*f))
    (pal : leading q a s (realizes q true) ρ r (c*p)) :
    spectrumRates q a s f p θ := by
  obtain ⟨ex,cu⟩ := exact_and_total hρ hg hr hc hp gap den.layer_estimate
    ff.layer_estimate pal.layer_estimate
  have cEq (b : Spec → Prop) :
      total (layer q a s b) ∘ budget q a =ᶠ[atTop] cumulativeCount q a s b := by
    filter_upwards [eventually_ge_atTop a] with m hm
    exact total_budget_count hq hm b
  have eEq (b : Spec → Prop) :
      layer q a s b ∘ budget q a =ᶠ[atTop] previousExact q a s b := by
    filter_upwards [(budget_large (a:=a) hq).eventually (eventually_gt_atTop 0)] with m hm
    rw [Function.comp_apply, layer, if_neg hm.ne', previousExact]
  exact ⟨(cu.clock hq (hρ.trans hg).le ht hu hv).congr (cEq _) (cEq _) (cEq _),
    (ex.clock hq (hρ.trans hg).le ht hu hv).congr (eEq _) (eEq _) (eEq _)⟩

end
end FixFree


end
