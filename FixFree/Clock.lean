module

public import FixFree.Budget

@[expose] public section

namespace FixFree
open Filter Topology
variable {q a : ℕ} {r θ f p : ℝ}

theorem choose_rate (q : ℕ) (h : r < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ r < θ^(q-1) := by
  have ht : Tendsto (fun x : ℝ => x^(q-1)) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) from
      tendsto_id.mono_left nhdsWithin_le_nhds).pow (q-1))
  have hl : ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1 := self_mem_nhdsWithin
  have hp : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x :=
    (show ∀ᶠ x : ℝ in 𝓝 1, 0 < x from lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  exact (hp.and (hl.and (ht.eventually (lt_mem_nhds h)))).exists
theorem budget_large (hq : 2 ≤ q) : Tendsto (budget q a) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (a+n*(q-1))] with m hm
  rw [budget,Nat.le_div_iff_mul_le (by omega)]
  omega

lemma ExpApprox.clock {x : ℕ → ℝ} (hx : ExpApprox x f r)
    (hq : 2 ≤ q) (hr : 0 ≤ r) (ht : 0 < θ) (hu : θ < 1) (hv : r < θ^(q-1)) :
    ExpApprox (fun m => x (budget q a m)) f θ := by
  obtain ⟨C,hC,h⟩ := hx
  refine ⟨C/θ^(a+q),by positivity,?_⟩
  filter_upwards [(budget_large hq).eventually h] with m hm
  refine hm.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hv.le _) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_of_le_one ht.le hu.le
  have h1 := Nat.mod_add_div (m-a) (q-1)
  have h2 := Nat.mod_lt (m-a) (show 0 < q-1 by omega)
  unfold budget; omega

theorem Rates.clock {D F P : ℕ → ℝ} (h : Rates D F P f p r)
    (hq : 2 ≤ q) (hr : 0 ≤ r) (ht : 0 < θ) (hu : θ < 1) (hv : r < θ^(q-1)) :
    Rates (D ∘ budget q a) (F ∘ budget q a) (P ∘ budget q a) f p θ :=
  ⟨(budget_large hq).eventually h.1, h.2.1.clock hq hr ht hu hv,
    h.2.2.1.clock hq hr ht hu hv, h.2.2.2.clock hq hr ht hu hv⟩

end FixFree




end
