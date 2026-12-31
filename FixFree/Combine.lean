module

public import FixFree.Fibers

@[expose] public section

namespace FixFree
open Filter Finset ReturnPaths
variable {ρ c r : ℝ} {q a s : ℕ}

theorem ExpApprox.shift {x : ℕ → ℝ} (h : ExpApprox (fun n => ρ^n * x n) c r)
    (hρ : 0 < ρ) (hr : 0 < r) (w : ℕ) :
    ExpApprox (fun n => ρ^n * x (n+w)) (c/ρ^w) r := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C*r^w/ρ^w,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat w).eventually h] with n hn
  rw [show ρ^n*x (n+w)-c/ρ^w = (ρ^(n+w)*x (n+w)-c)/ρ^w by
    rw [pow_add]; field_simp, abs_div,abs_of_pos (pow_pos hρ _)]
  rw [pow_add r] at hn
  refine (div_le_div_of_nonneg_right hn (by positivity : 0 ≤ ρ^w)).trans_eq ?_
  ring

theorem ExpApprox.sum {ι : Type} (S : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ S, ExpApprox (f i) (g i) r) :
    ExpApprox (fun n => ∑ i ∈ S, f i n) (∑ i ∈ S, g i) r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,Eventually.of_forall fun n => by simp⟩
  | @insert i S hi ih =>
    obtain ⟨C,hC,hc⟩ := h i (mem_insert_self _ _)
    obtain ⟨D,hD,hd⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    refine ⟨C+D,by positivity,?_⟩
    filter_upwards [hc,hd] with n hx hy
    rw [sum_insert hi,sum_insert hi,add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem leading_of_fibers {b : Spec → Prop} {g : List ℕ → ℝ}
    (hq : 2 ≤ q)
    (h : ∀ ν ∈ heads q a s, ExpApprox
      (fun n => ρ^n * ((fiber q a n b ν).card : ℝ)) (g ν) r) :
    leading q a s b ρ r (∑ ν ∈ heads q a s, g ν) := by
  unfold leading
  simp only [fiber_card hq, Finset.mul_sum]
  exact ExpApprox.sum _ h

theorem denominator_of_paths {g : ℕ → ℝ}
    (hq : 2 ≤ q) (hρ : 0 < ρ) (hr : 0 < r)
    (h : ∀ t, ExpApprox (fun n => ρ^n * (B q t n : ℝ)) (g t) r) :
    leading q a s anySpec ρ r
      (∑ ν ∈ heads q a s, g (a-scaledMass q ν) / ρ^initialWeight q ν) := by
  unfold leading
  simp only [unrestricted_card hq, Finset.mul_sum]
  exact ExpApprox.sum _ fun ν _ => (h _).shift hρ hr _

theorem zero_state (q : ℕ) (ρ : ℝ) (r : ℝ) :
    ExpApprox (fun n => ρ^n * (B q 0 n : ℝ)) 0 r := by
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [B,paths]
  simp [hn.ne']

end FixFree



end
