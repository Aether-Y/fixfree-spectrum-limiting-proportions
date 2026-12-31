module

public import FixFree.Certificate
public import FixFree.Blocks
public import FixFree.Tilt

@[expose] public section


namespace FixFree.ReturnPaths
open Filter Finset Topology

noncomputable section
def law (q : ℕ) (ρ : ℝ) (n : ℕ) := (R q n : ℝ)*ρ^n
def green (q : ℕ) (ρ : ℝ) (n : ℕ) := impulse n + (B q 1 n : ℝ)*ρ^n
def arrival (q t : ℕ) (ρ : ℝ) (n : ℕ) := (A q t n : ℝ)*ρ^n

variable {q t : ℕ} {ρ r c : ℝ}
theorem green_identity (hq : 2 ≤ q) (ht : 0 < t) (n : ℕ) :
    (B q t n : ℝ)*ρ^n = conv (arrival q t ρ) (green q ρ) n := by
  have h := renewal (q:=q) (by omega) ht n
  rw [h,Nat.cast_add,Nat.cast_sum,add_mul,Finset.sum_mul]
  unfold green
  rw [conv_add_right,conv_impulse]
  congr 1
  unfold conv
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [arrival,Nat.cast_mul]
  rw [show ρ^n = ρ^i * ρ^(n-i) by rw [←pow_add,Nat.add_sub_of_le hi']]
  ring

theorem green_renewal (hq : 2 ≤ q) (ρ : ℝ) (n : ℕ) :
    green q ρ n = impulse n + conv (law q ρ) (green q ρ) n := by
  exact congrArg (impulse n + ·) (green_identity hq Nat.one_pos n)

theorem law_nonneg (q : ℕ) (hp : 0 < ρ) (i : ℕ) : 0 ≤ law q ρ i := by
  unfold law; positivity

theorem law_odd (hq : 2 ≤ q) (hp : 0 < ρ) (j : ℕ) : 0 < law q ρ (2*j+1) := by
  rw [law,add_comm (2*j)]
  have := R_odd_pos hq j
  positivity

theorem arrival_moment (q : ℕ) (ht : 0 < t) (hp : 0 < ρ) (hr : ρ < r)
    (hu : r < 1) (hs : r^2/(1-r) < 1) :
    Summable (fun n => |arrival q t ρ n| * (r/ρ)^n) := by
  apply (A_majorant q ht (hp.trans hr) hu hs).1.congr
  intro i
  rw [arrival,abs_of_nonneg (by positivity),mul_assoc,←mul_pow,mul_div_cancel₀ _ hp.ne']

theorem divergent {L G : ℕ → ℝ} (hl : ∀ n, 0 ≤ L n) (hn : ∀ n, 0 ≤ G n)
    (hs : HasSum L 1) (eq : ∀ n, G n = impulse n + conv L G n) (sg : Summable G) : False := by
  have prod : Summable (fun p : ℕ × ℕ => L p.1 * G p.2) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (hl p.1) (hn p.2))).mpr
    refine ⟨fun i => sg.mul_left (L i), ?_⟩
    simpa only [tsum_mul_left] using hs.summable.mul_right (∑' i, G i)
  have cv := (summable_sum_mul_range_of_summable_mul prod).hasSum
  rw [← hs.summable.tsum_mul_tsum_eq_tsum_sum_range sg prod,hs.tsum_eq,one_mul] at cv
  have hi : HasSum impulse 1 := by
    change HasSum (fun i : ℕ => if i = 0 then (1 : ℝ) else 0) 1
    exact hasSum_ite_eq (0:ℕ) (1:ℝ)
  have hu := hi.add cv
  change HasSum (fun n => impulse n + conv L G n) (1 + ∑' i, G i) at hu
  rw [← show G = (fun n => impulse n + conv (L) (G) n)
      from funext eq] at hu
  linarith [hu.tsum_eq]


theorem green_limit_pos (hq : 2 ≤ q) (hp : 0 < ρ) (hs : HasSum (law q ρ) 1)
    (hr : 0 < r) (hu : r < 1) (h : ExpApprox (green q ρ) c r) : 0 < c := by
  have hn (i : ℕ) : 0 ≤ green q ρ i := by
    unfold green impulse; split <;> positivity
  have hc := ge_of_tendsto (h.limit hr.le hu) (Eventually.of_forall hn)
  by_contra bad
  obtain rfl := le_antisymm (le_of_not_gt bad) hc
  obtain ⟨b,hb,hm⟩ := h.exists_moment hr.le hu hn
  have sg : Summable (green q ρ) := by
    apply Summable.of_nonneg_of_le hn _ hm
    intro i
    exact le_mul_of_one_le_right (hn i) (one_le_pow₀ hb.le)
  exact divergent (law_nonneg q hp) hn hs (green_renewal hq ρ) sg
end
end FixFree.ReturnPaths


end
