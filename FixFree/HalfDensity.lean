module

public import FixFree.HalfKraftLayer
public import FixFree.Enumeration

@[expose] public section


namespace FixFree
open Filter Topology
variable {q a s : ℕ}

theorem half_counts (hq : 2 ≤ q) (ha : 2*a ≤ q^s) :
    cumulativeCount q a s (realizes q false) = cumulativeCount q a s anySpec ∧
    exactCount q a s (realizes q false) = exactCount q a s anySpec := by
  have eq (m : ℕ) : cumulativeSet q a s (realizes q false) m =
      cumulativeSet q a s anySpec m := by
    ext v
    rw [mem_cum hq,mem_cum hq]
    exact ⟨fun h => ⟨h.1,trivial⟩,fun h => ⟨h.1,half_admissible hq h.1.1 ha⟩⟩
  constructor <;> funext m <;> simp only [exactCount,exactSet,cumulativeCount,eq]

theorem half_density (hq : 2 ≤ q) (hp : 0 < a) (ha : 2*a ≤ q^s) :
    (∀ᶠ m in atTop, cumulativeCount q a s (realizes q false) m /
      cumulativeCount q a s anySpec m = 1) ∧
    (∀ᶠ n in atTop, exactCount q a s (realizes q false) (grid q a n) /
      exactCount q a s anySpec (grid q a n) = 1) := by
  obtain ⟨ρ,r,hρ,hg,hr,H⟩ := unrestricted_asymptotic hq
  obtain ⟨c,hc,h⟩ := H a s hp
  have he := (ExpApprox.limit h (hρ.trans hg).le hr).eventually (lt_mem_nhds hc)
  have ht := (h.layer_estimate.cumulative_sum hρ.le hg hr).limit (hρ.trans hg).le hr
  have hc' := div_pos hc (sub_pos.mpr (hg.trans hr))
  rw [(half_counts hq ha).1,(half_counts hq ha).2]
  constructor
  · filter_upwards [eventually_ge_atTop a,(budget_large (a:=a) hq).eventually
      (ht.eventually (lt_mem_nhds hc'))] with m hm hu
    change 0 < ρ^(budget q a m) * total (layer q a s anySpec) (budget q a m) at hu
    rw [total_budget_count hq hm] at hu
    exact div_self (pos_of_mul_pos_right hu (by positivity)).ne'
  · filter_upwards [he] with n hn
    exact div_self (pos_of_mul_pos_right hn (pow_pos hρ n).le).ne'
end FixFree


end
