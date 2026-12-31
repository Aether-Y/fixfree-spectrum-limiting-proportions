module

public import FixFree.UnitLimit

@[expose] public section


namespace FixFree

open Filter Topology

/-!
Paper-facing interface for the Kraft-equality boundary. The substantive
counting facts are proved in `UnitPal` and `UnitLimit`. This theorem packages
them in the notation used by `endpoint/boundary.tex`.
-/
theorem unit_boundary_cumulative {q : ℕ} (hq : 2 ≤ q) :
    (∀ᶠ m in atTop, cumulativeCount q q 1 (realizes q true) m = 1) ∧
    Tendsto (cumulativeCount q q 1 (realizes q false)) atTop atTop ∧
    Tendsto (fun m => cumulativeCount q q 1 (realizes q true) m /
      cumulativeCount q q 1 (realizes q false) m) atTop (𝓝 0) := by
  refine ⟨?_, tendsto_cumulativeCount_unit_fixFree hq,
    tendsto_unit_pal_ratio hq⟩
  filter_upwards [eventually_ge_atTop q] with m hm
  exact cumulativeCount_unit_pal hq hm

end FixFree


end
