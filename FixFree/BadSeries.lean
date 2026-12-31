module

public import FixFree.BadIndex
public import FixFree.Ratios

@[expose] public section


/-! Coefficients of (badseries) in simplified/extensions.tex. -/

namespace FixFree.ReturnPaths

open Finset
noncomputable section
open scoped Classical

variable {q t n k v : ℕ} {pal : Bool} {ν : List ℕ}

/-- All first-failure segments of consumed weight v, tagged by depth. -/
def badAll (q t : ℕ) (pal : Bool) (ν : List ℕ) (v : ℕ) :
    Finset (Σ _ : ℕ, List ℕ × ℕ) :=
  (range (v + 1)).sigma fun k => badKeys q t pal ν k v

lemma departures_le_sum {p z : List ℕ} (h : ResidualPath q (p ++ z)) :
    p.length ≤ p.sum := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have hx := h.1
    have hp := ih h.2.2
    rw [List.length_cons, List.sum_cons]
    omega

theorem badKeys_depth_le {a : List ℕ × ℕ} (ha : a ∈ badKeys q t pal ν k v) :
    k ≤ v := by
  obtain ⟨p, u⟩ := a
  obtain ⟨_, hl, hs, hx⟩ := mem_badKeys.mp ha
  rw [← hl, ← hs]
  exact departures_le_sum (mem_paths.mp (mem_filter.mp hx).1).1

theorem badAll_sum (q t n : ℕ) (pal : Bool) (ν : List ℕ) :
    (∑ v ∈ range (n + 1), ∑ a ∈ badAll q t pal ν v, B q a.2.2 (n - v)) =
      ∑ k ∈ range (n + 1), (badPaths q t n pal ν k).card := by
  simp only [badAll, sum_sigma, badPaths_card]
  rw [sum_comm (s := range (n + 1)) (t := range (n + 1))]
  refine sum_congr rfl fun v hv => ?_
  apply sum_subset (range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hv))))
  intro k _ hk
  apply sum_eq_zero
  intro a ha
  exact (hk (mem_range.mpr (Nat.lt_succ_of_le (badKeys_depth_le ha)))).elim

lemma partition_depth (t n : ℕ) (hν : realizes q pal (ν, [])) (d : ℕ) :
    ((paths q t n).filter (fun xs => prefixPassesQ q (realizes q pal) ν xs d)).card +
      (∑ k ∈ range (d + 1), (badPaths q t n pal ν k).card) = B q t n := by
  let P := fun i xs => prefixPassesQ q (realizes q pal) ν xs i
  induction d with
  | zero =>
    have h0 (xs : List ℕ) : prefixPassesQ q (realizes q pal) ν xs 0 := by
      simpa only [prefixPassesQ_realizes_iff, List.take_zero] using hν
    simp [badPaths, failsAt, h0, B]
  | succ d ih =>
    have step : ((paths q t n).filter (P (d + 1))).card +
        (badPaths q t n pal ν (d + 1)).card = ((paths q t n).filter (P d)).card := by
      have he : ((paths q t n).filter (P d)).filter (P (d + 1)) =
          (paths q t n).filter (P (d + 1)) := by
        ext xs
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
          ⟨⟨h.1, fun j hj => h.2 j (Nat.le_succ_of_le hj)⟩, h.2⟩⟩
      have hc := card_filter_add_card_filter_not (s := (paths q t n).filter (P d)) (P (d + 1))
      have hb : ((paths q t n).filter (P d)).filter (fun xs => ¬ P (d + 1) xs) =
          badPaths q t n pal ν (d + 1) := by
        ext xs
        simp only [mem_filter, badPaths, failsAt, Nat.add_sub_cancel, P, and_assoc]
      rw [he, hb] at hc
      exact hc
    rw [sum_range_succ, Nat.add_comm _ (badPaths _ _ _ _ _ _).card, ← Nat.add_assoc,
      step, ih]

/-- Realizable continuations and all first failures partition weight n. -/
theorem badSeries_coeff (t n : ℕ) (hν : realizes q pal (ν, [])) :
    ((paths q t n).filter (fun xs => realizes q pal (ν, pathCounts q xs))).card +
      (∑ v ∈ range (n + 1), ∑ a ∈ badAll q t pal ν v, B q a.2.2 (n - v)) = B q t n := by
  have he : (paths q t n).filter (fun xs => realizes q pal (ν, pathCounts q xs)) =
      (paths q t n).filter (fun xs => prefixPassesQ q (realizes q pal) ν xs n) := by
    ext xs
    simp only [mem_filter]
    apply and_congr_right
    intro hx
    obtain ⟨hr, _, hs⟩ := mem_paths.mp hx
    exact (prefixPassesQ_realizes_final q pal ν xs (hr.length_le_weight.trans hs.le)).symm
  rw [he, badAll_sum, partition_depth t n hν]

end
end FixFree.ReturnPaths


end
