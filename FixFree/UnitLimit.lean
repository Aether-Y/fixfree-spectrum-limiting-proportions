module

public import FixFree.UnitPal

@[expose] public section


namespace FixFree
open Finset Filter Topology

variable {q k m : ℕ}

def spike (n a : ℕ) := List.replicate n 0 ++ [a]

theorem spike_props (n a : ℕ) (ha : 0 < a) :
    Trimmed (spike n a) ∧ scaledMass q (spike n a) = a ∧
    (spike n a).sum = a ∧ (spike n a).length = n+1 := by
  induction n with
  | zero => simp [spike, Trimmed, scaledMass, ha]
  | succ n ih =>
    have hn : spike n a ≠ [] := by simp [spike]
    rw [show spike (n+1) a = 0 :: spike n a by simp [spike, List.replicate_succ]]
    simp [Trimmed, scaledMass, hn, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]

theorem spike_get (n a i : ℕ) :
    (spike n a)[i]?.getD 0 = if i = n then a else 0 := by
  induction n generalizing i with
  | zero => cases i <;> simp [spike]
  | succ n ih =>
    rw [show spike (n+1) a = 0 :: spike n a by simp [spike, List.replicate_succ]]
    cases i <;> simp [ih]

/-- All words of length n+1, split after the first spectrum coordinate. -/
def fullSpec (q : ℕ) : ℕ → Spec
  | 0 => ([q], [])
  | n+1 => ([0], spike n (q^(n+2)))

theorem fullSpec_list (q n : ℕ) :
    (fullSpec q n).1 ++ (fullSpec q n).2 = spike n (q^(n+1)) := by
  cases n <;> simp [fullSpec, spike, List.replicate_succ]

theorem realizes_fullSpec (q n : ℕ) : realizes q false (fullSpec q n) := by
  let C := (univ : Finset (Fin (n+1) → Fin q)).image List.ofFn
  have len : ∀ w ∈ C, w.length = n+1 := by
    intro w hw
    obtain ⟨f, _, rfl⟩ := mem_image.mp hw
    exact List.length_ofFn
  have cardC : C.card = q^(n+1) := by
    unfold C
    rw [card_image_of_injective _ List.ofFn_injective, card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine ⟨C, fun h => by simpa using len [] h, ⟨?_, ?_⟩, by simp, ?_⟩
  · intro x y hx hy h
    exact h.eq_of_length ((len x hx).trans (len y hy).symm)
  · intro x y hx hy h
    exact h.eq_of_length ((len x hx).trans (len y hy).symm)
  · intro i
    rw [fullSpec_list, spike_get]
    split
    · subst i
      rw [filter_true_of_mem len, cardC]
    · rename_i hi
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw, he⟩ := mem_filter.mp hw
      exact hi (Nat.succ.inj (he.symm.trans (len w hw)))

/-- The full levels of lengths 1 through k give k distinct spectra. -/
theorem cumulativeCount_unit_lower (hq : 2 ≤ q) (hm : q^k ≤ m) :
    (k : ℝ) ≤ cumulativeCount q q 1 (realizes q false) m := by
  have hp : 0 < q := by omega
  have hinj : Function.Injective (fullSpec q) := by
    intro i j h
    have e := congrArg (fun v : Spec => (v.1 ++ v.2).length) h
    simp only [fullSpec_list, spike, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, Nat.add_right_cancel_iff] at e
    exact e
  have sub : (range k).image (fullSpec q) ⊆ cumulativeSet q q 1 (realizes q false) m := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    refine (mem_cum hq).mpr ⟨⟨?_, ?_⟩, realizes_fullSpec q n⟩
    · cases n with
      | zero => simp [fullSpec, admissible, FixedSpectrum, Trimmed, scaledMass]
      | succ n =>
        obtain ⟨ht, he, _, hl⟩ := spike_props (q := q) n (q^(n+2)) (by positivity)
        simp [fullSpec, admissible, FixedSpectrum, ht, scaledMass, he, hl]
        rw [pow_succ q (n+1), Nat.mul_comm]
    · rw [size, fullSpec_list, (spike_props (q := q) n (q^(n+1)) (by positivity)).2.2.1]
      exact (Nat.pow_le_pow_right hp (mem_range.mp hn)).trans hm
  have h := card_le_card sub
  rw [card_image_of_injective _ hinj, card_range] at h
  exact Nat.cast_le.mpr h

theorem tendsto_cumulativeCount_unit_fixFree (hq : 2 ≤ q) :
    Tendsto (cumulativeCount q q 1 (realizes q false)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt b
  exact (eventually_ge_atTop (q^k)).mono fun _ hm =>
    hk.le.trans (cumulativeCount_unit_lower hq hm)

theorem tendsto_unit_pal_ratio (hq : 2 ≤ q) :
    Tendsto (fun m => cumulativeCount q q 1 (realizes q true) m /
      cumulativeCount q q 1 (realizes q false) m) atTop (𝓝 0) := by
  apply (tendsto_cumulativeCount_unit_fixFree hq).inv_tendsto_atTop.congr'
  filter_upwards [eventually_ge_atTop q] with m hm
  rw [cumulativeCount_unit_pal hq hm, one_div, Pi.inv_apply]

end FixFree


end
