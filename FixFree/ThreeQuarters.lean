module

public import FixFree.Available
public import FixFree.Model
public import FixFree.LayerRecover

@[expose] public section


namespace FixFree
open Finset Filter

variable {q t k : ℕ} {C : Finset (List (Fin q))}

/-- Both halves of a long codeword avoid the short codewords. -/
theorem halves_avoid (hf : FixFree (fun x => x ∈ C)) (ht : 0 < t)
    {w : List (Fin q)} (hw : w ∈ C) (hl : w.length = 2*t) :
    w.take t ∉ C ∧ w.drop t ∉ C := by
  constructor
  · intro h
    have e := congrArg List.length (hf.1 h hw ⟨w.drop t, List.take_append_drop t w⟩)
    rw [List.length_take] at e
    omega
  · intro h
    have e := congrArg List.length (hf.2 h hw ⟨w.take t, List.take_append_drop t w⟩)
    rw [List.length_drop] at e
    omega

theorem two_layer_bound (hf : FixFree (fun x => x ∈ C)) (ht : 0 < t) :
    (C.filter (fun w => w.length = 2*t)).card ≤
      (q^t - (C.filter (fun w => w.length = t)).card)^2 := by
  let S := C.filter (fun w => w.length = t)
  let A := wordsAt q t \ S
  have sub : S ⊆ wordsAt q t := fun _ hx => in_wordsAt.mpr (mem_filter.mp hx).2
  have ha : A.card = q^t - S.card := by
    unfold A
    rw [ card_sdiff_of_subset sub, wordsAt_card]
  have cover : C.filter (fun w => w.length = 2*t) ⊆
      (A ×ˢ A).image (fun p => p.1 ++ p.2) := by
    intro w h
    obtain ⟨hw, hl⟩ := mem_filter.mp h
    obtain ⟨hp, hs⟩ := halves_avoid hf ht hw hl
    refine mem_image.mpr ⟨(w.take t, w.drop t), mem_product.mpr ⟨?_, ?_⟩,
      List.take_append_drop t w⟩
    · exact mem_sdiff.mpr ⟨in_wordsAt.mpr (by rw [List.length_take]; omega),
        fun h => hp (mem_filter.mp h).1⟩
    · exact mem_sdiff.mpr ⟨in_wordsAt.mpr (by rw [List.length_drop]; omega),
        fun h => hs (mem_filter.mp h).1⟩
  refine (card_le_card cover).trans (card_image_le.trans ?_)
  rw [card_product, ha, sq]

def blockAt (t k : ℕ) := List.replicate (t-1) 0 ++ [k]

lemma block_length (ht : 0 < t) (k : ℕ) : (blockAt t k).length = t := by
  simp only [blockAt, List.length_append, List.length_replicate, List.length_singleton]
  omega

lemma block_last (t k : ℕ) : (blockAt t k)[t-1]? = some k := by
  unfold blockAt
  rw [List.getElem?_append_right (by simp)]
  simp

def twoLayer (q t k : ℕ) : List ℕ :=
  blockAt t k ++ blockAt t ((q^t-k)^2+1)

theorem two_layer_obstruction (q k : ℕ) (ht : 0 < t) :
    ¬ realizes q false (twoLayer q t k, []) := by
  intro h
  obtain ⟨C, hc, _⟩ := layer_of_realizes h
  rw [List.append_nil] at hc
  have a := hc.counts (t-1)
  have b := hc.counts (2*t-1)
  unfold twoLayer at a b
  rw [Nat.sub_add_cancel ht, List.getElem?_append_left (by rw [block_length ht]; omega),
    block_last, Option.getD_some] at a
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*t),
    List.getElem?_append_right (by rw [block_length ht]; omega), block_length ht,
    show 2*t-1-t = t-1 by omega, block_last, Option.getD_some] at b
  have bound := two_layer_bound hc.free ht
  rw [a, b] at bound
  omega

lemma block_mass (q t k : ℕ) : scaledMass q (blockAt t k) = k := by
  have hz (n : ℕ) : scaledMass q (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, scaledMass, ih]
  rw [blockAt, scaledMass_append, hz]
  simp [scaledMass]

theorem two_layer_length (q k : ℕ) (ht : 0 < t) : (twoLayer q t k).length = 2*t := by
  rw [twoLayer, List.length_append, block_length ht, block_length ht, two_mul]

theorem two_layer_mass (q k : ℕ) (ht : 0 < t) :
    scaledMass q (twoLayer q t k) = k*q^t + ((q^t-k)^2+1) := by
  rw [twoLayer, scaledMass_append, block_length ht, block_mass, block_mass]

-- With k = floor(Q/2), four times the excess numerator is (Q - 2k)^2 + 4.
lemma rounded_bound (Q : ℕ) :
    ((↑(Q/2) : ℝ) * Q + ((↑(Q-Q/2) : ℝ)^2 + 1)) ≤ 3/4 * (Q:ℝ)^2 + 5/4 := by
  have lo : 2 * (↑(Q/2) : ℝ) ≤ Q := by exact_mod_cast (show 2*(Q/2) ≤ Q by omega)
  have hi : (Q:ℝ) ≤ 2 * (↑(Q/2) : ℝ) + 1 := by
    exact_mod_cast (show Q ≤ 2*(Q/2)+1 by omega)
  rw [Nat.cast_sub (by omega : Q/2 ≤ Q)]
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem two_layer_eventually (hq : 2 ≤ q) {κ : ℝ} (hκ : 3/4 < κ) :
    ∀ᶠ t : ℕ in atTop, 0 < t ∧
      ¬ realizes q false (twoLayer q t (q^t/2), []) ∧
      (scaledMass q (twoLayer q t (q^t/2)) : ℝ) / (q:ℝ)^(2*t) < κ := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have grow := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (q:ℝ)^2 by nlinarith)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    grow.eventually (eventually_gt_atTop ((5/4)/(κ-3/4)))] with t ht h
  refine ⟨ht, two_layer_obstruction _ _ ht, ?_⟩
  have gap := (div_lt_iff₀ (sub_pos.mpr hκ)).mp h
  rw [← pow_mul, mul_comm 2 t, pow_mul] at gap
  rw [two_layer_mass _ _ ht, mul_comm 2 t, pow_mul, div_lt_iff₀ (by positivity)]
  push_cast
  have b := rounded_bound (q^t)
  rw [Nat.cast_pow] at b
  linarith

theorem exists_two_layer_obstruction (hq : 2 ≤ q) {κ : ℝ} (hκ : 3/4 < κ) :
    ∃ t : ℕ, 0 < t ∧
      ¬ realizes q false (twoLayer q t (q^t/2), []) ∧
      (scaledMass q (twoLayer q t (q^t/2)) : ℝ) / (q:ℝ)^(2*t) < κ :=
  (two_layer_eventually hq hκ).exists

end FixFree


end
