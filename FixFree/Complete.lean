module

public import FixFree.Markers
public import FixFree.Ratios

@[expose] public section


namespace FixFree

variable {q : ℕ} {C : Finset (List (Fin q))}

def level (q n : ℕ) : Finset (List (Fin q)) :=
  (Finset.univ : Finset (Fin n → Fin q)).image List.ofFn

theorem mem_level {w : List (Fin q)} {n : ℕ} :
    w ∈ level q n ↔ w.length = n := by
  unfold level
  constructor
  · intro h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

theorem card_level (q n : ℕ) : (level q n).card = q ^ n := by
  unfold level
  rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

def cylinder (n : ℕ) (x : List (Fin q)) :=
  (level q (n - x.length)).image (fun t => x ++ t)

theorem card_cylinder (n : ℕ) (x : List (Fin q)) :
    (cylinder n x).card = q ^ (n - x.length) := by
  unfold cylinder
  rw [Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_left h), card_level]

theorem mem_cylinder {n : ℕ} {x w : List (Fin q)}
    (hx : x.length ≤ n) (h : w ∈ cylinder n x) : w.length = n ∧ x <+: w := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
  exact ⟨by rw [List.length_append, mem_level.mp ht, Nat.add_sub_of_le hx], ⟨t, rfl⟩⟩

theorem eq_of_common_extension (hf : PrefixFree (fun x => x ∈ C))
    {x y w : List (Fin q)} (hx : x ∈ C) (hy : y ∈ C) (px : x <+: w) (py : y <+: w) :
    x = y := by
  rcases le_total x.length y.length with h | h
  · exact hf hx hy (List.prefix_of_prefix_length_le px py h)
  · exact (hf hy hx (List.prefix_of_prefix_length_le py px h)).symm

/-- Clear the Kraft denominator at a common depth, counting extensions in ℕ. -/
theorem kraft_extension_count (hq : 0 < q)
    (hk : ∑ x ∈ C, ((q : ℝ) ^ x.length)⁻¹ = 1)
    {n : ℕ} (hn : ∀ x ∈ C, x.length ≤ n) :
    ∑ x ∈ C, q ^ (n - x.length) = q ^ n := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have h : ∑ x ∈ C, (q : ℝ) ^ (n - x.length) = (q : ℝ) ^ n := by
    calc
      _ = ∑ x ∈ C, (q : ℝ) ^ n * ((q : ℝ) ^ x.length)⁻¹ :=
        Finset.sum_congr rfl fun x hx => pow_sub₀ _ hq' (hn x hx)
      _ = _ := by rw [← Finset.mul_sum, hk, mul_one]
  exact_mod_cast h

/-- The disjoint prefix cylinders exhaust every level at or above the maximum length. -/
theorem unique_prefix_of_kraft_eq_one (hq : 0 < q)
    (hf : PrefixFree (fun x => x ∈ C))
    (hk : ∑ x ∈ C, ((q : ℝ) ^ x.length)⁻¹ = 1)
    {n : ℕ} (hn : ∀ x ∈ C, x.length ≤ n) (w : List (Fin q)) (hw : w.length = n) :
    ∃! x, x ∈ C ∧ x <+: w := by
  have disj : (C : Set (List (Fin q))).PairwiseDisjoint (cylinder n) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact hxy (eq_of_common_extension hf hx hy
      (mem_cylinder (hn x hx) hz).2 (mem_cylinder (hn y hy) hz').2)
  have sub : C.biUnion (cylinder n) ⊆ level q n := by
    intro z hz
    obtain ⟨x, hx, h⟩ := Finset.mem_biUnion.mp hz
    exact mem_level.mpr (mem_cylinder (hn x hx) h).1
  have full : C.biUnion (cylinder n) = level q n := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_biUnion disj, card_level]
    simp only [card_cylinder, kraft_extension_count hq hk hn, le_refl]
  have h : w ∈ C.biUnion (cylinder n) := full.symm ▸ mem_level.mpr hw
  obtain ⟨x, hx, hmem⟩ := Finset.mem_biUnion.mp h
  have px := (mem_cylinder (hn x hx) hmem).2
  exact ⟨x, ⟨hx, px⟩, fun _ hy => eq_of_common_extension hf hy.1 hx hy.2 px⟩

theorem prefixComplete_of_kraft_eq_one (hq : 0 < q)
    (hf : PrefixFree (fun x => x ∈ C))
    (hk : ∑ x ∈ C, ((q : ℝ) ^ x.length)⁻¹ = 1) :
    PrefixComplete (fun x => x ∈ C) := by
  refine ⟨C.sup List.length, fun w hw => ?_⟩
  exact (unique_prefix_of_kraft_eq_one hq hf hk (fun _ hx => Finset.le_sup hx) w hw).exists

/-- At Kraft equality a palindromic prefix code of nonempty words consists
exactly of the single letters (simplified/boundary.tex). -/
theorem palindromic_kraft_eq_one_iff_singleton (hq : 2 ≤ q)
    (hp : Palindromic (fun x => x ∈ C)) (hne : [] ∉ C)
    (hf : PrefixFree (fun x => x ∈ C))
    (hk : ∑ x ∈ C, ((q : ℝ) ^ x.length)⁻¹ = 1) (w : List (Fin q)) :
    w ∈ C ↔ ∃ a, w = [a] := by
  have letters : ∀ a : Fin q, ∃ b, b ≠ a := by
    intro a
    by_cases h : a.val = 0
    · exact ⟨⟨1, by omega⟩, by intro e; have := congrArg Fin.val e; simp [h] at this⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e.symm)⟩
  exact complete_palindromic_iff_singleton letters hp hne
    (prefixComplete_of_kraft_eq_one (by omega) hf hk) hf w

end FixFree


end
