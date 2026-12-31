module

public import FixFree.ReturnPaths

@[expose] public section


/-! The fixed segment in simplified/extensions.tex, including a terminal cut. -/

namespace FixFree.ReturnPaths

variable {q t n k : ℕ} {xs ys : List ℕ}

lemma splitTail (p z : List ℕ) (h : ResidualPath q (p ++ z)) :
    ResidualPath q z := by
  induction p with
  | nil => exact h
  | cons x p ih => exact ih h.2.2

lemma replaceTail (p : List ℕ) (hx : ResidualPath q (p ++ xs))
    (hy : ResidualPath q ys) (hu : startState ys = startState xs) :
    ResidualPath q (p ++ ys) ∧ startState (p ++ ys) = startState (p ++ xs) ∧
      (pathCounts q (p ++ ys)).take p.length =
        (pathCounts q (p ++ xs)).take p.length := by
  induction p with
  | nil => exact ⟨hy, hu, rfl⟩
  | cons x p ih =>
    obtain ⟨hv, hs, hc⟩ := ih hx.2.2
    refine ⟨⟨hx.1, hs.le.trans hx.2.1, hv⟩, rfl, ?_⟩
    simp only [List.cons_append, List.length_cons, pathCounts, List.take_succ_cons, hs, hc]

/-- At any cut, in particular the first failure, drop the departures already
charged. The inverse prepends them, retaining the state at the cut. -/
def segment_equiv (hxs : xs ∈ paths q t n) (hk : k ≤ xs.length) :
    {ys : List ℕ // ys ∈ paths q t n ∧ ys.take k = xs.take k ∧
      startState (ys.drop k) = startState (xs.drop k)} ≃
    {z : List ℕ // z ∈ paths q (startState (xs.drop k)) (n - (xs.take k).sum)} := by
  let p := xs.take k
  have hl : p.length = k := by simp [p, hk]
  have cut (z : List ℕ) : (p ++ z).take k = p ∧ (p ++ z).drop k = z := by
    rw [← hl]
    simp
  have split (ys : List ℕ) (hp : ys.take k = p) : p ++ ys.drop k = ys :=
    hp ▸ List.take_append_drop k ys
  have hx : p ++ xs.drop k ∈ paths q t n := by rw [split xs rfl]; exact hxs
  have hv := (mem_paths.mp hx).1
  have hs := (mem_paths.mp hx).2.1
  have hw := (mem_paths.mp hx).2.2
  rw [List.sum_append] at hw
  refine {
    toFun := fun y => ⟨y.val.drop k, ?_⟩
    invFun := fun z => ⟨p ++ z.val, ?_⟩
    left_inv := fun y => Subtype.ext (split y.val y.property.2.1)
    right_inv := fun z => Subtype.ext (cut z.val).2
  }
  · have hy : p ++ y.val.drop k ∈ paths q t n := by
      rw [split _ y.property.2.1]
      exact y.property.1
    obtain ⟨hr, _, he⟩ := mem_paths.mp hy
    rw [List.sum_append] at he
    exact mem_paths.mpr ⟨splitTail p _ hr, y.property.2.2, by change _ = n - p.sum; omega⟩
  · obtain ⟨hr, hu, he⟩ := mem_paths.mp z.property
    obtain ⟨hj, ht, _⟩ := replaceTail p hv hr hu
    refine ⟨mem_paths.mpr ⟨hj, ht.trans hs, ?_⟩, (cut _).1, by rw [(cut _).2, hu]⟩
    change z.val.sum = n - p.sum at he
    rw [List.sum_append]
    omega

/-- The cut state fixes the last of the first k multiplicities. -/
theorem segment_pathCounts_take (hxs : xs ∈ paths q t n) (hk : k ≤ xs.length)
    (y : {ys : List ℕ // ys ∈ paths q t n ∧ ys.take k = xs.take k ∧
      startState (ys.drop k) = startState (xs.drop k)}) :
    (pathCounts q y.val).take k = (pathCounts q xs).take k := by
  have hv : ResidualPath q (xs.take k ++ xs.drop k) := by
    rw [List.take_append_drop]
    exact (mem_paths.mp hxs).1
  obtain ⟨ys, hy, hp, hu⟩ := y
  have he : xs.take k ++ ys.drop k = ys := by rw [← hp, List.take_append_drop]
  have hr : ResidualPath q (xs.take k ++ ys.drop k) := by
    rw [he]
    exact (mem_paths.mp hy).1
  have hc := (replaceTail (xs.take k) hv (splitTail _ _ hr) hu).2.2
  rwa [he, List.take_append_drop, List.length_take, Nat.min_eq_left hk] at hc

end FixFree.ReturnPaths


end
