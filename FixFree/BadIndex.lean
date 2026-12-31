module

public import FixFree.BadSegment
public import FixFree.Truncate

@[expose] public section


/-! Fixed-depth coefficients of (badseries) in simplified/extensions.tex. -/

namespace FixFree.ReturnPaths

open Finset
noncomputable section
open scoped Classical

variable {q t n k v u : ℕ} {pal : Bool} {ν xs p : List ℕ}

/-- First failure among continuation coordinates, numbered from one. -/
def failsAt (q : ℕ) (pal : Bool) (ν xs : List ℕ) (k : ℕ) : Prop :=
  prefixPassesQ q (realizes q pal) ν xs (k - 1) ∧
    ¬ prefixPassesQ q (realizes q pal) ν xs k

theorem failsAt_le_length (h : failsAt q pal ν xs k) : k ≤ xs.length := by
  by_contra! hl
  exact h.2 ((prefixPassesQ_realizes_final q pal ν xs hl.le).mpr
    ((prefixPassesQ_realizes_final q pal ν xs (by omega : xs.length ≤ k - 1)).mp h.1))

def badPaths (q t n : ℕ) (pal : Bool) (ν : List ℕ) (k : ℕ) :=
  (paths q t n).filter fun xs => failsAt q pal ν xs k

def badKey (k : ℕ) (xs : List ℕ) := (xs.take k, startState (xs.drop k))

def badStub (u : ℕ) : List ℕ := if u = 0 then [] else [u]

lemma badStub_spec (q u : ℕ) : badStub u ∈ paths q u u := by
  by_cases h : u = 0
  · subst u
    simp [badStub, ResidualPath, startState]
  · simp [badStub, h, ResidualPath, startState, Nat.pos_of_ne_zero h]

/-- A key is checked on its shortest completion. Only the departures in p
are charged. The terminal state zero has no departure. -/
def badKeys (q t : ℕ) (pal : Bool) (ν : List ℕ) (k v : ℕ) :
    Finset (List ℕ × ℕ) :=
  ((range (q * v + 1)).biUnion fun u =>
    (paths q t (v + u)).image fun xs => (xs.take k, u)).filter fun a =>
      a.1.length = k ∧ a.1.sum = v ∧
      a.1 ++ badStub a.2 ∈ badPaths q t (v + a.2) pal ν k

theorem mem_badKeys :
    (p, u) ∈ badKeys q t pal ν k v ↔
      u ≤ q * v ∧ p.length = k ∧ p.sum = v ∧
      p ++ badStub u ∈ badPaths q t (v + u) pal ν k := by
  rw [badKeys, mem_filter]
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨w, hw, hw'⟩ := mem_biUnion.mp ha
    obtain ⟨_, _, he⟩ := mem_image.mp hw'
    have : w = u := congrArg Prod.snd he
    exact ⟨by rw [← this]; exact Nat.le_of_lt_succ (mem_range.mp hw), hb⟩
  · rintro ⟨hu, hl, hs, hx⟩
    refine ⟨mem_biUnion.mpr ⟨u, mem_range.mpr (Nat.lt_succ_of_le hu),
      mem_image.mpr ⟨p ++ badStub u, (mem_filter.mp hx).1, ?_⟩⟩, hl, hs, hx⟩
    simp [← hl]

lemma cut_bound (z : List ℕ) (h : ResidualPath q (p ++ z)) (hp : p ≠ []) :
    startState z ≤ q * p.sum := by
  induction p with
  | nil => contradiction
  | cons x p ih =>
    by_cases he : p = []
    · subst p
      simpa using h.2.1
    · exact (ih h.2.2 he).trans (Nat.mul_le_mul_left _ (by simp))

/-- Tail replacement also works across different total weights. -/
lemma replace (p y z : List ℕ) (h : ResidualPath q (p ++ y))
    (hz : ResidualPath q z) (hu : startState z = startState y) :
    ResidualPath q (p ++ z) ∧ startState (p ++ z) = startState (p ++ y) ∧
    (pathCounts q (p ++ z)).take p.length = (pathCounts q (p ++ y)).take p.length := by
  induction p with
  | nil => exact ⟨hz, hu, rfl⟩
  | cons x p ih =>
    obtain ⟨hv, hs, hc⟩ := ih h.2.2
    refine ⟨⟨h.1, hs.le.trans h.2.1, hv⟩, rfl, ?_⟩
    simp only [List.cons_append, List.length_cons, pathCounts, List.take_succ_cons, hs, hc]

lemma extend_bad {y z : List ℕ} {m : ℕ}
    (hx : p ++ y ∈ badPaths q t n pal ν k) (hl : p.length = k)
    (hz : z ∈ paths q (startState y) m) :
    p ++ z ∈ badPaths q t (p.sum + m) pal ν k := by
  obtain ⟨hr, ht, _⟩ := mem_paths.mp (mem_filter.mp hx).1
  obtain ⟨hv, hu, hw⟩ := mem_paths.mp hz
  obtain ⟨ha, hb, hc⟩ := replace p y z hr hv hu
  rw [hl] at hc
  have hd := congrArg (List.take (k - 1)) hc
  simp only [List.take_take, min_eq_left (Nat.sub_le k 1)] at hd
  refine mem_filter.mpr ⟨mem_paths.mpr ⟨ha, hb.trans ht, by rw [List.sum_append, hw]⟩, ?_⟩
  simpa only [failsAt, prefixPassesQ_realizes_iff, hd, hc] using (mem_filter.mp hx).2

theorem badKey_mem (hx : xs ∈ badPaths q t n pal ν k) :
    badKey k xs ∈ badKeys q t pal ν k (xs.take k).sum := by
  have hf := (mem_filter.mp hx).2
  have hl : (xs.take k).length = k := by simp [failsAt_le_length hf]
  have hp : xs.take k ≠ [] := by
    intro he
    rw [he, List.length_nil] at hl
    subst k
    exact hf.2 hf.1
  have hy : xs.take k ++ xs.drop k ∈ badPaths q t n pal ν k := by
    rwa [List.take_append_drop]
  exact mem_badKeys.mpr ⟨cut_bound _ (mem_paths.mp (mem_filter.mp hy).1).1 hp,
    hl, rfl, extend_bad hy hl (badStub_spec _ _)⟩

/-- Dropping k departures gives the free tail, even if no tail has this weight. -/
theorem badKey_card (hv : v ≤ n) (ha : (p, u) ∈ badKeys q t pal ν k v) :
    ((badPaths q t n pal ν k).filter (fun xs => badKey k xs = (p, u))).card =
      B q u (n - v) := by
  obtain ⟨_, hl, hs, hx⟩ := mem_badKeys.mp ha
  unfold B
  apply card_bij (fun xs _ => xs.drop k)
  · intro xs h
    obtain ⟨hy, he⟩ := mem_filter.mp h
    have hm := (mem_filter.mp hy).1
    have hk := failsAt_le_length (mem_filter.mp hy).2
    have hz := (segment_equiv hm hk ⟨xs, hm, rfl, rfl⟩).property
    change xs.drop k ∈ paths q (startState (xs.drop k)) (n - (xs.take k).sum) at hz
    rw [show startState (xs.drop k) = u from congrArg Prod.snd he,
        show xs.take k = p from congrArg Prod.fst he, hs] at hz
    exact hz
  · intro x hx' y hy' he
    have hp : x.take k = y.take k :=
      congrArg Prod.fst ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
    calc
      x = x.take k ++ x.drop k := (List.take_append_drop _ _).symm
      _ = y := by rw [hp, he, List.take_append_drop]
  · intro z hz
    have hu := (mem_paths.mp (badStub_spec q u)).2.1
    have hy := extend_bad hx hl (z := z) (m := n - v) (by rw [hu]; exact hz)
    rw [hs, Nat.add_sub_of_le hv] at hy
    refine ⟨p ++ z, mem_filter.mpr ⟨hy, ?_⟩, by simp [← hl]⟩
    simp [badKey, ← hl, (mem_paths.mp hz).2.1]

/-- Coefficient at total weight n of the first failures at coordinate k. -/
theorem badPaths_card (q t n : ℕ) (pal : Bool) (ν : List ℕ) (k : ℕ) :
    (badPaths q t n pal ν k).card =
      ∑ v ∈ range (n + 1), ∑ a ∈ badKeys q t pal ν k v, B q a.2 (n - v) := by
  have hw : Set.MapsTo (fun xs : List ℕ => (xs.take k).sum)
      ↑(badPaths q t n pal ν k) ↑(range (n + 1)) := by
    intro xs hx
    have he := (mem_paths.mp (mem_filter.mp hx).1).2.2
    have hs : (xs.take k ++ xs.drop k).sum = (xs.take k).sum + (xs.drop k).sum :=
      List.sum_append
    rw [List.take_append_drop] at hs
    exact mem_range.mpr (show (xs.take k).sum < n + 1 by omega)
  rw [card_eq_sum_card_fiberwise hw]
  refine sum_congr rfl fun v hv => ?_
  have hm : Set.MapsTo (badKey k)
      ↑((badPaths q t n pal ν k).filter fun xs => (xs.take k).sum = v)
      ↑(badKeys q t pal ν k v) := by
    intro xs hx
    obtain ⟨hy, he⟩ := mem_filter.mp hx
    rw [← he]
    exact badKey_mem hy
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl ?_
  rintro ⟨p,u⟩ ha
  rw [← badKey_card (Nat.le_of_lt_succ (mem_range.mp hv)) ha]
  apply congrArg Finset.card
  ext xs
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, (congrArg List.sum (show xs.take k = p from congrArg Prod.fst h.2)).trans
      (mem_badKeys.mp ha).2.2.1⟩, h.2⟩⟩

end
end FixFree.ReturnPaths


end
