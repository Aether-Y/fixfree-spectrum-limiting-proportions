module

public import FixFree.Paths
public import FixFree.Ratios

@[expose] public section


/-! Exact-weight coefficients in simplified/paths.tex. Lists record departures only.
At state zero the empty list contributes the constant coefficient 1. -/

namespace FixFree.ReturnPaths

open Finset

variable {q t n k : ℕ} {xs ys : List ℕ}

/-- Enumerate by decreasing weight, including the absorbing state. -/
def paths (q t n : ℕ) : Finset (List ℕ) :=
  if t = 0 then if n = 0 then {[]} else ∅
  else if _h : 0 < t ∧ t ≤ n then
    (range (q * t + 1)).biUnion fun u => (paths q u (n - t)).image (List.cons t)
  else ∅
termination_by n
decreasing_by omega

@[simp] theorem mem_paths :
    xs ∈ paths q t n ↔ ResidualPath q xs ∧ startState xs = t ∧ xs.sum = n := by
  induction xs generalizing t n with
  | nil =>
    rw [paths]
    by_cases ht : t = 0
    · subst t
      by_cases hn : n = 0 <;> simp [hn, ResidualPath, startState, eq_comm]
    · simp [ht, ResidualPath, startState, Ne.symm ht]
      split <;> simp
  | cons x xs ih =>
    rw [paths]
    by_cases ht : t = 0
    · subst t
      by_cases hn : n = 0 <;> simp [hn, ResidualPath, startState] <;> omega
    rw [if_neg ht]
    change _ ↔ ResidualPath q (x :: xs) ∧ x = t ∧ (x :: xs).sum = n
    simp only [ResidualPath, List.sum_cons]
    split
    · simp only [mem_biUnion, mem_range, mem_image, List.cons.injEq]
      constructor
      · rintro ⟨u, hu, l, hl, rfl, rfl⟩
        obtain ⟨hv, hs, hw⟩ := ih.mp hl
        exact ⟨⟨by omega, by omega, hv⟩, rfl, by omega⟩
      · rintro ⟨⟨_, hb, hv⟩, rfl, hw⟩
        exact ⟨startState xs, by omega, xs, ih.mpr ⟨hv, rfl, by omega⟩, rfl, rfl⟩
    · simp only [notMem_empty, false_iff]
      rintro ⟨⟨_, _, _⟩, rfl, _⟩
      omega

def B (q t n : ℕ) : ℕ := (paths q t n).card

@[simp] theorem B_zero (q n : ℕ) : B q 0 n = if n = 0 then 1 else 0 := by
  unfold B
  rw [paths]
  by_cases h : n = 0 <;> simp [h]

theorem B_lt (h : n < t) : B q t n = 0 := by
  unfold B
  rw [paths, if_neg (by omega), dif_neg (by omega), card_empty]

/-- An index and a preimage can both be recovered from each output. -/
theorem card_groups {α β : Type} [DecidableEq β] (s : Finset ℕ)
    (a : ℕ → Finset α) (f : α → β)
    (uniq : ∀ i j x y, x ∈ a i → y ∈ a j → f x = f y → i = j ∧ x = y) :
    (s.biUnion fun i => (a i).image f).card = ∑ i ∈ s, (a i).card := by
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i _
    exact card_image_iff.mpr fun x hx y hy h => (uniq i i x y hx hy h).2
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨x, hxx, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy, he⟩ := mem_image.mp hy
    exact hij (uniq i j x y hxx hy he.symm).1

/-- First step, with successor zero accounting for immediate termination. -/
theorem B_step (ht : 0 < t) (hn : t ≤ n) :
    B q t n = ∑ u ∈ range (q * t + 1), B q u (n - t) := by
  unfold B
  rw [paths, if_neg ht.ne', dif_pos ⟨ht, hn⟩]
  apply card_groups
  intro i j x y hx hy he
  have h := (List.cons.inj he).2
  subst y
  exact ⟨(mem_paths.mp hx).2.1.symm.trans (mem_paths.mp hy).2.1, rfl⟩

/-- Stop before the next departure from 1. For q positive the implicit
terminal zero can equally be replaced by a terminal 1. -/
def blocks (q t n : ℕ) : Finset (List ℕ) :=
  (paths q t n).filter fun x => 1 ∉ x.tail

@[simp] theorem mem_blocks :
    xs ∈ blocks q t n ↔ (ResidualPath q xs ∧ startState xs = t ∧ xs.sum = n) ∧
      1 ∉ xs.tail := by simp [blocks]

def A (q t n : ℕ) : ℕ := (blocks q t n).card

/-- R counts nonempty first returns. H counts first visits, including
the empty visit when already at 1. -/
def R (q n : ℕ) := A q 1 n
def H (q t n : ℕ) := if t = 1 then (if n = 0 then 1 else 0) else A q t n

theorem cut (l : List ℕ) :
    ∃ a b : List ℕ, l = a ++ b ∧ 1 ∉ a ∧ (b = [] ∨ startState b = 1) := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | cons x l ih =>
    by_cases h : x = 1
    · exact ⟨[], x :: l, rfl, by simp, Or.inr h⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := ih
    exact ⟨x :: a, b, rfl, by simp [ha, Ne.symm h], hb⟩

theorem join_iff (hq : 0 < q) (hb : ys = [] ∨ startState ys = 1)
    (x : ℕ) (a : List ℕ) :
    ResidualPath q ((x :: a) ++ ys) ↔ ResidualPath q (x :: a) ∧ ResidualPath q ys := by
  induction a generalizing x with
  | nil =>
    simp only [List.cons_append, List.nil_append, ResidualPath, show startState [] = 0 from rfl,
      Nat.zero_le, and_true]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · rintro ⟨hx, hy⟩
      have hp := Nat.mul_pos hq hx
      exact ⟨hx, by rcases hb with rfl | h; exact Nat.zero_le _; exact h.le.trans hp, hy⟩
  | cons z a ih =>
    change (0 < x ∧ z ≤ q * x ∧ ResidualPath q ((z :: a) ++ ys)) ↔
      (0 < x ∧ z ≤ q * x ∧ ResidualPath q (z :: a)) ∧ ResidualPath q ys
    rw [ih, and_assoc, and_assoc]

/-- The empty continuation represents termination before a return. -/
def rest (q n : ℕ) := paths q 0 n ∪ paths q 1 n

theorem mem_rest : ys ∈ rest q n ↔
    ResidualPath q ys ∧ (ys = [] ∨ startState ys = 1) ∧ ys.sum = n := by
  simp only [rest, mem_union, mem_paths]
  cases ys with
  | nil => simp [startState, ResidualPath]
  | cons y ys =>
    change (ResidualPath q (y :: ys) ∧ y = 0 ∧ _) ∨ _ ↔ _
    simp only [ResidualPath, List.cons_ne_nil, false_or]
    exact or_iff_right (fun h => h.1.1.ne' h.2.1)

def pairs (q t n k : ℕ) := blocks q t k ×ˢ rest q (n - k)

def glue (p : List ℕ × List ℕ) := p.1 ++ p.2

theorem first_partition (hq : 0 < q) (ht : 0 < t) (n : ℕ) :
    paths q t n = (range (n + 1)).biUnion fun k =>
      (blocks q t k ×ˢ rest q (n - k)).image (fun p => p.1 ++ p.2) := by
  ext l
  rw [mem_paths, mem_biUnion]
  constructor
  · rintro ⟨hv, hs, hw⟩
    cases l with
    | nil => exact (ht.ne' hs.symm).elim
    | cons x l =>
      obtain ⟨a, b, rfl, ha, hb⟩ := cut l
      obtain ⟨hp, hr⟩ := (join_iff hq hb x a).mp hv
      change ((x :: a) ++ b).sum = n at hw
      rw [List.sum_append] at hw
      refine ⟨(x :: a).sum, mem_range.mpr (by omega), mem_image.mpr
        ⟨(x :: a, b), mem_product.mpr ⟨mem_blocks.mpr ⟨⟨hp, hs, rfl⟩, ha⟩,
          mem_rest.mpr ⟨hr, hb, by change b.sum = _; omega⟩⟩, rfl⟩⟩
  · rintro ⟨i, hi, he⟩
    obtain ⟨⟨a,b⟩, hp, rfl⟩ := mem_image.mp he
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨⟨hv, hs, hw⟩, _⟩ := mem_blocks.mp ha
    obtain ⟨hr, hb', hw'⟩ := mem_rest.mp hb
    change a.sum = i at hw
    change b.sum = n - i at hw'
    have := mem_range.mp hi
    change ResidualPath q (a ++ b) ∧ startState (a ++ b) = t ∧ (a ++ b).sum = n
    rw [List.sum_append]
    cases a with
    | nil => exact (ht.ne' hs.symm).elim
    | cons x a => exact ⟨(join_iff hq hb' x a).mpr ⟨hv, hr⟩, hs, by omega⟩

theorem recover_left (ht : 0 < t) (ha : xs ∈ blocks q t k)
    (hb : ys ∈ rest q n) :
    (xs ++ ys).headD 0 :: (xs ++ ys).tail.takeWhile (· != 1) = xs := by
  obtain ⟨⟨_, hs, _⟩, hn⟩ := mem_blocks.mp ha
  cases xs with
  | nil => exact (ht.ne' hs.symm).elim
  | cons x a =>
    change x :: (a ++ ys).takeWhile (· != 1) = x :: a
    rw [List.takeWhile_append_of_pos (by
      intro z hz
      exact bne_iff_ne.mpr (fun h => hn (h ▸ hz)))]
    rcases (mem_rest.mp hb).2.1 with rfl | hy
    · simp
    · cases ys with
      | nil => simp
      | cons y b =>
        change y = 1 at hy
        simp [hy]

theorem card_rest (q n : ℕ) :
    (rest q n).card = (if n = 0 then 1 else 0) + B q 1 n := by
  rw [rest, card_union_of_disjoint]
  · exact congrArg (· + B q 1 n) (B_zero q n)
  · apply disjoint_left.mpr
    intro l h g
    exact Nat.zero_ne_one ((mem_paths.mp h).2.1.symm.trans (mem_paths.mp g).2.1)

theorem convolution (hq : 0 < q) (ht : 0 < t) (n : ℕ) :
    B q t n = ∑ k ∈ range (n + 1), A q t k *
      ((if n - k = 0 then 1 else 0) + B q 1 (n - k)) := by
  rw [B, first_partition hq ht]
  change ((range (n + 1)).biUnion fun i => (pairs q t n i).image glue).card = _
  rw [card_groups (range (n + 1)) (pairs q t n) glue]
  · simp only [pairs, card_product, card_rest, A]
  · rintro i j ⟨a,b⟩ ⟨c,d⟩ hp hr he
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨hc, hd⟩ := mem_product.mp hr
    change a ++ b = c ++ d at he
    change a ∈ blocks q t i at ha
    change c ∈ blocks q t j at hc
    change b ∈ rest q (n - i) at hb
    change d ∈ rest q (n - j) at hd
    have hac : a = c := by
      rw [← recover_left ht ha hb, he, recover_left ht hc hd]
    subst c
    have hbd := List.append_cancel_left he
    subst d
    exact ⟨(mem_blocks.mp ha).1.2.2.symm.trans (mem_blocks.mp hc).1.2.2, rfl⟩

/-- Separate the term in which there is no further departure from 1. -/
theorem renewal (hq : 0 < q) (ht : 0 < t) (n : ℕ) :
    B q t n = A q t n + ∑ k ∈ range (n + 1), A q t k * B q 1 (n - k) := by
  rw [convolution hq ht]
  simp only [Nat.mul_add, sum_add_distrib]
  congr 1
  rw [sum_range_succ]
  have hz : ∑ k ∈ range n, A q t k * (if n - k = 0 then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    rw [if_neg (by omega), Nat.mul_zero]
  rw [hz]
  simp

theorem first_return (hq : 0 < q) (n : ℕ) :
    B q 1 n = R q n + ∑ k ∈ range (n + 1), R q k * B q 1 (n - k) :=
  renewal hq Nat.one_pos n

theorem first_visit (hq : 0 < q) (ht : 2 ≤ t) (n : ℕ) :
    B q t n = H q t n + ∑ k ∈ range (n + 1), H q t k * B q 1 (n - k) := by
  simpa only [H, if_neg (show t ≠ 1 by omega)] using
    (renewal hq (show 0 < t by omega) n)

@[simp] theorem R_zero (q : ℕ) : R q 0 = 0 := by
  have he : paths q 1 0 = ∅ := card_eq_zero.mp (B_lt (by decide : 0 < 1))
  simp [R, A, blocks, he]

end FixFree.ReturnPaths


end
