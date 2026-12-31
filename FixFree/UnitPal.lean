module

public import FixFree.Model
public import FixFree.Complete

@[expose] public section


namespace FixFree
open Finset

variable {q a s m : ℕ} {C : Finset (List (Fin q))} {v : Spec}

/-- The remaining Kraft sum after depth d, with multiplicities starting at d+1. -/
theorem kraft_tail_of_counts (hq : 0 < q) (ns : List ℕ) (d : ℕ)
    (hc : ∀ i : ℕ, (C.filter (fun w => w.length = d+i+1)).card =
      ns[i]?.getD 0) :
    ∑ w ∈ C.filter (fun w => d < w.length), ((q : ℝ) ^ w.length)⁻¹ =
      (scaledMass q ns : ℝ) / (q : ℝ) ^ (d + ns.length) := by
  induction ns generalizing d with
  | nil =>
    have he : C.filter (fun w => d < w.length) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw, hd⟩ := mem_filter.mp hw
      have hz := hc (w.length - d - 1)
      simp only [List.getElem?_nil, Option.getD_none, card_eq_zero] at hz
      exact (notMem_empty w) (hz ▸ (mem_filter.mpr ⟨hw, by omega⟩ :
        w ∈ C.filter (fun x => x.length = d + (w.length - d - 1) + 1)))
    simp [he, scaledMass]
  | cons n ns ih =>
    have hn : (C.filter (fun w => w.length = d+1)).card = n := by
      simpa using hc 0
    have ht := ih (d+1) (by
      intro i
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hc (i+1))
    have h₁ : (C.filter (fun w => d < w.length)).filter
        (fun w => w.length = d+1) = C.filter (fun w => w.length = d+1) := by
      ext w
      simp only [mem_filter, and_assoc]
      exact and_congr_right fun _ => by omega
    have h₂ : (C.filter (fun w => d < w.length)).filter
        (fun w => ¬ w.length = d+1) = C.filter (fun w => d+1 < w.length) := by
      ext w
      simp only [mem_filter, and_assoc]
      exact and_congr_right fun _ => by omega
    rw [← sum_filter_add_sum_filter_not _ (fun w => w.length = d+1), h₁, h₂, ht]
    have hs : ∑ w ∈ C.filter (fun w => w.length = d+1), ((q : ℝ) ^ w.length)⁻¹ =
        (n : ℝ) * ((q : ℝ) ^ (d+1))⁻¹ := by
      rw [← hn, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]
    rw [hs, scaledMass, List.length_cons, show d + (ns.length + 1) = d+1+ns.length by omega,
      pow_add (q : ℝ) (d+1)]
    push_cast
    have hq' : (q : ℝ) ≠ 0 := by positivity
    field_simp

/-- A realization of an admissible spectrum has its prescribed Kraft sum. -/
theorem kraft_of_admissible (hq : 0 < q) (hv : admissible q a s v) (hne : [] ∉ C)
    (hc : ∀ i : ℕ, (C.filter (fun w => w.length = i+1)).card =
      (v.1 ++ v.2)[i]?.getD 0) :
    ∑ w ∈ C, ((q : ℝ) ^ w.length)⁻¹ = (a : ℝ) / (q : ℝ) ^ s := by
  have h := kraft_tail_of_counts (C := C) hq (v.1 ++ v.2) 0 (by simpa using hc)
  have he : C.filter (fun w => 0 < w.length) = C := by
    apply filter_true_of_mem
    intro w hw
    exact List.length_pos_iff.mpr (by rintro rfl; exact hne hw)
  rw [he, hv.2.2, Nat.zero_add, List.length_append, hv.1, pow_add] at h
  rw [h]
  push_cast
  exact mul_div_mul_right _ _ (by positivity)

def letterCode (q : ℕ) : Finset (List (Fin q)) :=
  univ.image (fun x : Fin q => [x])

@[simp] theorem mem_letterCode {w : List (Fin q)} :
    w ∈ letterCode q ↔ ∃ x, w = [x] := by
  simp [letterCode, eq_comm]

theorem card_letterCode (q : ℕ) : (letterCode q).card = q := by
  unfold letterCode
  rw [card_image_of_injective _ (by intro x y h; simpa using h)]
  simp

theorem letterCode_counts (q i : ℕ) :
    ((letterCode q).filter (fun w => w.length = i+1)).card =
      [q][i]?.getD 0 := by
  cases i with
  | zero =>
    rw [filter_true_of_mem, card_letterCode]
    · rfl
    · intro w hw
      obtain ⟨x,rfl⟩ := mem_letterCode.mp hw
      rfl
  | succ i =>
    simp only [List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none, card_eq_zero]
    ext w
    simp only [mem_filter, mem_letterCode, notMem_empty, iff_false]
    rintro ⟨⟨x,rfl⟩,h⟩
    simp at h

theorem realizes_letters (q : ℕ) : realizes q true ([q], []) := by
  have hp : Palindromic (fun w => w ∈ letterCode q) := by
    intro w hw
    obtain ⟨x,rfl⟩ := mem_letterCode.mp hw
    rfl
  refine ⟨letterCode q, by simp, fixFree_of_palindromic_prefixFree hp ?_,
    fun _ => hp, letterCode_counts q⟩
  intro x y hx hy h
  obtain ⟨a,rfl⟩ := mem_letterCode.mp hx
  obtain ⟨b,rfl⟩ := mem_letterCode.mp hy
  exact h.eq_of_length rfl

theorem unit_pal_unique (hq : 2 ≤ q) (hv : admissible q q 1 v)
    (hr : realizes q true v) : v = ([q], []) := by
  obtain ⟨C,hne,hf,hp,hc⟩ := hr
  have hk := kraft_of_admissible (by omega) hv hne hc
  rw [pow_one, div_self (by positivity)] at hk
  have he : C = letterCode q := by
    ext w
    rw [mem_letterCode]
    exact palindromic_kraft_eq_one_iff_singleton hq (hp rfl) hne hf.1 hk w
  subst C
  have h := (hc 0).symm.trans (letterCode_counts q 0)
  obtain ⟨l,t⟩ := v
  obtain ⟨hl,hs⟩ := hv
  change l.length = 1 at hl
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
  change x = q at h
  subst x
  change FixedSpectrum q q [q] t at hs
  have path := (hs.toPath hq).2.1
  cases t with
  | nil => rfl
  | cons n ns => simp [residuals, scaledMass, ResidualPath] at path

theorem cumulativeSet_unit_pal (hq : 2 ≤ q) (hm : q ≤ m) :
    cumulativeSet q q 1 (realizes q true) m = {([q], [])} := by
  ext v
  rw [mem_cum hq, mem_singleton]
  constructor
  · exact fun h => unit_pal_unique hq h.1.1 h.2
  · rintro rfl
    exact ⟨⟨by simp [admissible, FixedSpectrum, Trimmed, scaledMass],
      by simpa [size] using hm⟩, realizes_letters q⟩

theorem cumulativeCount_unit_pal (hq : 2 ≤ q) (hm : q ≤ m) :
    cumulativeCount q q 1 (realizes q true) m = 1 := by
  simp [cumulativeCount, cumulativeSet_unit_pal hq hm]

end FixFree


end
