module

public import FixFree.Paths
public import FixFree.Words
public import FixFree.Ratios

@[expose] public section


namespace FixFree
open Finset
noncomputable section
open scoped Classical

abbrev Spec := List ℕ × List ℕ
def size (v : Spec) := (v.1 ++ v.2).sum
def admissible (q a s : ℕ) (v : Spec) :=
  v.1.length = s ∧ FixedSpectrum q a v.1 v.2

/-- Exactly one coordinate for each positive word length, padded on the right. -/
def realizes (q : ℕ) (pal : Bool) (v : Spec) : Prop :=
  ∃ C : Finset (List (Fin q)), [] ∉ C ∧ FixFree (fun w => w ∈ C) ∧
    (pal = true → Palindromic (fun w => w ∈ C)) ∧
    ∀ i : ℕ, (C.filter (fun w => w.length = i+1)).card =
      (v.1 ++ v.2)[i]?.getD 0

def box (m : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => insert [] ((range (m+1) ×ˢ box m n).image (fun p => p.1 :: p.2))

lemma mem_box {l : List ℕ} {m n : ℕ} (hl : l.length ≤ n) (hm : l.sum ≤ m) :
    l ∈ box m n := by
  induction n generalizing l with
  | zero => simp at hl; simp [hl, box]
  | succ n ih =>
    cases l with
    | nil => simp [box]
    | cons a t =>
      rw [List.length_cons] at hl
      rw [List.sum_cons] at hm
      exact mem_insert_of_mem (mem_image.mpr ⟨(a,t),
        mem_product.mpr ⟨mem_range.mpr (by simp; omega), ih (l := t) (by omega) (by omega)⟩, rfl⟩)

variable {q a s m : ℕ} {v : Spec}

theorem size_budget (hq : 2 ≤ q) (hv : admissible q a s v) :
    ∃ w, size v + (q-1)*initialWeight q v.1 = a + (q-1)*w := by
  obtain ⟨hb,hp,hs,hr⟩ := hv.2.toPath hq
  refine ⟨(residuals q (a - scaledMass q v.1) v.2).sum, ?_⟩
  have h := hp.total_budget (ν := v.1) (a := a) hq (by omega)
  rw [hr] at h
  exact h

def spectra (q a s m : ℕ) : Finset Spec :=
  (box m s ×ˢ box m (s+m+a)).filter (fun v => admissible q a s v ∧ size v ≤ m)

theorem mem_spectra (hq : 2 ≤ q) :
    v ∈ spectra q a s m ↔ admissible q a s v ∧ size v ≤ m := by
  rw [spectra, mem_filter, and_iff_right_iff_imp]
  rintro ⟨hv,hm⟩
  have hsum := hm
  unfold size at hsum
  rw [List.sum_append] at hsum
  have h := hv.2.length_bound hq (Nat.le_max_left a m) (hm.trans (Nat.le_max_right a m))
  rw [List.length_append] at h
  have ha := (hv.2.toPath hq).1
  have hw := Nat.div_le_self (scaledMass q v.1 - v.1.sum) (q-1)
  unfold initialWeight at h
  have hd := Nat.div_le_self (max a m-a) (q-1)
  exact mem_product.mpr ⟨mem_box hv.1.le (by omega),mem_box (by omega) (by omega)⟩

def cumulativeSet (q a s : ℕ) (b : Spec → Prop) (m : ℕ) :=
  (spectra q a s m).filter b

def exactSet (q a s : ℕ) (b : Spec → Prop) (m : ℕ) :=
  (cumulativeSet q a s b m).filter (fun v => size v = m)

def cumulativeCount (q a s : ℕ) (b : Spec → Prop) (m : ℕ) : ℝ :=
  (cumulativeSet q a s b m).card

def exactCount (q a s : ℕ) (b : Spec → Prop) (m : ℕ) : ℝ :=
  (exactSet q a s b m).card

theorem mem_cum (hq : 2 ≤ q) {b : Spec → Prop} :
    v ∈ cumulativeSet q a s b m ↔ (admissible q a s v ∧ size v ≤ m) ∧ b v := by
  simp only [cumulativeSet, mem_filter, mem_spectra hq]

theorem mem_exact (hq : 2 ≤ q) {b : Spec → Prop} :
    v ∈ exactSet q a s b m ↔ admissible q a s v ∧ size v = m ∧ b v := by
  rw [exactSet, mem_filter, mem_cum hq]
  exact ⟨fun ⟨⟨⟨h,_⟩,p⟩,e⟩ => ⟨h,e,p⟩, fun ⟨h,e,p⟩ => ⟨⟨⟨h,e.le⟩,p⟩,e⟩⟩

end
end FixFree



end
