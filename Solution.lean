module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Matrix.Mul
import FixFree

/-!
# Palomar Solution Surface: Fix-Free and Symmetric Prefix Spectrum Proportions

Complete proofs matching every definition and theorem signature in `Challenge.lean`
with zero `sorry`, zero `native_decide`, and standard axioms only.
-/

@[expose] public section

namespace FixFreeSpec

open Finset Filter Topology
open scoped Classical
noncomputable section

abbrev Word (α : Type*) := List α
abbrev Code (α : Type*) := Word α → Prop

def Palindrome {α : Type*} (x : Word α) : Prop := x.reverse = x
def Palindromic {α : Type*} (C : Code α) : Prop := ∀ ⦃x⦄, C x → Palindrome x
def PrefixFree {α : Type*} (C : Code α) : Prop :=
  ∀ ⦃x y⦄, C x → C y → x <+: y → x = y
def SuffixFree {α : Type*} (C : Code α) : Prop :=
  ∀ ⦃x y⦄, C x → C y → x <:+ y → x = y
def FixFreeCode {α : Type*} (C : Code α) : Prop := PrefixFree C ∧ SuffixFree C

def scaledMass (q : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => n * q ^ ns.length + scaledMass q ns

def Trimmed : List Nat → Prop
  | [] => True
  | n :: ns => (0 < n ∨ ns ≠ []) ∧ Trimmed ns

def FixedSpectrum (q a : Nat) (ν ns : List Nat) : Prop :=
  Trimmed ns ∧ scaledMass q (ν ++ ns) = a * q ^ ns.length

abbrev Spec := List ℕ × List ℕ

def size (v : Spec) : ℕ := (v.1 ++ v.2).sum

def admissible (q a s : ℕ) (v : Spec) : Prop :=
  v.1.length = s ∧ FixedSpectrum q a v.1 v.2

def realizes (q : ℕ) (pal : Bool) (v : Spec) : Prop :=
  ∃ C : Finset (List (Fin q)), [] ∉ C ∧ FixFreeCode (fun w => w ∈ C) ∧
    (pal = true → Palindromic (fun w => w ∈ C)) ∧
    ∀ i : ℕ, (C.filter (fun w => w.length = i + 1)).card =
      (v.1 ++ v.2)[i]?.getD 0

def box (m : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => insert [] ((range (m + 1) ×ˢ box m n).image (fun p => p.1 :: p.2))

def spectra (q a s m : ℕ) : Finset Spec :=
  (box m s ×ˢ box m (s + m + a)).filter (fun v => admissible q a s v ∧ size v ≤ m)

def cumulativeSet (q a s : ℕ) (b : Spec → Prop) (m : ℕ) : Finset Spec :=
  (spectra q a s m).filter b

def exactSet (q a s : ℕ) (b : Spec → Prop) (m : ℕ) : Finset Spec :=
  (cumulativeSet q a s b m).filter (fun v => size v = m)

def cumulativeCount (q a s : ℕ) (b : Spec → Prop) (m : ℕ) : ℝ :=
  (cumulativeSet q a s b m).card

def exactCount (q a s : ℕ) (b : Spec → Prop) (m : ℕ) : ℝ :=
  (exactSet q a s b m).card

def anySpec (_ : Spec) : Prop := True
def grid (q a n : ℕ) : ℕ := a + (q - 1) * n
def budget (q a m : ℕ) : ℕ := (m - a) / (q - 1)

def previousExact (q a s : ℕ) (b : Spec → Prop) (m : ℕ) : ℝ :=
  exactCount q a s b (grid q a (budget q a m))

def ExpApprox (x : ℕ → ℝ) (a r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |x n - a| ≤ C * r ^ n

def Rates (D F P : ℕ → ℝ) (f p r : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < D n ∧ 0 < F n) ∧
  ExpApprox (fun n => F n / D n) f r ∧
  ExpApprox (fun n => P n / D n) p r ∧
  ExpApprox (fun n => P n / F n) (p / f) r

def spectrumRates (q a s : ℕ) (f p θ : ℝ) : Prop :=
  Rates (cumulativeCount q a s anySpec) (cumulativeCount q a s (realizes q false))
    (cumulativeCount q a s (realizes q true)) f p θ ∧
  Rates (previousExact q a s anySpec) (previousExact q a s (realizes q false))
    (previousExact q a s (realizes q true)) f p θ

def coreRatio (q a s : ℕ) (m : ℕ) : ℝ :=
  exactCount q a s (realizes q false) m / exactCount q a s anySpec m

def exactUnit (q a s : ℕ) : Prop :=
  Tendsto (fun n => coreRatio q a s (grid q a n)) atTop (𝓝 1)

def cumUnit (q a s : ℕ) : Prop :=
  Tendsto (fun m => cumulativeCount q a s (realizes q false) m /
    cumulativeCount q a s anySpec m) atTop (𝓝 (1 : ℝ))

def strictBelow (q a s : ℕ) : Prop :=
  ∀ v : List ℕ, scaledMass q v * q ^ s < a * q ^ v.length → realizes q false (v, [])

def strictThreeQuarters (q : ℕ) : Prop :=
  ∀ v : List ℕ, 4 * scaledMass q v < 3 * q ^ v.length → realizes q false (v, [])

def wordsAt (q n : ℕ) : Finset (List (Fin q)) :=
  (univ : Finset (Fin n → Fin q)).image List.ofFn

def FirstPal {q : ℕ} (a : Fin q) : Code (Fin q) := fun w =>
  [a] <+: w ∧ 2 ≤ w.length ∧ Palindrome w ∧
    ∀ u, u <+: w → 2 ≤ u.length → u.length < w.length → ¬ Palindrome u

def firstPalAt {q : ℕ} (a : Fin q) (j : ℕ) : Finset (Word (Fin q)) :=
  (wordsAt q j).filter (FirstPal a)

def Bq (q : ℕ) (a : Fin q) : ℝ :=
  ∑' j : ℕ, ((firstPalAt a j).card : ℝ) * (q : ℝ) ^ (-(j : ℤ))

def palCapacity (q k : ℕ) (a : Fin q) : ℝ :=
  (k : ℝ) / q + ((q - k : ℕ) : ℝ) * Bq q a

def paths (q t n : ℕ) : Finset (List ℕ) :=
  if t = 0 then if n = 0 then {[]} else ∅
  else if _h : 0 < t ∧ t ≤ n then
    (range (q * t + 1)).biUnion fun u => (paths q u (n - t)).image (List.cons t)
  else ∅
termination_by n
decreasing_by omega

def pathCount (q t n : ℕ) : ℕ := (paths q t n).card

def blocks (q t n : ℕ) : Finset (List ℕ) :=
  (paths q t n).filter fun x => 1 ∉ x.tail

def returnCount (q n : ℕ) : ℕ := (blocks q 1 n).card

-- Definitional bridges between `FixFreeSpec` and `FixFree`
private theorem scaledMass_eq (q : ℕ) (l : List ℕ) :
    scaledMass q l = FixFree.scaledMass q l := by
  induction l with
  | nil => rfl
  | cons n ns ih => simp [scaledMass, FixFree.scaledMass, ih]

private theorem trimmed_eq (l : List ℕ) : Trimmed l ↔ FixFree.Trimmed l := by
  induction l with
  | nil => rfl
  | cons n ns ih => simp [Trimmed, FixFree.Trimmed, ih]

private theorem box_eq (m n : ℕ) : box m n = FixFree.box m n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [box, FixFree.box, ih]

private theorem spectra_eq (q a s m : ℕ) : spectra q a s m = FixFree.spectra q a s m := by
  unfold spectra FixFree.spectra
  rw [box_eq, box_eq]
  congr 1
  funext v
  simp only [admissible, FixFree.admissible, FixedSpectrum, FixFree.FixedSpectrum,
    trimmed_eq, scaledMass_eq, size, FixFree.size]

private theorem anySpec_eq : anySpec = FixFree.anySpec := rfl
private theorem size_eq : size = FixFree.size := rfl
private theorem realizes_eq (q : ℕ) (pal : Bool) : realizes q pal = FixFree.realizes q pal := rfl

private theorem cumulativeCount_eq (q a s : ℕ) (b : Spec → Prop) (m : ℕ) :
    cumulativeCount q a s b m = FixFree.cumulativeCount q a s b m := by
  simp only [cumulativeCount, FixFree.cumulativeCount, cumulativeSet, FixFree.cumulativeSet,
    spectra_eq]

private theorem cumulativeCount_fun_eq (q a s : ℕ) (b : Spec → Prop) :
    cumulativeCount q a s b = FixFree.cumulativeCount q a s b :=
  funext (cumulativeCount_eq q a s b)

private theorem exactCount_eq (q a s : ℕ) (b : Spec → Prop) (m : ℕ) :
    exactCount q a s b m = FixFree.exactCount q a s b m := by
  simp only [exactCount, FixFree.exactCount, exactSet, FixFree.exactSet,
    cumulativeSet, FixFree.cumulativeSet, spectra_eq, size_eq]

private theorem previousExact_eq (q a s : ℕ) (b : Spec → Prop) (m : ℕ) :
    previousExact q a s b m = FixFree.previousExact q a s b m := by
  simp only [previousExact, FixFree.previousExact, exactCount_eq, grid, FixFree.grid,
    budget, FixFree.budget]

private theorem spectrumRates_eq (q a s : ℕ) (f p θ : ℝ) :
    spectrumRates q a s f p θ ↔ FixFree.spectrumRates q a s f p θ := by
  have hc1 : cumulativeCount q a s anySpec = FixFree.cumulativeCount q a s FixFree.anySpec := by
    funext m; exact cumulativeCount_eq q a s anySpec m
  have hc2 : cumulativeCount q a s (realizes q false) =
      FixFree.cumulativeCount q a s (FixFree.realizes q false) := by
    funext m; exact cumulativeCount_eq q a s (realizes q false) m
  have hc3 : cumulativeCount q a s (realizes q true) =
      FixFree.cumulativeCount q a s (FixFree.realizes q true) := by
    funext m; exact cumulativeCount_eq q a s (realizes q true) m
  have hp1 : previousExact q a s anySpec = FixFree.previousExact q a s FixFree.anySpec := by
    funext m; exact previousExact_eq q a s anySpec m
  have hp2 : previousExact q a s (realizes q false) =
      FixFree.previousExact q a s (FixFree.realizes q false) := by
    funext m; exact previousExact_eq q a s (realizes q false) m
  have hp3 : previousExact q a s (realizes q true) =
      FixFree.previousExact q a s (FixFree.realizes q true) := by
    funext m; exact previousExact_eq q a s (realizes q true) m
  simp only [spectrumRates, FixFree.spectrumRates, Rates, FixFree.Rates,
    ExpApprox, FixFree.ExpApprox, hc1, hc2, hc3, hp1, hp2, hp3]

private theorem cumUnit_eq (q a s : ℕ) : cumUnit q a s ↔ FixFree.cumUnit q a s := by
  simp only [cumUnit, FixFree.cumUnit, cumulativeCount_eq, anySpec_eq, realizes_eq]

private theorem exactUnit_eq (q a s : ℕ) : exactUnit q a s ↔ FixFree.exactUnit q a s := by
  simp only [exactUnit, FixFree.exactUnit, coreRatio, FixFree.coreRatio,
    exactCount_eq, anySpec_eq, realizes_eq, grid, FixFree.grid]

private theorem strictBelow_eq (q a s : ℕ) : strictBelow q a s ↔ FixFree.strictBelow q a s := by
  simp only [strictBelow, FixFree.strictBelow, scaledMass_eq, realizes_eq]

private theorem strictThreeQuarters_eq (q : ℕ) :
    strictThreeQuarters q ↔ FixFree.strictThreeQuarters q := by
  simp only [strictThreeQuarters, FixFree.strictThreeQuarters, scaledMass_eq, realizes_eq]

private theorem paths_eq (q t n : ℕ) : paths q t n = FixFree.ReturnPaths.paths q t n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rw [paths.eq_def, FixFree.ReturnPaths.paths.eq_def]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · congr 1
      funext u
      rw [ih (n - t) (by omega)]
    · rfl

private theorem pathCount_eq (q t n : ℕ) : pathCount q t n = FixFree.ReturnPaths.B q t n := by
  simp only [pathCount, FixFree.ReturnPaths.B, paths_eq]

private theorem returnCount_eq (q n : ℕ) : returnCount q n = FixFree.ReturnPaths.R q n := by
  simp only [returnCount, FixFree.ReturnPaths.R, FixFree.ReturnPaths.A,
    blocks, FixFree.ReturnPaths.blocks, paths_eq]

private theorem Bq_eq (q : ℕ) (a : Fin q) : Bq q a = FixFree.Bq q a := by
  have hfp : FirstPal (q := q) a = FixFree.FirstPal a := rfl
  simp only [Bq, FixFree.Bq, firstPalAt, FixFree.firstPalAt, wordsAt, FixFree.wordsAt, hfp]

private theorem palCapacity_eq (q k : ℕ) (a : Fin q) :
    palCapacity q k a = FixFree.palCapacity q k a := by
  simp only [palCapacity, FixFree.palCapacity, Bq_eq]

/-- Theorem 1.1 (part 1): Simultaneous exponential convergence and strict separation
`0 ≤ p < f ≤ 1` for cumulative and exact-size spectrum proportions. -/
theorem main_rates {q : ℕ} (hq : 2 ≤ q) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ a s : ℕ, 0 < a → a < q ^ s →
      ∃ f p : ℝ, 0 ≤ p ∧ p < f ∧ f ≤ 1 ∧ spectrumRates q a s f p θ := by
  obtain ⟨θ, h1, h2, hall⟩ := FixFree.main_rates hq
  refine ⟨θ, h1, h2, fun a s ha hs => ?_⟩
  obtain ⟨f, p, hp, hpf, hf, hr⟩ := hall a s ha hs
  exact ⟨f, p, hp, hpf, hf, (spectrumRates_eq q a s f p θ).mpr hr⟩

/-- Theorem 1.1 (part 2): Residue-class limits and half-Kraft full density `κ ≤ 1/2 → f = 1`. -/
theorem paper_main_residue_limits {q : ℕ} (hq : 2 ≤ q) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ a s : ℕ, 0 < a → a < q ^ s →
      ∃ f p : ℝ, 0 < f ∧ 0 ≤ p ∧ p ≤ f ∧ f ≤ 1 ∧
        (Tendsto (fun m => cumulativeCount q a s (realizes q false) m /
          cumulativeCount q a s anySpec m) atTop (𝓝 f)) ∧
        (Tendsto (fun m => cumulativeCount q a s (realizes q true) m /
          cumulativeCount q a s anySpec m) atTop (𝓝 p)) ∧
        (Tendsto (fun m => cumulativeCount q a s (realizes q true) m /
          cumulativeCount q a s (realizes q false) m) atTop (𝓝 (p / f))) ∧
        (∀ r₀ : ℕ,
          Tendsto (fun n => cumulativeCount q a s (realizes q false)
            ((q - 1) * n + r₀) /
            cumulativeCount q a s anySpec ((q - 1) * n + r₀)) atTop (𝓝 f) ∧
          Tendsto (fun n => cumulativeCount q a s (realizes q true)
            ((q - 1) * n + r₀) /
            cumulativeCount q a s anySpec ((q - 1) * n + r₀)) atTop (𝓝 p) ∧
          Tendsto (fun n => cumulativeCount q a s (realizes q true)
            ((q - 1) * n + r₀) /
            cumulativeCount q a s (realizes q false) ((q - 1) * n + r₀))
            atTop (𝓝 (p / f))) ∧
        (2 * a ≤ q ^ s → f = 1) := by
  simpa only [cumulativeCount_eq, anySpec_eq, realizes_eq] using
    FixFree.paper_main_residue_limits hq

/-- Theorem 1.2(i): General q-ary pointwise full-density criterion. -/
theorem full_density_criterion {q a s : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q ^ s) :
    (cumUnit q a s ↔ strictBelow q a s) ∧
    (exactUnit q a s ↔ strictBelow q a s) := by
  simpa only [cumUnit_eq, exactUnit_eq, strictBelow_eq] using
    FixFree.full_density_criterion hq ha hs

/-- Theorem 1.2(ii): General q-ary equivalence with the strict 3/4 conjecture,
including the single-endpoint collapse for every even alphabet size `q`. -/
theorem qary_three_quarters_criterion {q : ℕ} (hq : 2 ≤ q) :
    (strictThreeQuarters q ↔
      ∀ a s : ℕ, 0 < a → 4 * a < 3 * q ^ s → cumUnit q a s ∧ exactUnit q a s) ∧
    (Even q →
      (strictThreeQuarters q ↔
        cumUnit q (3 * (q / 2) ^ 2) 2 ∧ exactUnit q (3 * (q / 2) ^ 2) 2)) := by
  simpa only [strictThreeQuarters_eq, cumUnit_eq, exactUnit_eq] using
    FixFree.qary_three_quarters_criterion hq

/-- Theorem 1.2(iii): Strict rate loss above 3/4 for every alphabet size `q ≥ 2`. -/
theorem strict_loss_above_three_quarters {q a s : ℕ} (hq : 2 ≤ q)
    (ha : 0 < a) (hs : a < q ^ s) (hgt : 3 * q ^ s < 4 * a) :
    ¬ cumUnit q a s ∧ ¬ exactUnit q a s := by
  simpa only [cumUnit_eq, exactUnit_eq] using
    FixFree.strict_loss_above_three_quarters hq ha hs hgt

/-- Theorem 1.3: Kraft-equality boundary uniqueness and zero limit for symmetric prefix codes. -/
theorem unit_boundary_cumulative {q : ℕ} (hq : 2 ≤ q) :
    (∀ᶠ m in atTop, cumulativeCount q q 1 (realizes q true) m = 1) ∧
    Tendsto (cumulativeCount q q 1 (realizes q false)) atTop atTop ∧
    Tendsto (fun m => cumulativeCount q q 1 (realizes q true) m /
      cumulativeCount q q 1 (realizes q false) m) atTop (𝓝 0) := by
  simpa only [cumulativeCount_fun_eq, realizes_eq] using
    FixFree.unit_boundary_cumulative hq

/-- Proposition 1.4(i): First-palindrome capacity dichotomy between `q = 2` and `q ≥ 3`. -/
theorem pal_capacity_dichotomy {q : ℕ} (hq : 2 ≤ q) (a : Fin q) :
    (q = 2 → Bq q a = 1 / 2 ∧ ∀ k ≤ 2, palCapacity q k a = 1) ∧
    (3 ≤ q → Bq q a ≤ 2 / ((q : ℝ) * (q - 1 : ℝ)) ∧ Bq q a < 1 / (q : ℝ) ∧
      ∀ k < q, palCapacity q k a < 1) := by
  simpa only [Bq_eq, palCapacity_eq] using
    FixFree.pal_capacity_dichotomy hq a

/-- Proposition 1.4(ii): Explicit Perron root enclosures for all `q ≥ 2` and `q = 2`. -/
theorem perron_root_enclosures {q : ℕ} (hq : 2 ≤ q) :
    (∃ ρ : ℝ, 1 / 2 < ρ ∧ ρ < 61 / 100 ∧ HasSum (fun n => (returnCount q n : ℝ) * ρ ^ n) 1) ∧
    (q = 2 → ∃ ρ : ℝ, 27 / 50 < ρ ∧ ρ < 61 / 100 ∧ HasSum (fun n => (returnCount 2 n : ℝ) * ρ ^ n) 1) := by
  simpa only [returnCount_eq] using FixFree.perron_root_enclosures hq

/-- Proposition 1.4(iii): Quantitative separation lower bound from the marker-wrapping injection. -/
theorem quantitative_ratio_gap
    {q a s : ℕ} {ρ r c x y z : ℝ}
    (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q ^ s)
    (hp : 0 < ρ) (hc : 0 < c) (hz : 0 < z)
    (hB : Tendsto (fun n => ρ ^ n * (pathCount q 1 n : ℝ)) atTop (𝓝 z))
    (hF : Tendsto
      (fun n => ρ ^ n * exactCount q a s (realizes q false) (grid q a n))
      atTop (𝓝 x))
    (hP : Tendsto
      (fun n => ρ ^ n * exactCount q a s (realizes q true) (grid q a n))
      atTop (𝓝 y)) :
    ∃ w : ℕ, 0 < ρ ^ w * z / c ∧ ρ ^ w * z / c ≤ x / c - y / c := by
  exact FixFree.quantitative_ratio_gap (_r := r) hq ha hs hp hc hz
    (by simpa only [pathCount_eq] using hB)
    (by simpa only [exactCount_eq, realizes_eq, grid, FixFree.grid] using hF)
    (by simpa only [exactCount_eq, realizes_eq, grid, FixFree.grid] using hP)

end
end FixFreeSpec

end
