module

public import FixFree.Fibers
public import FixFree.Failure

@[expose] public section


/-! Finite first-failure coefficient identity for arbitrary prefix-closed
tests on the spectra represented by a fiber. -/

namespace FixFree

open Finset ReturnPaths

noncomputable section
open scoped Classical

/-- A test on spectra is prefix-closed when every prefix of an accepted
 spectrum is accepted. The empty continuation is included. -/
def PrefixClosedTest (q : ℕ) (b : Spec → Prop) (ν : List ℕ) : Prop :=
  b (ν, []) ∧ ∀ xs, b (ν, pathCounts q xs) →
    ∀ j, b (ν, (pathCounts q xs).take j)

/-- The first `k` continuation coordinates all pass the test. -/
def prefixPassesQ (q : ℕ) (b : Spec → Prop) (ν xs : List ℕ) (k : ℕ) : Prop :=
  ∀ j ≤ k, b (ν, (pathCounts q xs).take j)

def prefixPassesBool (q : ℕ) (b : Spec → Prop) (ν : List ℕ) :
    ℕ → List ℕ → Bool := fun k xs => decide (prefixPassesQ q b ν xs k)

/-- At each exact path weight, the accepted continuations and their unique
shortest failed prefixes partition the fiber. This is the finite coefficient
identity underlying the badseries subtraction. Zero terminal states are
retained because `paths` and `fiber` include them. -/
theorem fiber_firstFailure_coeff (q a n : ℕ) (b : Spec → Prop) (ν : List ℕ)
    (hbase : b (ν, [])) (N : ℕ) :
    ((fiber q a n b ν).toList.countP (prefixPassesBool q b ν N) +
      ((List.range N).map fun i =>
        (fiber q a n b ν).toList.countP
          (fun xs => prefixPassesBool q b ν i xs &&
            !(prefixPassesBool q b ν (i+1) xs))).sum) =
        (fiber q a n b ν).card := by
  have hstart (xs : List ℕ) (hx : xs ∈ (fiber q a n b ν).toList) :
      prefixPassesBool q b ν 0 xs = true := by
    simp only [prefixPassesBool, decide_eq_true_eq, prefixPassesQ]
    intro j hj
    have : j = 0 := by omega
    subst j
    simpa using hbase
  have hdown (i : ℕ) (xs : List ℕ)
      (h : prefixPassesBool q b ν (i+1) xs = true) :
      prefixPassesBool q b ν i xs = true := by
    simp only [prefixPassesBool, decide_eq_true_eq, prefixPassesQ] at h ⊢
    intro j hj
    exact h j (by omega)
  have hp := FixFree.firstFailurePartition
    (xs := (fiber q a n b ν).toList)
    (A := prefixPassesBool q b ν) hstart hdown N
  simpa using hp

end
end FixFree


end
