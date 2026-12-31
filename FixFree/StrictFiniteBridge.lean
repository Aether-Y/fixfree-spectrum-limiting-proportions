module

public import FixFree.TerminalFailure

@[expose] public section


namespace FixFree

open FixFree.ReturnPaths

lemma pathCounts_take_mass_identity
    {q : ℕ} {xs : List ℕ} (hq : 2 ≤ q)
    (hv : ResidualPath q xs) (k : ℕ) (hk : k ≤ xs.length) :
    scaledMass q ((pathCounts q xs).take k) + startState (xs.drop k) =
      startState xs * q^k := by
  induction k generalizing xs with
  | zero => simp [scaledMass]
  | succ k ih =>
      cases xs with
      | nil => simp at hk
      | cons x xs =>
          obtain ⟨hx, hbound, hv'⟩ := hv
          simp only [List.length_cons] at hk
          by_cases htail : k ≤ xs.length
          · have ih' := ih hv' htail
            have hlen : ((pathCounts q xs).take k).length = k := by
              rw [List.length_take, pathCounts_length, Nat.min_eq_left htail]
            simp only [pathCounts, List.take_succ_cons, scaledMass,
              startState, List.drop_succ_cons]
            rw [hlen]
            have ih'' :
                scaledMass q ((pathCounts q xs).take k) +
                    (xs.drop k).headD 0 = xs.headD 0 * q^k := by
              simpa [startState] using ih'
            rw [add_assoc, ih'']
            have hbound' : xs.headD 0 ≤ q * x := by
              simpa [startState] using hbound
            rw [← Nat.add_mul, Nat.sub_add_cancel hbound', pow_succ]
            simp
            ring
          · have heq : k = xs.length := by omega
            subst k
            obtain ⟨ht, hmass, _⟩ := recoverCounts hq hv'
            simp only [pathCounts, List.take_succ_cons, scaledMass,
              startState, List.drop_succ_cons]
            have htake : (pathCounts q xs).take xs.length = pathCounts q xs :=
              by rw [← pathCounts_length]; exact List.take_length
            rw [htake]
            rw [hmass]
            omega


/-- A finite spectrum with the fixed initial depth and strictly positive
remaining Kraft mass. -/
def StrictLowerSpectrum (q a s : ℕ) (v : Spec) : Prop :=
  v.1.length = s ∧
    scaledMass q (v.1 ++ v.2) < a * q ^ v.2.length

/-- Every finite spectrum whose residual Kraft mass is still positive is
fix-free realizable. This is the finite-spectrum hypothesis used in the
converse direction of the extension corollary. -/
def AllStrictFiniteRealizable (q a s : ℕ) : Prop :=
  ∀ v : Spec, StrictLowerSpectrum q a s v → realizes q false v

/-- Path-restricted version of `PrefixRealizable`. Unlike the broader
predicate in `TerminalFailure`, this only quantifies over valid residual
paths and records their initial residual state. -/
def PathPrefixRealizable (q : ℕ) (ν : List ℕ) (t : ℕ) : Prop :=
  ∀ (xs : List ℕ) (k : ℕ), ResidualPath q xs → startState xs = t →
    k ≤ xs.length → 0 < startState (xs.drop k) →
    realizes q false (ν, (pathCounts q xs).take k)

/-- The strict-finite hypothesis implies realizability of every valid positive
residual continuation prefix of a fixed head. The unrestricted
`PrefixRealizable` predicate is deliberately not claimed here because it
quantifies over malformed continuation lists as well. -/
theorem allStrictFinite_to_pathPrefixRealizable
    {q a s t : ℕ} (hq : 2 ≤ q)
    {ν : List ℕ} (hνlen : ν.length = s)
    (hνmass : scaledMass q ν + t = a)
    (hAll : AllStrictFiniteRealizable q a s) :
    PathPrefixRealizable q ν t := by
  intro xs k hpath hstart hk htail
  have hid := pathCounts_take_mass_identity hq hpath k hk
  have hlen : ((pathCounts q xs).take k).length = k := by
    rw [List.length_take, pathCounts_length, Nat.min_eq_left hk]
  have hmul : (scaledMass q ν + startState xs) * q^k = a * q^k := by
    rw [hstart, hνmass]
  have hstrict : scaledMass q (ν ++ (pathCounts q xs).take k) < a * q^k := by
    rw [scaledMass_append, hlen]
    rw [Nat.add_mul] at hmul
    omega
  apply hAll (ν, (pathCounts q xs).take k)
  exact ⟨hνlen, by simpa [StrictLowerSpectrum, hlen] using hstrict⟩

end FixFree



end
