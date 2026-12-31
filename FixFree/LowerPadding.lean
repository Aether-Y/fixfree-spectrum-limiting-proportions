module

public import FixFree.OneCriterion

@[expose] public section


namespace FixFree

/-- Append zero coordinates to place a shorter head at a chosen denominator depth. -/
def zeroPad (s : ℕ) (ν : List ℕ) : List ℕ :=
  ν ++ List.replicate (s - ν.length) 0

@[simp] theorem zeroPad_length {s : ℕ} {ν : List ℕ}
    (hν : ν.length ≤ s) : (zeroPad s ν).length = s := by
  simp [zeroPad]
  omega

theorem scaledMass_zeroPad {q s : ℕ} (ν : List ℕ) :
    scaledMass q (zeroPad s ν) = scaledMass q ν * q ^ (s - ν.length) := by
  simp [zeroPad, scaledMass_append, scaled_zeros]

/-- A fixed-depth universal lower-head hypothesis covers every shorter finite
spectrum whose mass remains strictly below the target after padding. -/
theorem allLowerHeadsRealizable.of_shorter
    {q a s r : ℕ} (hAll : allLowerHeadsRealizable q a s)
    {ν : List ℕ} (hνlen : ν.length = r) (hrs : r ≤ s)
    (hmass : scaledMass q ν * q ^ (s - r) < a) :
    realizes q false (ν, []) := by
  let νpad := zeroPad s ν
  have hpadlen : νpad.length = s := by
    dsimp [νpad]
    exact zeroPad_length (by omega)
  have hpadmass : scaledMass q νpad < a := by
    rw [scaledMass_zeroPad, hνlen]
    exact hmass
  have hreal : realizes q false (νpad, []) :=
    hAll νpad ⟨hpadlen, hpadmass⟩
  apply hreal.of_prefix (u := (ν, []))
  dsimp [νpad, zeroPad]
  exact ⟨List.replicate (s - ν.length) 0, by simp⟩
/-- An infeasible shorter spectrum below the target also forces f<1 after
padding it to the fixed denominator depth. -/
theorem infeasible_shorter_spectrum_forces_lt_one
    {q a s r : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hs : a < q^s)
    {ν : List ℕ} (hνlen : ν.length = r) (hrs : r ≤ s)
    (hmass : scaledMass q ν * q ^ (s - r) < a)
    (hνbad : ¬ realizes q false (ν, []))
    {θ f p : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hf : f ≤ 1)
    (hrates : spectrumRates q a s f p θ) : f < 1 := by
  let νpad := zeroPad s ν
  have hpadlen : νpad.length = s := by
    dsimp [νpad]
    exact zeroPad_length (by omega)
  have hpadmass : scaledMass q νpad < a := by
    rw [scaledMass_zeroPad, hνlen]
    exact hmass
  have hpadbad : ¬ realizes q false (νpad, []) := by
    intro hpad
    apply hνbad
    apply hpad.of_prefix (u := (ν, []))
    dsimp [νpad, zeroPad]
    exact ⟨List.replicate (s - ν.length) 0, by simp⟩
  exact infeasible_head_forces_lt_one hq ha hs νpad hpadlen hpadmass
    hpadbad hθ hθ1 hf hrates

end FixFree










end
