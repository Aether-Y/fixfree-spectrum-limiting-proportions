module

public import FixFree.Concrete
public import FixFree.ReturnPaths

@[expose] public section


namespace FixFree
open Finset ReturnPaths
noncomputable section
open scoped Classical
def heads (q a s : ℕ) :=
  (box a s).filter (fun ν => ν.length = s ∧ scaledMass q ν ≤ a)

variable {q a s n : ℕ} {ν xs : List ℕ}
lemma mem_heads (hq : 2 ≤ q) :
    ν ∈ heads q a s ↔ ν.length = s ∧ scaledMass q ν ≤ a := by
  rw [heads,mem_filter,and_iff_right_iff_imp]
  intro h
  have := initialWeight_exact hq ν
  exact mem_box h.1.le (by omega)

def fiber (q a n : ℕ) (b : Spec → Prop) (ν : List ℕ) :=
  (paths q (a-scaledMass q ν) (n+initialWeight q ν)).filter
    (fun xs => b (ν,pathCounts q xs))

def encode (q : ℕ) (p : (_ν : List ℕ) × List ℕ) : Spec := (p.1,pathCounts q p.2)

theorem fiber_card (hq : 2 ≤ q) (b : Spec → Prop) (a s n : ℕ) :
    exactCount q a s b (grid q a n) =
      ∑ ν ∈ heads q a s, ((fiber q a n b ν).card : ℝ) := by
  have eq : ((heads q a s).sigma (fiber q a n b)).card =
      (exactSet q a s b (grid q a n)).card := by
    apply card_bij (fun p _ => encode q p)
    · rintro ⟨ν,xs⟩ h
      obtain ⟨hν,hxs⟩ := mem_sigma.mp h
      obtain ⟨hl,ha⟩ := (mem_heads hq).mp hν
      obtain ⟨hx,hb⟩ := mem_filter.mp hxs
      obtain ⟨hv,hs,hw⟩ := mem_paths.mp hx
      have he : scaledMass q ν + startState xs = a := by dsimp at *; omega
      refine (mem_exact hq).mpr ⟨⟨hl,(hv.toSpectrum hq he).1⟩,?_,hb⟩
      have ht := hv.total_budget hq he
      rw [hw,Nat.mul_add] at ht
      simp only [size,encode,grid]
      dsimp at ht; omega
    · rintro ⟨ν,xs⟩ h ⟨μ,ys⟩ g e
      simp only [encode, Prod.mk.injEq] at e
      obtain ⟨rfl,e⟩ := e
      obtain ⟨hx,sx,_⟩ := mem_paths.mp (mem_filter.mp (mem_sigma.mp h).2).1
      obtain ⟨hy,sy,_⟩ := mem_paths.mp (mem_filter.mp (mem_sigma.mp g).2).1
      have ex := (recoverCounts hq hx).2.2
      have ey := (recoverCounts hq hy).2.2
      dsimp at *
      rw [e,sx,←sy,ey] at ex
      rw [ex]
    · rintro ⟨ν,ns⟩ h
      obtain ⟨⟨hl,hv⟩,he,hb⟩ := (mem_exact hq).mp h
      obtain ⟨ha,hx,hs,hr⟩ := hv.toPath hq
      dsimp [size,grid] at *
      refine ⟨⟨ν,residuals q (a-scaledMass q ν) ns⟩,?_,by simp [encode,hr]⟩
      refine mem_sigma.mpr ⟨(mem_heads hq).mpr ⟨hl,ha⟩,mem_filter.mpr
        ⟨mem_paths.mpr ⟨hx,hs,?_⟩,by simpa only [hr] using hb⟩⟩
      have ht := hx.total_budget (ν:=ν) (a:=a) hq (by omega)
      rw [hr,he] at ht
      dsimp only
      apply Nat.mul_left_cancel (show 0 < q-1 by omega)
      rw [Nat.mul_add]
      omega
  rw [exactCount,←eq,card_sigma,Nat.cast_sum]

theorem unrestricted_card (hq : 2 ≤ q) (a s n : ℕ) :
    exactCount q a s anySpec (grid q a n) =
      ∑ ν ∈ heads q a s, (B q (a-scaledMass q ν) (n+initialWeight q ν) : ℝ) := by
  rw [fiber_card hq]
  apply Finset.sum_congr rfl
  intro ν _
  simp only [fiber, B]
  congr 2
  exact Finset.filter_true_of_mem (fun _ _ => trivial)
end
end FixFree



end
