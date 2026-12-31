module

public import FixFree.Model
public import FixFree.Transfer

@[expose] public section


namespace FixFree
open Finset Filter
noncomputable section
variable {q a s m n : ℕ} {v : Spec}

def grid (q a n : ℕ) := a + (q-1)*n

lemma grid_strict (hq : 2 ≤ q) : StrictMono (grid q a) :=
  fun _ _ h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (by omega)) _

theorem on_grid (hq : 2 ≤ q) (hv : admissible q a s v) (ha : a ≤ size v) :
    ∃ j, size v = grid q a j := by
  obtain ⟨w,hw⟩ := size_budget hq hv
  refine ⟨w-initialWeight q v.1, ?_⟩
  rw [grid,Nat.mul_sub]
  omega

theorem grid_step (hq : 2 ≤ q) (b : Spec → Prop) :
    cumulativeSet q a s b (grid q a (n+1)) =
      cumulativeSet q a s b (grid q a n) ∪ exactSet q a s b (grid q a (n+1)) := by
  ext v
  rw [mem_union, mem_cum hq, mem_cum hq, mem_exact hq]
  have hlt := grid_strict (a:=a) hq (Nat.lt_succ_self n)
  constructor
  · rintro ⟨⟨hv,hu⟩,hb⟩
    by_cases he : size v ≤ grid q a n
    · exact Or.inl ⟨⟨hv,he⟩,hb⟩
    obtain ⟨j,hj⟩ := on_grid hq hv (by unfold grid at he; omega)
    have h1 := (grid_strict (a:=a) hq).le_iff_le.mp (hj ▸ hu : grid q a j ≤ _)
    have h2 : n < j := (grid_strict (a:=a) hq).lt_iff_lt.mp (by omega)
    exact Or.inr ⟨hv,by rwa [show n+1 = j by omega],hb⟩
  · rintro (⟨⟨hv,hl⟩,hb⟩|⟨hv,he,hb⟩)
    · exact ⟨⟨hv,hl.trans hlt.le⟩,hb⟩
    · exact ⟨⟨hv,he.le⟩,hb⟩

def layer (q a s : ℕ) (b : Spec → Prop) (n : ℕ) :=
  if n = 0 then cumulativeCount q a s b a else exactCount q a s b (grid q a n)

theorem total_grid (hq : 2 ≤ q) (b : Spec → Prop) (n : ℕ) :
    total (layer q a s b) n = cumulativeCount q a s b (grid q a n) := by
  induction n with
  | zero => simp [total,layer,grid]
  | succ n ih =>
    have h : Disjoint (cumulativeSet q a s b (grid q a n))
        (exactSet q a s b (grid q a (n+1))) := by
      rw [disjoint_left]
      intro v hv he
      have hu := ((mem_cum hq).mp hv).1.2
      rw [((mem_exact hq).mp he).2.1] at hu
      exact (grid_strict hq (Nat.lt_succ_self n)).not_ge hu
    unfold total at *
    rw [sum_range_succ,ih,layer,if_neg (Nat.succ_ne_zero _)]
    unfold cumulativeCount exactCount
    rw [grid_step hq,card_union_of_disjoint h,Nat.cast_add]

def budget (q a m : ℕ) := (m-a)/(q-1)

theorem total_budget_count (hq : 2 ≤ q) (hm : a ≤ m) (b : Spec → Prop) :
    total (layer q a s b) (budget q a m) = cumulativeCount q a s b m := by
  rw [total_grid hq]
  suffices cumulativeSet q a s b (grid q a (budget q a m)) = cumulativeSet q a s b m by
    unfold cumulativeCount; rw [this]
  ext v
  rw [mem_cum hq,mem_cum hq]
  constructor
  · rintro ⟨⟨hv,hl⟩,hb⟩
    have := Nat.mul_div_le (m-a) (q-1)
    unfold grid budget at hl
    exact ⟨⟨hv,by omega⟩,hb⟩
  · rintro ⟨⟨hv,hl⟩,hb⟩
    refine ⟨⟨hv,?_⟩,hb⟩
    by_cases ha : size v ≤ a
    · unfold grid; omega
    obtain ⟨j,hj⟩ := on_grid hq hv (by omega)
    rw [hj,(grid_strict hq).le_iff_le,budget,Nat.le_div_iff_mul_le (by omega),Nat.mul_comm]
    unfold grid at hj; omega

end
end FixFree


end
