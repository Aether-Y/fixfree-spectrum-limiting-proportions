module

public import FixFree.ConvAlg

@[expose] public section

namespace FixFree
open Filter

/-- Tail coefficients telescope the renewal denominator.
The zeroth coefficient of the return law is zero. -/
theorem tail_renewal {R U A : ℕ → ℝ} 
    (h : ∀ n, U n = A n + conv R U n) (n : ℕ) :
    conv (fun i => 1-total R i) U n = total A n := by
  have hp (n : ℕ) : conv (fun _ => 1) U n = total U n := by
    rw [conv_comm,total_eq_conv_one]
  have hu := congrArg (fun X : ℕ → ℝ => total X n) (funext h)
  have hs : total (fun n => A n + conv R U n) n =
      total A n + total (conv R U) n := by simp [total, Finset.sum_add_distrib]
  have hd : conv (fun i => 1-total R i) U n =
      total U n - total (conv R U) n := by
    calc
      _ = conv (fun _ => 1) U n - conv (total R) U n := by
        simp only [conv,sub_mul,Finset.sum_sub_distrib]
      _ = _ := by rw [hp,conv_total_left]
  change total U n = total (fun n => A n + conv R U n) n at hu
  rw [hs] at hu
  rw [hd,hu,add_sub_cancel_right]

end FixFree



end
