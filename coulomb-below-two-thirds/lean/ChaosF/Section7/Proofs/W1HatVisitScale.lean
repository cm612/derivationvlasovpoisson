module
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Classical Finset

/-- Fine pair U-to-W comparison, valid even when a non-visited pair
has zero relative speed; only the positive branch needs a speed
lower bound. -/
theorem w1_hat_visit_weight_generic (P : Prop) (q z v : ℝ)
    (hq : 0≤q) (hz : 0<z) (hv : P→0<v) :
    z*(if P then q/z^2 else 0)≤(if P then q/z else 0)/min 1 v := by
  split_ifs with h
  · have hm : 0<min 1 v := lt_min (by norm_num) (hv h)
    have he : z*(q/z^2)=q/z := by field_simp
    rw [he]
    exact (le_div_iff₀ hm).mpr (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
  · simp

/-- Changing to the next dyadic radius costs at most four for any
fine-pair predicate nested in radius. No assumptions on the predictor. -/
theorem w1_hat_visit_shell_generic (P Q : Prop) (hPQ : P→Q)
    (q z z' : ℝ) (hq : 0≤q) (hz : 0<z) (hzz : z≤z') (hz'z : z'≤2*z) :
    (if P then q/z^2 else 0)≤4*(if Q then q/z'^2 else 0) := by
  by_cases hP : P
  · have hQ := hPQ hP
    simp only [hP,hQ,ite_true]
    have hz' := hz.trans_le hzz
    have h : z'^2≤4*z^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hz'z)
        (show 0≤2*z+z' by positivity)]
    apply (div_le_iff₀ (pow_pos hz _)).2
    calc
      q = (q/z'^2)*z'^2 := by field_simp
      _ ≤ (q/z'^2)*(4*z^2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 4*(q/z'^2)*z^2 := by ring
  · simp only [hP,ite_false]
    split_ifs <;> positivity

end ChaosF.Proofs
