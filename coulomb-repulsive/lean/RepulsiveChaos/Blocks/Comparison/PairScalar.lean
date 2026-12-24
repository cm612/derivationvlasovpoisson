module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit

/-- Scalar core of LW2-5, using the uniform cap 4/(ε+r)^2 and a bounded
Lipschitz score. This avoids any dependence on a particular physical path. -/
theorem lw_pair_scalar (ε q r v C force work w : ℝ)
    (hε : 0 < ε) (hq : 0 ≤ q) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hC : 0 ≤ C) (hF : 0 ≤ force) (hw : 0 ≤ w)
    (hcap : force ≤ q * (4/(ε+r)^2))
    (hscore : w ≤ C * min 1 (r+v))
    (hwork : work ≤ force*w) :
    work ≤ C*force ∧ work ≤ C*(q/ε+force*v) ∧ force*r ≤ q/ε := by
  have hden : 0 < ε+r := by linarith
  have hcap' : (4/(ε+r)^2)*r ≤ 1/ε := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (sq_pos_of_pos hden) hε]
    nlinarith [sq_nonneg (ε-r)]
  have hFr : force*r ≤ q/ε := calc
    _ ≤ (q*(4/(ε+r)^2))*r := mul_le_mul_of_nonneg_right hcap hr
    _ = q*((4/(ε+r)^2)*r) := by ring
    _ ≤ q*(1/ε) := mul_le_mul_of_nonneg_left hcap' hq
    _ = _ := by ring
  have hw1 : w ≤ C := hscore.trans (by simpa using mul_le_mul_of_nonneg_left (min_le_left 1 (r+v)) hC)
  have hw2 : w ≤ C*(r+v) := hscore.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
  refine ⟨?_,?_,hFr⟩
  · calc
      _ ≤ force*w := hwork
      _ ≤ force*C := mul_le_mul_of_nonneg_left hw1 hF
      _ = _ := by ring
  · calc
      _ ≤ force*w := hwork
      _ ≤ force*(C*(r+v)) := mul_le_mul_of_nonneg_left hw2 hF
      _ = C*(force*r+force*v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hFr le_rfl) hC

end RepulsiveChaos.BlockTestSplit
