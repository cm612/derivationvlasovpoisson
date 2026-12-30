module

public import RieszChaos.ProofsB.ZeroSub.ZscRecenter
public import RieszChaos.ProofsB.ZeroSub.ZsbRemove

/-! # Deterministic cost of recentering a bounded pair test -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace RieszChaos.ProofsB

theorem zsc_recenter_pair_cost {n : ℕ} (μ : Measure Phase)
    {g h : Phase → ℝ} {A B a b : ℝ} (hA : ∀ z, |g z| ≤ A)
    (hB : ∀ z, |h z| ≤ B)
    (ha : |∫ z, g z ∂μ| ≤ a) (hb : |∫ z, h z ∂μ| ≤ b) (z : Config n) :
    |pairKernelAverage (fun x y => zsc_recenter μ g x * zsc_recenter μ h y) z -
      pairKernelAverage (fun x y => g x * h y) z| ≤ (n : ℝ) * (A*b + B*a + a*b) := by
  rw [varSup_quad_pair_sub]
  exact pairKernelAverage_abs_le (zsc_recenter_tensor_bound μ hA hB ha hb) z

theorem zsc_recenter_pair_vanish {μ : ℕ → Measure Phase} {g h : Phase → ℝ}
    {A B a b : ℝ} (hA : ∀ z, |g z| ≤ A) (hB : ∀ z, |h z| ≤ B)
    (ha : ∀ n, |∫ z, g z ∂μ n| ≤ a * zovEta n)
    (hb : ∀ n, |∫ z, h z ∂μ n| ≤ b * zovEta n) (z : ∀ n, Config n) :
    Tendsto (fun n =>
      pairKernelAverage (fun x y => zsc_recenter (μ n) g x * zsc_recenter (μ n) h y) (z n) -
        pairKernelAverage (fun x y => g x * h y) (z n)) atTop (𝓝 0) := by
  have ha₀ : 0 ≤ a := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (ha 1)) (zovEta_pos (show 1 ≤ (1 : ℕ) from le_rfl))
  have hb₀ : 0 ≤ b := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hb 1)) (zovEta_pos (show 1 ≤ (1 : ℕ) from le_rfl))
  have hupper : Tendsto (fun n : ℕ => ((n : ℝ) * zovEta n) * (A*b + B*a + a*b))
      atTop (𝓝 0) := by simpa only [zero_mul] using zsb_eta_small.mul_const (A*b + B*a + a*b)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hupper
  rw [Real.dist_eq, sub_zero]
  refine (zsc_recenter_pair_cost (μ n) hA hB (ha n) (hb n) (z n)).trans ?_
  have hη₀ := zovEta_nonneg n
  have hη₁ : zovEta n ≤ 1 := (zovEta_le_half n).trans (by norm_num)
  have hη : zovEta n ^ 2 ≤ zovEta n :=
    by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hη₁ hη₀
  have he : A * (b * zovEta n) + B * (a * zovEta n) + a * zovEta n * (b * zovEta n) ≤
      zovEta n * (A*b + B*a + a*b) := by
    nlinarith only [mul_le_mul_of_nonneg_left hη (mul_nonneg ha₀ hb₀)]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans_eq (mul_assoc _ _ _).symm

#print axioms zsc_recenter_pair_cost
#print axioms zsc_recenter_pair_vanish

end RieszChaos.ProofsB
