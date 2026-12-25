module

public import CoulombCutoff.Setting.Kernel
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Symmetry of `D E`, step 1: the regularised kernel `K_η(w) = (‖w‖² + η²)^{-3/2} w`

For `η > 0` the kernel is smooth. Its derivative `tsy_DK η w` is symmetric as a bilinear form
(`tsy_DK_symm`), its norm is bounded uniformly in `w` (`tsy_DK_norm`), and as `η → 0⁺` it tends to the
Coulomb kernel `coulombKernel 1` pointwise, dominated by it (`tsy_K_le`, `tsy_K_tendsto`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open CoulombCutoff

/-- `c(η, w) = ‖w‖² + η²`. -/
noncomputable def tsy_c (η : ℝ) (w : Pos) : ℝ := ‖w‖ ^ 2 + η ^ 2

/-- The regularised kernel `K_η(w) = c^{-3/2} w`. -/
noncomputable def tsy_K (η : ℝ) (w : Pos) : Pos := (tsy_c η w ^ (-(3 / 2 : ℝ))) • w

/-- The derivative of `K_η` at `w`: `ξ ↦ c^{-3/2} ξ + (-3/2 · c^{-5/2} · 2) ⟪w, ξ⟫ w`. -/
noncomputable def tsy_DK (η : ℝ) (w : Pos) : Pos →L[ℝ] Pos :=
  (tsy_c η w ^ (-(3 / 2 : ℝ))) • ContinuousLinearMap.id ℝ Pos +
    ((-(3 / 2 : ℝ)) * tsy_c η w ^ (-(3 / 2 : ℝ) - 1)) • ((2 : ℝ) • innerSL ℝ w).smulRight w

lemma tsy_c_pos {η : ℝ} (hη : 0 < η) (w : Pos) : 0 < tsy_c η w := by
  unfold tsy_c; positivity

lemma tsy_c_ge (η : ℝ) (w : Pos) : η ^ 2 ≤ tsy_c η w := by
  unfold tsy_c; nlinarith [sq_nonneg ‖w‖]

lemma tsy_DK_apply (η : ℝ) (w v : Pos) :
    tsy_DK η w v = (tsy_c η w ^ (-(3 / 2 : ℝ))) • v +
      ((-(3 / 2 : ℝ)) * tsy_c η w ^ (-(3 / 2 : ℝ) - 1) * 2 * inner ℝ w v) • w := by
  unfold tsy_DK
  simp [coe_innerSL_apply, smul_smul]
  congr 1
  ring_nf

/-- `K_η` is differentiable with derivative `tsy_DK η w` (for `η > 0`). -/
theorem tsy_hasFDerivAt {η : ℝ} (hη : 0 < η) (w : Pos) : HasFDerivAt (tsy_K η) (tsy_DK η w) w := by
  have hc : HasFDerivAt (fun u : Pos => ‖u‖ ^ 2 + η ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const _
  have h2 := hc.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (tsy_c_pos hη w).ne')
  have h3 := h2.smul (hasFDerivAt_id w)
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun ξ => ?_)
  rw [tsy_DK_apply]
  simp [coe_innerSL_apply, tsy_c]
  module

/-- Symmetry of the bilinear form `⟪k, DK_η(w) ξ⟫ = ⟪ξ, DK_η(w) k⟫`. -/
lemma tsy_DK_symm (η : ℝ) (w ξ k : Pos) : inner ℝ k (tsy_DK η w ξ) = inner ℝ ξ (tsy_DK η w k) := by
  rw [tsy_DK_apply, tsy_DK_apply]
  simp only [inner_add_right, inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm ξ k, real_inner_comm w k, real_inner_comm w ξ]
  ring

lemma tsy_DK_apply_cont {η : ℝ} (hη : 0 < η) (v : Pos) : Continuous (fun w => tsy_DK η w v) := by
  have hc : Continuous (fun w : Pos => tsy_c η w) := by unfold tsy_c; fun_prop
  have hp1 : Continuous (fun w : Pos => tsy_c η w ^ (-(3 / 2 : ℝ))) :=
    hc.rpow_const (fun w => Or.inl (tsy_c_pos hη w).ne')
  have hp2 : Continuous (fun w : Pos => tsy_c η w ^ (-(3 / 2 : ℝ) - 1)) :=
    hc.rpow_const (fun w => Or.inl (tsy_c_pos hη w).ne')
  simp only [tsy_DK_apply]
  exact (hp1.smul continuous_const).add
    ((((continuous_const.mul hp2).mul continuous_const).mul (continuous_id.inner continuous_const)).smul
      continuous_id)

/-- `‖DK_η(w) v‖ ≤ 4 (η²)^{-3/2} ‖v‖`, uniformly in `w`. -/
lemma tsy_DK_norm {η : ℝ} (hη : 0 < η) (w v : Pos) :
    ‖tsy_DK η w v‖ ≤ 4 * (η ^ 2) ^ (-(3 / 2 : ℝ)) * ‖v‖ := by
  rw [tsy_DK_apply]
  have hcpos : 0 < tsy_c η w := tsy_c_pos hη w
  have hcw : ‖w‖ ^ 2 ≤ tsy_c η w := by unfold tsy_c; nlinarith [sq_nonneg η]
  have hP0 : 0 ≤ tsy_c η w ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hcpos.le _
  have hQ : tsy_c η w ^ (-(3 / 2 : ℝ) - 1) = tsy_c η w ^ (-(3 / 2 : ℝ)) / tsy_c η w :=
    Real.rpow_sub_one hcpos.ne' _
  have hPle : tsy_c η w ^ (-(3 / 2 : ℝ)) ≤ (η ^ 2) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (tsy_c_ge η w) (by norm_num)
  have hdiv0 : 0 ≤ tsy_c η w ^ (-(3 / 2 : ℝ)) / tsy_c η w := div_nonneg hP0 hcpos.le
  have hs : ‖(-(3 / 2 : ℝ)) * tsy_c η w ^ (-(3 / 2 : ℝ) - 1) * 2 * inner ℝ w v‖ ≤
      3 * (tsy_c η w ^ (-(3 / 2 : ℝ)) / tsy_c η w) * (‖w‖ * ‖v‖) := by
    rw [hQ, Real.norm_eq_abs]
    have e : (-(3 / 2 : ℝ)) * (tsy_c η w ^ (-(3 / 2 : ℝ)) / tsy_c η w) * 2 * inner ℝ w v =
        -(3 * (tsy_c η w ^ (-(3 / 2 : ℝ)) / tsy_c η w) * inner ℝ w v) := by ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * (tsy_c η w ^ (-(3 / 2 : ℝ)) / tsy_c η w))]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w v) (by linarith)
  have hk : tsy_c η w ^ (-(3 / 2 : ℝ)) / tsy_c η w * ‖w‖ ^ 2 ≤ tsy_c η w ^ (-(3 / 2 : ℝ)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hcpos]
    nlinarith [mul_le_mul_of_nonneg_left hcw hP0]
  calc ‖tsy_c η w ^ (-(3 / 2 : ℝ)) • v + ((-(3 / 2 : ℝ)) * tsy_c η w ^ (-(3 / 2 : ℝ) - 1) * 2 *
        inner ℝ w v) • w‖
      ≤ ‖tsy_c η w ^ (-(3 / 2 : ℝ)) • v‖ + ‖((-(3 / 2 : ℝ)) * tsy_c η w ^ (-(3 / 2 : ℝ) - 1) * 2 *
        inner ℝ w v) • w‖ := norm_add_le _ _
    _ = tsy_c η w ^ (-(3 / 2 : ℝ)) * ‖v‖ + ‖(-(3 / 2 : ℝ)) * tsy_c η w ^ (-(3 / 2 : ℝ) - 1) * 2 *
        inner ℝ w v‖ * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hP0]
    _ ≤ tsy_c η w ^ (-(3 / 2 : ℝ)) * ‖v‖ + 3 * (tsy_c η w ^ (-(3 / 2 : ℝ)) / tsy_c η w) * (‖w‖ * ‖v‖) * ‖w‖ := by
          gcongr
    _ = tsy_c η w ^ (-(3 / 2 : ℝ)) * ‖v‖ + (3 * (tsy_c η w ^ (-(3 / 2 : ℝ)) / tsy_c η w * ‖w‖ ^ 2)) * ‖v‖ := by
          ring
    _ ≤ tsy_c η w ^ (-(3 / 2 : ℝ)) * ‖v‖ + (3 * tsy_c η w ^ (-(3 / 2 : ℝ))) * ‖v‖ := by
          gcongr
    _ ≤ 4 * (η ^ 2) ^ (-(3 / 2 : ℝ)) * ‖v‖ := by
          have h4 : tsy_c η w ^ (-(3 / 2 : ℝ)) * ‖v‖ ≤ (η ^ 2) ^ (-(3 / 2 : ℝ)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hPle (norm_nonneg v)
          nlinarith [h4]

/-- `(x²)^{-3/2} = (x³)⁻¹` for `x > 0`. -/
lemma tsy_rpow_sq {x : ℝ} (hx : 0 < x) : (x ^ 2) ^ (-(3 / 2 : ℝ)) = (x ^ 3)⁻¹ := by
  rw [Real.rpow_neg (by positivity)]
  congr 1
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x 3]
  norm_num

lemma tsy_K_zero (w : Pos) : tsy_K 0 w = coulombKernel 1 w := by
  by_cases hw : w = 0
  · simp [hw, tsy_K, coulombKernel]
  · have hx : 0 < ‖w‖ := norm_pos_iff.mpr hw
    unfold tsy_K tsy_c coulombKernel
    rw [show ‖w‖ ^ 2 + (0 : ℝ) ^ 2 = ‖w‖ ^ 2 by ring, tsy_rpow_sq hx]
    simp

/-- The regularised kernel is dominated by the Coulomb kernel, for every `η`. -/
lemma tsy_K_le (η : ℝ) (w : Pos) : ‖tsy_K η w‖ ≤ ‖coulombKernel 1 w‖ := by
  by_cases hw : w = 0
  · simp [hw, tsy_K, coulombKernel]
  · have hx : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hc : ‖w‖ ^ 2 ≤ tsy_c η w := by unfold tsy_c; nlinarith [sq_nonneg η]
    have hcpos : 0 < tsy_c η w := lt_of_lt_of_le (pow_pos hx 2) hc
    have hP : tsy_c η w ^ (-(3 / 2 : ℝ)) ≤ (‖w‖ ^ 3)⁻¹ := by
      rw [← tsy_rpow_sq hx]
      exact Real.rpow_le_rpow_of_nonpos (pow_pos hx 2) hc (by norm_num)
    have hP0 : 0 ≤ tsy_c η w ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hcpos.le _
    have hn : ‖coulombKernel 1 w‖ = (‖w‖ ^ 3)⁻¹ * ‖w‖ := by
      simp [coulombKernel, norm_smul, hx.le]
    rw [tsy_K, norm_smul, Real.norm_of_nonneg hP0, hn]
    exact mul_le_mul_of_nonneg_right hP (norm_nonneg w)

/-- Pointwise convergence `K_η(w) → coulombKernel 1 w` as `η → 0⁺`. -/
lemma tsy_K_tendsto (w : Pos) :
    Tendsto (fun η : ℝ => tsy_K η w) (𝓝[>] (0 : ℝ)) (𝓝 (coulombKernel 1 w)) := by
  by_cases hw : w = 0
  · have e1 : (fun η : ℝ => tsy_K η w) = fun _ => 0 := by
      funext η; simp [hw, tsy_K]
    have e2 : coulombKernel 1 w = 0 := by simp [hw, coulombKernel]
    rw [e1, e2]
    exact tendsto_const_nhds
  · have hx : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hcont : Continuous (fun η : ℝ => tsy_K η w) := by
      unfold tsy_K
      refine Continuous.smul (Continuous.rpow_const ?_ fun η => Or.inl ?_) continuous_const
      · unfold tsy_c; fun_prop
      · unfold tsy_c; exact (by have := pow_pos hx 2; nlinarith [sq_nonneg η] : (0 : ℝ) < _).ne'
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [tsy_K_zero] at h
    exact h

end ChaosF.Proofs
