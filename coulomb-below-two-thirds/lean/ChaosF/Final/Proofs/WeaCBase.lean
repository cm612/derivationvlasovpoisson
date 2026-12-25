module

public import ChaosF.Final.Proofs.WeaCDefs
public import CoulombCutoff.Infra.Potential.LocalIntegrability

public import ChaosF.Final.Proofs.ThpEn1

/-! # Part W2: basic bounds for `wea_c4` (kernel majorants, density and current bounds). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

/-- The profile is nonnegative and `g(s) <= s^(-2)` for `s > 0`. -/
theorem wcb_profile_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 0 < s) :
    0 ≤ coreProfile ζ s ∧ coreProfile ζ s ≤ s ^ (-2 : ℝ) := by
  have h01 := hζ.mem_Icc s hs.le
  have hp1 : 0 ≤ s ^ (1 - sigmaStar) := Real.rpow_nonneg hs.le _
  have hp2 : 0 ≤ s ^ (-2 : ℝ) := Real.rpow_nonneg hs.le _
  have hg : coreProfile ζ s = ζ s * s ^ (1 - sigmaStar) + (1 - ζ s) * s ^ (-2 : ℝ) := rfl
  rw [hg]
  constructor
  · exact add_nonneg (mul_nonneg h01.1 hp1) (mul_nonneg (by linarith [h01.2]) hp2)
  · by_cases h1 : 1 ≤ s
    · rw [hζ.zero_of_ge s h1]
      ring_nf
      exact le_refl _
    · have hle : s ^ (1 - sigmaStar) ≤ s ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hs (le_of_lt (not_le.1 h1)) (by
          unfold sigmaStar eta; norm_num)
      nlinarith [h01.1, h01.2]

/-- `|K_eps(u)| <= |u|^(-2)`, uniformly in `eps > 0` (the cut-off Coulomb bound). -/
theorem wcb_coreForce_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (u : Pos) :
    ‖coreForce ζ ε u‖ ≤ ‖u‖ ^ (-2 : ℝ) := by
  by_cases hu : u = 0
  · subst hu
    simp [coreForce, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hs : 0 < ‖u‖ / ε := div_pos hr hε
  obtain ⟨hg0, hgle⟩ := wcb_profile_le hζ hs
  have hpow : 0 ≤ ε ^ (-2 : ℝ) := Real.rpow_nonneg hε.le _
  have key : ε ^ (-2 : ℝ) * (‖u‖ / ε) ^ (-2 : ℝ) = ‖u‖ ^ (-2 : ℝ) := by
    rw [Real.div_rpow hr.le hε.le]
    have : ε ^ (-2 : ℝ) ≠ 0 := by positivity
    field_simp
  unfold coreForce
  rw [if_neg hu, norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg
    (mul_nonneg hpow hg0), inv_mul_cancel₀ hr.ne', mul_one]
  exact (mul_le_mul_of_nonneg_left hgle hpow).trans key.le

/-- The pointwise majorant `|x - y|^(-2) e(y) <= 1_{B(x,1)}(y) |x - y|^(-2) + e(y)`, `e(y) = exp(-c|y|)`. -/
theorem wcb_kernel_major {c : ℝ} (hc : 0 < c) (x y : Pos) :
    ‖x - y‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖y‖)) ≤
      (ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y + Real.exp (-(c * ‖y‖)) := by
  have he : 0 < Real.exp (-(c * ‖y‖)) := Real.exp_pos _
  have he1 : Real.exp (-(c * ‖y‖)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg y])
  have hr : 0 ≤ ‖x - y‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  by_cases h : ‖x - y‖ < 1
  · have hy : y ∈ ball x 1 := by simpa [dist_eq_norm, norm_sub_rev] using h
    rw [indicator_of_mem hy]
    nlinarith
  · have hy : y ∉ ball x 1 := by simpa [dist_eq_norm, norm_sub_rev] using h
    rw [indicator_of_notMem hy]
    have h1 : ‖x - y‖ ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [not_lt.1 h]) (by norm_num)
    nlinarith

/-- The local kernel: integrable, with integral `4 pi` (`s = 2`, radius `1`). -/
theorem wcb_ind_int (x : Pos) :
    Integrable ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ))) ∧
      ∫ y, (ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y = 4 * Real.pi := by
  have h := CoulombCutoff.Thp.integrable_integral_indicator_ball_rpow (s := 2) (R := 1)
    (by norm_num) one_pos x
  refine ⟨h.1, ?_⟩
  rw [h.2]
  norm_num

/-- The density bound at a point of the padded window. -/
theorem wcb_rho_pt {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖f t z‖ ≤ C * (Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖))) := by
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at h
  calc ‖f t z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := h
    _ = C * Real.exp (-(c * ‖z.1‖) + -(c * ‖z.2‖)) := by ring_nf
    _ = C * (Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖))) := by rw [Real.exp_add]

/-- The gradient of a `C^4` test, bounded by the `WeakTest` constant `K`. -/
theorem wcb_vel_bound {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖velocityGrad φ t z‖ ≤ K := by
  have hsm : ContDiff ℝ 4 (φ t) := hφ.smooth_phase t ht
  have hb := hφ.bounded t ht z 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at hb
  have hd : DifferentiableAt ℝ (φ t) (z.1, z.2) :=
    (hsm.differentiable (by norm_num)) (z.1, z.2)
  have hinr : HasFDerivAt (fun v : Pos => ((z.1, v) : Phase))
      (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hpart : fderiv ℝ (fun v : Pos => φ t (z.1, v)) z.2 =
      (fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
    have := (hd.hasFDerivAt).comp z.2 hinr
    exact this.fderiv
  unfold velocityGrad gradient
  rw [LinearIsometryEquiv.norm_map, hpart]
  calc ‖(fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
      ≤ ‖fderiv ℝ (φ t) (z.1, z.2)‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K * 1 := mul_le_mul hb (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos) (norm_nonneg _)
        (le_trans (norm_nonneg _) hb)
    _ = K := mul_one K

/-- The current `J_{phi,t}(y) = ∫ f_t(y,v) grad_v phi(y,v) dv` is bounded by `K C e(y) I_v`. -/
theorem wcb_J_bound {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y : Pos) :
    ‖testCurrent f φ t y‖ ≤
      (K * C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * Real.exp (-(c * ‖y‖)) := by
  unfold testCurrent
  have hc := hf.c_pos
  have hint : Integrable (fun v : Pos => (K * C * Real.exp (-(c * ‖y‖))) * Real.exp (-(c * ‖v‖))) :=
    (CoulombCutoff.integrable_exp_neg_const_mul_norm hc).const_mul _
  have hpt : ∀ v : Pos, ‖f t (y, v) • velocityGrad φ t (y, v)‖ ≤
      (K * C * Real.exp (-(c * ‖y‖))) * Real.exp (-(c * ‖v‖)) := by
    intro v
    have h1 := wcb_rho_pt hf ht (y, v)
    have h2 := wcb_vel_bound hφ ht (y, v)
    rw [norm_smul]
    calc ‖f t (y, v)‖ * ‖velocityGrad φ t (y, v)‖
        ≤ (C * (Real.exp (-(c * ‖y‖)) * Real.exp (-(c * ‖v‖)))) * K :=
          mul_le_mul h1 h2 (norm_nonneg _) (by have := hf.C_pos; positivity)
      _ = (K * C * Real.exp (-(c * ‖y‖))) * Real.exp (-(c * ‖v‖)) := by ring
  have hb := norm_integral_le_of_norm_le hint (ae_of_all _ hpt)
  rw [integral_const_mul] at hb
  calc ‖∫ v : Pos, f t (y, v) • velocityGrad φ t (y, v)‖
      ≤ (K * C * Real.exp (-(c * ‖y‖))) * ∫ v : Pos, Real.exp (-(c * ‖v‖)) := hb
    _ = _ := by ring

end ChaosF
