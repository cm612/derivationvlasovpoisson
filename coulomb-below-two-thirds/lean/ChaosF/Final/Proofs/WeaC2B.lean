module

public import ChaosF.Final.Proofs.WeaC3

/-! # Part W2: Lipschitz bounds of the density `rho_t` and of the current `J_t` (prefix `wc2b_`).

Constants depend only on `C`, `c` (the `ChaosData` constants), `K` (the `WeakTest` bound) and `I = int e^(-c|v|) dv`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

theorem wc2b_cd {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : ContDiff ℝ ∞ (f t) := by
  have hm : MapsTo (fun z : Phase => (t, z)) univ (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨ht, mem_univ _⟩
  have h2 : ContDiffOn ℝ ∞ ((fun p : ℝ × Phase => f p.1 p.2) ∘ (fun z : Phase => (t, z))) univ :=
    hf.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn hm
  exact contDiffOn_univ.1 h2

/-- Pointwise bound `|f_t(y,v)| <= C e^(-c|v|)`. -/
theorem wc2b_f_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y v : Pos) : ‖f t (y, v)‖ ≤ C * Real.exp (-(c * ‖v‖)) := by
  have hc := hf.c_pos
  have h := wcb_rho_pt hf ht (y, v)
  have h1 : Real.exp (-(c * ‖y‖)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc.le (norm_nonneg y)))
  have hC := hf.C_pos.le
  calc ‖f t (y, v)‖ ≤ C * (Real.exp (-(c * ‖y‖)) * Real.exp (-(c * ‖v‖))) := h
    _ ≤ C * (1 * Real.exp (-(c * ‖v‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hC
    _ = _ := by ring

/-- Slices of `f_t` in the velocity variable are integrable, and `|rho_t(y)| <= C I e^(-c|y|)`. -/
theorem wc2b_slice_int {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun v : Pos => f t (y, v)) ∧
      ‖∫ v : Pos, f t (y, v)‖ ≤ C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * Real.exp (-(c * ‖y‖)) := by
  have hc := hf.c_pos
  have hI : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hb : ∀ v : Pos, ‖f t (y, v)‖ ≤ (C * Real.exp (-(c * ‖y‖))) * Real.exp (-(c * ‖v‖)) := fun v =>
    (wcb_rho_pt hf ht (y, v)).trans (le_of_eq (by ring))
  have hg : Integrable (fun v : Pos => (C * Real.exp (-(c * ‖y‖))) * Real.exp (-(c * ‖v‖))) := hI.const_mul _
  have hmeas : AEStronglyMeasurable (fun v : Pos => f t (y, v)) volume :=
    ((wc3_cont_f hf ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  refine ⟨Integrable.mono' hg hmeas (ae_of_all _ hb), ?_⟩
  calc ‖∫ v : Pos, f t (y, v)‖ ≤ ∫ v : Pos, (C * Real.exp (-(c * ‖y‖))) * Real.exp (-(c * ‖v‖)) :=
        norm_integral_le_of_norm_le hg (ae_of_all _ hb)
    _ = C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * Real.exp (-(c * ‖y‖)) := by
        rw [integral_const_mul]; ring

theorem wc2b_rho_meas {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Measurable (fun y : Pos => ∫ v : Pos, f t (y, v)) :=
  ((wc3_cont_f hf ht).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The Lipschitz bound of the density: `|rho_t(y) - rho_t(y')| <= C I |y - y'|`. -/
theorem wc2b_f_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (v y y' : Pos) :
    ‖f t (y, v) - f t (y', v)‖ ≤ C * Real.exp (-(c * ‖v‖)) * ‖y - y'‖ := by
  have hc : 0 < c := hf.c_pos
  have hd : Differentiable ℝ (f t) := (wc2b_cd hf ht).differentiable (by simp)
  have hslice : ∀ w : Pos, HasFDerivAt (fun w : Pos => f t (w, v))
      ((fderiv ℝ (f t) (w, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) w :=
    fun w => (hd (w, v)).hasFDerivAt.comp w (hasFDerivAt_prodMk_left w v)
  have hbound : ∀ w ∈ (univ : Set Pos), ‖fderiv ℝ (fun w : Pos => f t (w, v)) w‖ ≤ C * Real.exp (-(c * ‖v‖)) := by
    intro w _
    rw [(hslice w).fderiv]
    have h1 : ‖fderiv ℝ (f t) (w, v)‖ ≤ C * Real.exp (-c * (‖w‖ + ‖v‖)) := by
      have h := hf.density_derivatives t ht (w, v) 1 (by norm_num)
      rw [norm_iteratedFDeriv_one] at h
      exact h
    have h2 : Real.exp (-c * (‖w‖ + ‖v‖)) ≤ Real.exp (-(c * ‖v‖)) :=
      Real.exp_le_exp.2 (by nlinarith [norm_nonneg w, norm_nonneg v])
    have hC := hf.C_pos.le
    calc ‖(fderiv ℝ (f t) (w, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
        ≤ ‖fderiv ℝ (f t) (w, v)‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos))
      _ ≤ C * Real.exp (-c * (‖w‖ + ‖v‖)) := h1
      _ ≤ C * Real.exp (-(c * ‖v‖)) := mul_le_mul_of_nonneg_left h2 hC
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun w : Pos => f t (w, v)) (s := univ)
    (C := C * Real.exp (-(c * ‖v‖))) (fun w _ => (hslice w).differentiableAt) hbound convex_univ
    (mem_univ y') (mem_univ y)
  exact hmvt

theorem wc2b_rho_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y y' : Pos) :
    |(∫ v : Pos, f t (y, v)) - ∫ v : Pos, f t (y', v)| ≤
      C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖y - y'‖ := by
  have hc := hf.c_pos
  have hI : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  rw [← integral_sub (wc2b_slice_int hf ht y).1 (wc2b_slice_int hf ht y').1, ← Real.norm_eq_abs]
  calc ‖∫ v : Pos, (f t (y, v) - f t (y', v))‖
      ≤ ∫ v : Pos, C * Real.exp (-(c * ‖v‖)) * ‖y - y'‖ :=
        norm_integral_le_of_norm_le ((hI.const_mul C).mul_const _)
          (ae_of_all _ fun v => wc2b_f_lip hf ht v y y')
    _ = C * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖y - y'‖ := by
        rw [integral_mul_const, integral_const_mul]

/-- The velocity gradient is Lipschitz in `x`: `|grad_v phi(y,v) - grad_v phi(y',v)| <= K |y-y'|`. -/
theorem wc2b_G_lip {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (v y y' : Pos) :
    ‖velocityGrad φ t (y, v) - velocityGrad φ t (y', v)‖ ≤ K * ‖y - y'‖ := by
  have hsm : ContDiff ℝ 4 (φ t) := hφ.smooth_phase t ht
  have hF1 : ContDiff ℝ 3 (fderiv ℝ (φ t)) := hsm.fderiv_right (m := 3) (by norm_num)
  have hd : Differentiable ℝ (fderiv ℝ (φ t)) := hF1.differentiable (by norm_num)
  have hslice : ∀ w : Pos, HasFDerivAt (fun w : Pos => fderiv ℝ (φ t) (w, v))
      ((fderiv ℝ (fderiv ℝ (φ t)) (w, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) w :=
    fun w => (hd (w, v)).hasFDerivAt.comp w (hasFDerivAt_prodMk_left w v)
  have hbound : ∀ w ∈ (univ : Set Pos), ‖fderiv ℝ (fun w : Pos => fderiv ℝ (φ t) (w, v)) w‖ ≤ K := by
    intro w _
    rw [(hslice w).fderiv]
    have e1 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ (φ t)) (w, v)‖ = ‖fderiv ℝ (fderiv ℝ (φ t)) (w, v)‖ :=
      norm_iteratedFDeriv_one _
    have e2 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ (φ t)) (w, v)‖ = ‖iteratedFDeriv ℝ (1 + 1) (φ t) (w, v)‖ :=
      norm_iteratedFDeriv_fderiv
    have h2 : ‖iteratedFDeriv ℝ 2 (φ t) (w, v)‖ ≤ K := hφ.bounded t ht (w, v) 2 (by norm_num)
    have h1 : ‖fderiv ℝ (fderiv ℝ (φ t)) (w, v)‖ ≤ K := by
      rw [← e1, e2]
      exact h2
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)).trans h1)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun w : Pos => fderiv ℝ (φ t) (w, v)) (s := univ)
    (C := K) (fun w _ => (hslice w).differentiableAt) hbound convex_univ (mem_univ y') (mem_univ y)
  have hrep : ∀ w : Pos, velocityGrad φ t (w, v) = (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (φ t) (w, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    intro w
    have hA : HasFDerivAt (fun u : Pos => (w, u)) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
      hasFDerivAt_prodMk_right w v
    have hB : HasFDerivAt (φ t) (fderiv ℝ (φ t) (w, v)) (w, v) :=
      ((hsm.differentiable (by norm_num)) (w, v)).hasFDerivAt
    have hd' : fderiv ℝ (fun u : Pos => φ t (w, u)) v =
        (fderiv ℝ (φ t) (w, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos) :=
      (hB.comp v hA).fderiv
    unfold velocityGrad gradient
    rw [hd']
  rw [hrep y, hrep y', ← map_sub, ← ContinuousLinearMap.sub_comp, LinearIsometryEquiv.norm_map]
  calc ‖(fderiv ℝ (φ t) (y, v) - fderiv ℝ (φ t) (y', v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
      ≤ ‖fderiv ℝ (φ t) (y, v) - fderiv ℝ (φ t) (y', v)‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos))
    _ ≤ K * ‖y - y'‖ := hmvt

/-- The current is Lipschitz: `|J_t(y) - J_t(y')| <= 2 C K I |y - y'|`. -/
theorem wc2b_J_lip {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y y' : Pos) :
    ‖testCurrent f φ t y - testCurrent f φ t y'‖ ≤
      2 * C * K * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖y - y'‖ := by
  have hc := hf.c_pos
  have hC : 0 ≤ C := hf.C_pos.le
  have hK : 0 ≤ K := hφ.K_pos.le
  have hI : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hint : ∀ u : Pos, Integrable (fun v : Pos => f t (u, v) • velocityGrad φ t (u, v)) := by
    intro u
    have hmeas : AEStronglyMeasurable (fun v : Pos => f t (u, v) • velocityGrad φ t (u, v)) volume :=
      (((wc3_cont_f hf ht).comp (continuous_const.prodMk continuous_id)).smul
        ((wc3_cont_vg hφ ht).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    refine Integrable.mono' (hI.const_mul (C * K)) hmeas (ae_of_all _ fun v => ?_)
    rw [norm_smul]
    calc ‖f t (u, v)‖ * ‖velocityGrad φ t (u, v)‖ ≤ (C * Real.exp (-(c * ‖v‖))) * K :=
          mul_le_mul (wc2b_f_bound hf ht u v) (wcb_vel_bound hφ ht (u, v)) (norm_nonneg _)
            (mul_nonneg hC (Real.exp_pos _).le)
      _ = (C * K) * Real.exp (-(c * ‖v‖)) := by ring
  have hpt : ∀ v : Pos, ‖f t (y, v) • velocityGrad φ t (y, v) - f t (y', v) • velocityGrad φ t (y', v)‖ ≤
      (2 * C * K * ‖y - y'‖) * Real.exp (-(c * ‖v‖)) := by
    intro v
    have hsplit : f t (y, v) • velocityGrad φ t (y, v) - f t (y', v) • velocityGrad φ t (y', v) =
        (f t (y, v) - f t (y', v)) • velocityGrad φ t (y, v) +
          f t (y', v) • (velocityGrad φ t (y, v) - velocityGrad φ t (y', v)) := by
      rw [sub_smul, smul_sub]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have he : 0 ≤ Real.exp (-(c * ‖v‖)) := (Real.exp_pos _).le
    calc ‖f t (y, v) - f t (y', v)‖ * ‖velocityGrad φ t (y, v)‖ +
          ‖f t (y', v)‖ * ‖velocityGrad φ t (y, v) - velocityGrad φ t (y', v)‖
        ≤ (C * Real.exp (-(c * ‖v‖)) * ‖y - y'‖) * K + (C * Real.exp (-(c * ‖v‖))) * (K * ‖y - y'‖) :=
          add_le_add
            (mul_le_mul (wc2b_f_lip hf ht v y y') (wcb_vel_bound hφ ht (y, v)) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hC he) (norm_nonneg _)))
            (mul_le_mul (wc2b_f_bound hf ht y' v) (wc2b_G_lip hφ ht v y y') (norm_nonneg _)
              (mul_nonneg hC he))
      _ = (2 * C * K * ‖y - y'‖) * Real.exp (-(c * ‖v‖)) := by ring
  unfold testCurrent
  rw [← integral_sub (hint y) (hint y')]
  calc ‖∫ v : Pos, (f t (y, v) • velocityGrad φ t (y, v) - f t (y', v) • velocityGrad φ t (y', v))‖
      ≤ ∫ v : Pos, (2 * C * K * ‖y - y'‖) * Real.exp (-(c * ‖v‖)) :=
        norm_integral_le_of_norm_le (hI.const_mul _) (ae_of_all _ hpt)
    _ = 2 * C * K * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖y - y'‖ := by
        rw [integral_const_mul]; ring

end ChaosF
