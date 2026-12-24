module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.Proofs
open MeasureTheory Set Metric
open scoped ENNReal

private theorem near_id_linear_det {k : ℕ} (A : (Fin k→ℝ) →L[ℝ] (Fin k→ℝ)) {δ : ℝ}
    (hδ : δ < 1) (hA : ‖A - ContinuousLinearMap.id ℝ (Fin k→ℝ)‖ ≤ δ) :
    (1-δ)^k≤|A.det| := by
  have hl (z : Fin k→ℝ) : (1-δ)*‖z‖≤‖A z‖ := by
    have h := (A-ContinuousLinearMap.id ℝ (Fin k→ℝ)).le_opNorm z
    have h' := h.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg z))
    simp at h'
    have ht := norm_sub_le (A z) (A z-z)
    have ht' : A z-(A z-z)=z := by abel
    rw [ht'] at ht
    linarith
  have hinj : Function.Injective A.toLinearMap := by
    intro x y h
    have hzero : A (x-y)=0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    have hh := hl (x-y)
    rw [hzero,norm_zero] at hh
    have hz : ‖x-y‖=0 := by nlinarith [norm_nonneg (x-y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  have hsub : ball (0 : Fin k→ℝ) (1-δ) ⊆ A.toLinearMap '' ball 0 1 := by
    intro y hy
    obtain ⟨z,hz⟩ := hsurj y
    have h := hl z
    change A z=y at hz
    rw [hz] at h
    rw [mem_ball,dist_zero_right] at hy
    refine ⟨z,?_ ,hz⟩
    rw [mem_ball,dist_zero_right]
    by_contra! hh
    nlinarith
  have h := measure_mono (μ:=volume) hsub
  rw [Measure.addHaar_ball_of_pos volume _ (by linarith : 0<1-δ),Measure.addHaar_image_linearMap] at h
  simp [Module.finrank_pi_fintype] at h
  have hv : volume (ball (0 : Fin k→ℝ) 1)≠0 := (measure_ball_pos volume _ zero_lt_one).ne'
  have ht : volume (ball (0 : Fin k→ℝ) 1)≠∞ := measure_ball_lt_top.ne
  have hh := (ENNReal.mul_le_mul_iff_left (show (2:ℝ≥0∞)^k ≠ 0 by positivity) (show (2:ℝ≥0∞)^k ≠ ∞ by simp)).mp h
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hh

theorem near_identity_pushforward_proof {k : ℕ} {Ω : Set (Fin k → ℝ)} (hc : Convex ℝ Ω) (ho : IsOpen Ω)
    {Φ : (Fin k → ℝ) → (Fin k → ℝ)} (hΦ : ContDiffOn ℝ 1 Φ Ω) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hD : ∀ x ∈ Ω, ‖fderiv ℝ Φ x - ContinuousLinearMap.id ℝ (Fin k → ℝ)‖ ≤ δ)
    (π : (Fin k → ℝ) → ℝ≥0∞) {M : ℝ≥0∞} (hM : ∀ x ∈ Ω, π x ≤ M)
    (g : (Fin k → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    Set.InjOn Φ Ω ∧
      ∫⁻ x in Ω, g (Φ x) * π x ≤ M * ENNReal.ofReal (((1 - δ) ^ k)⁻¹) * ∫⁻ y, g y := by
  have hd (x : Fin k→ℝ) (hx : x∈Ω) : DifferentiableAt ℝ Φ x :=
    (hΦ.differentiableOn (by norm_num) x hx).differentiableAt (ho.mem_nhds hx)
  let f := fun x=>Φ x-x
  have hf (x : Fin k→ℝ) (hx : x∈Ω) : HasFDerivAt f (fderiv ℝ Φ x - ContinuousLinearMap.id ℝ _) x :=
    (hd x hx).hasFDerivAt.sub (hasFDerivAt_id x)
  have hinj : InjOn Φ Ω := by
    intro x hx y hy hxy
    have h := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz=>(hf z hz).hasFDerivWithinAt) hD hx hy
    have he : f y-f x=x-y := by dsimp [f]; rw [hxy]; abel
    rw [he,norm_sub_rev] at h
    have hz : ‖y-x‖=0 := by nlinarith [norm_nonneg (y-x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  refine ⟨hinj,?_⟩
  let c := (1-δ)^k
  let J := fun x=>ENNReal.ofReal |(fderiv ℝ Φ x).det|
  have hc0 : 0<c := by positivity
  have hJ (x : Fin k→ℝ) (hx : x∈Ω) : ENNReal.ofReal c≤J x :=
    ENNReal.ofReal_le_ofReal (near_id_linear_det _ h1 (hD x hx))
  have hinv : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c=1 := by
    rw [←ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hc0.ne',ENNReal.ofReal_one]
  have hpt (x : Fin k→ℝ) (hx : x∈Ω) : g (Φ x) * π x≤(M*ENNReal.ofReal c⁻¹)*(J x*g (Φ x)) := by
    calc
      _ ≤ g (Φ x)*M := by gcongr; exact hM x hx
      _ = (M*ENNReal.ofReal c⁻¹)*(ENNReal.ofReal c*g (Φ x)) := by rw [←mul_assoc, mul_assoc M,hinv, mul_one,mul_comm]
      _ ≤ _ := by gcongr; exact hJ x hx
  have hF' (x : Fin k→ℝ) (hx : x∈Ω) := (hd x hx).hasFDerivAt.hasFDerivWithinAt (s:=Ω)
  have hJm : AEMeasurable J (volume.restrict Ω) := aemeasurable_ofReal_abs_det_fderivWithin volume ho.measurableSet hF'
  have hGm : AEMeasurable (fun x=>g (Φ x)) (volume.restrict Ω) := hg.comp_aemeasurable (hΦ.continuousOn.aemeasurable ho.measurableSet)
  calc
    _ ≤ ∫⁻ x in Ω, (M*ENNReal.ofReal c⁻¹)*(J x*g (Φ x)) :=
      lintegral_mono_ae ((ae_restrict_mem ho.measurableSet).mono hpt)
    _ = (M*ENNReal.ofReal c⁻¹)*∫⁻ x in Ω, J x*g (Φ x) := lintegral_const_mul'' _ (hJm.mul hGm)
    _ = (M*ENNReal.ofReal c⁻¹)*∫⁻ y in Φ '' Ω,g y := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ho.measurableSet hF' hinj g]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

end ChaosF.Proofs
