module

public import ChaosF.Section7.Proofs.SignedIncrAbsIntegrable
public import ChaosF.Section7.Proofs.SignedIncrSignedSpatialBound

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6
open scoped NNReal RealInnerProductSpace

/-- Take the signed conditional integral before averaging the
interpolation parameter. Joint integrability follows from the
absolute inverse-map estimate, even at singular segment crossings. -/
theorem signed_incr_signed_segment (Y Q D W : Pos → Pos) (b : Pos → ℝ)
    (a : Pos) (R B V H M : ℝ) (hR : 0 < R) (hB : 0 ≤ B) (hV : 0 ≤ V) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hYm : Measurable Y) (hQm : Measurable Q) (hWm : Measurable W) (hbm : Measurable b)
    (hb : ∀ x, 0 ≤ b x) (hbB : ∀ x, b x ≤ B) (hb₀ : ∀ x, 1 < ‖x‖ → b x=0)
    (hQ : ∀ x, ‖Q x‖ ≤ V) (hW : ∀ x, ‖W x‖ ≤ H)
    (hD : Integrable (fun z => ‖fderiv ℝ D z‖) volume)
    (hgeo : ∀ θ ∈ Icc (0:ℝ) 1, ∃ φ : Pos → Pos,
      (∀ x, Y x+θ • Q x = a-R • φ x) ∧ dist (φ 0) 0 ≤ 1/8 ∧
      ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/4:ℝ≥0) ∧
      (∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ φ x) ∧
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/4))
    (hseg : ∀ x, D (Y x+Q x)-D (Y x) =
      ∫ θ in Icc (0:ℝ) 1, fderiv ℝ D (Y x+θ • Q x) (Q x))
    (hbound : ∀ θ∈Icc (0:ℝ) 1,
      |∫ x, b x*inner ℝ (fderiv ℝ D (Y x+θ • Q x) (Q x)) (W x)| ≤ M) :
    |∫ x, b x*inner ℝ (D (Y x+Q x)-D (Y x)) (W x)| ≤ M := by
  let I := Icc (0:ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  let X := fun p : Pos×ℝ => Y p.1+p.2 • Q p.1
  let A := fun p : Pos×ℝ => fderiv ℝ D (X p) (Q p.1)
  let F := fun p : Pos×ℝ => b p.1*inner ℝ (A p) (W p.1)
  let G := fun p : Pos×ℝ => b p.1*‖fderiv ℝ D (X p)‖
  have hX : Measurable X := (hYm.comp measurable_fst).add (measurable_snd.smul (hQm.comp measurable_fst))
  have hp : Measurable (fun p : Pos×ℝ => fderiv ℝ D (X p)) := (measurable_fderiv ℝ D).comp hX
  have hc : Continuous (fun p : (Pos →L[ℝ] Pos)×Pos => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hAm : Measurable A := hc.measurable.comp (hp.prodMk (hQm.comp measurable_fst))
  have hFm : Measurable F := (hbm.comp measurable_fst).mul (hAm.inner (hWm.comp measurable_fst))
  have hGi : Integrable G (volume.prod μ) := signed_incr_abs_segment_integrable
    Y Q b (fun z => ‖fderiv ℝ D z‖) a R B hR hB hYm hQm hbm
    (measurable_fderiv ℝ D).norm hD hb hbB hb₀ (fun _ => norm_nonneg _) hgeo
  have hAi : Integrable (fun p : Pos×ℝ => b p.1 • A p) (volume.prod μ) := by
    refine (hGi.const_mul V).mono' ((hbm.comp measurable_fst).smul hAm).aestronglyMeasurable ?_
    refine ae_of_all _ fun p => ?_
    rw [norm_smul,Real.norm_of_nonneg (hb _)]
    exact ((mul_le_mul_of_nonneg_left (((fderiv ℝ D (X p)).le_opNorm (Q p.1)).trans
      (mul_le_mul_of_nonneg_left (hQ _) (norm_nonneg _))) (hb p.1))).trans_eq (by unfold G; ring)
  have hFi : Integrable F (volume.prod μ) := by
    refine (hAi.norm.const_mul H).mono' hFm.aestronglyMeasurable ?_
    refine ae_of_all _ fun p => ?_
    change ‖b p.1*inner ℝ (A p) (W p.1)‖ ≤ H*‖b p.1 • A p‖
    rw [←real_inner_smul_left,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hW _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hEq : (∫ x, b x*inner ℝ (D (Y x+Q x)-D (Y x)) (W x)) = ∫ x, ∫ θ, F (x,θ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hAi.prod_right_ae] with x hx
    rw [hseg,←real_inner_smul_left,←integral_smul]
    have hI : Integrable (fun θ => b x • A (x,θ)) μ := hx
    rw [real_inner_comm,←integral_inner hI]
    apply integral_congr_ae
    exact ae_of_all _ (fun θ => by
      change inner ℝ (W x) (b x • A (x,θ)) = b x*inner ℝ (A (x,θ)) (W x)
      rw [real_inner_smul_right,real_inner_comm (W x) (A (x,θ))])
  rw [hEq,integral_integral_swap hFi]
  calc
    _ ≤ ∫ θ, |∫ x,F (x,θ)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, M ∂μ := by
      refine integral_mono_ae hFi.integral_prod_right.abs (integrable_const M) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      exact hbound θ hθ
    _ = M := by simp [μ,I,Measure.real]

end ChaosF.S7
