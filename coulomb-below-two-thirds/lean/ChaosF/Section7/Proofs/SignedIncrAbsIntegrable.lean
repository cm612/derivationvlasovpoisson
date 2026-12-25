module

public import ChaosF.Section7.Proofs.SignedIncrAbsSpatial
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6
open CoulombCutoff (Pos)
open scoped NNReal

private theorem signed_incr_quarter_comp_integrable
    (φ : Pos → Pos) (b G : Pos → ℝ) (B : ℝ)
    (ha : ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/4:ℝ≥0))
    (hφ : ∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ φ x)
    (hφn : ∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖≤1/4)
    (hb : Measurable b) (hG : Measurable G) (hGint : Integrable G volume)
    (hf : Measurable (fun x => b x * G (φ x))) (hB : 0≤B)
    (hbB : ∀ x, ‖b x‖≤B) (hb₀ : ∀ x, 1<‖x‖ → b x=0) :
    Integrable (fun x => b x * G (φ x)) volume := by
  obtain ⟨d,hd,hdet⟩ := frozen_det_lower_bound
  let S := ball (0:Pos) 3
  let e : Pos ≃L[ℝ] Pos := ContinuousLinearEquiv.refl ℝ Pos
  have hne : (1/4:ℝ≥0) < ‖(e.symm : Pos →L[ℝ] Pos)‖₊⁻¹ := by
    norm_num [e,ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.nnNorm_id]
  let g := ha.toOpenPartialHomeomorph φ S (f' := e) (Or.inr hne) isOpen_ball
  have hD : ∀ x ∈ S, HasFDerivWithinAt φ (fderiv ℝ φ x) S x :=
    fun x hx => (hφ x hx).hasFDerivAt.hasFDerivWithinAt
  have hgi : IntegrableOn (fun x => |(fderiv ℝ φ x).det| • G (φ x)) S volume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball
      hD g.injOn G).1 hGint.integrableOn
  have hi : IntegrableOn (fun x => b x * G (φ x)) S volume := by
    apply (hgi.norm.const_mul (B/d)).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_mul,norm_smul,Real.norm_of_nonneg (abs_nonneg ((fderiv ℝ φ x).det))]
    have hdx := hdet (fderiv ℝ φ x) ((hφn x hx).trans (by norm_num))
    have hh : B ≤ (B/d)*|(fderiv ℝ φ x).det| := by
      calc
        B = (B/d)*d := (div_mul_cancel₀ B hd.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hdx (div_nonneg hB hd.le)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hbB x).trans hh) (norm_nonneg _)
  have hglob := (integrable_indicator_iff measurableSet_ball).2 hi
  refine hglob.congr (ae_of_all _ fun x => ?_)
  by_cases hx : x∈S
  · exact indicator_of_mem hx _
  · have hlarge : 1<‖x‖ := by
      by_contra! hn
      exact hx (mem_ball.mpr (by rw [dist_zero_right]; linarith))
    rw [indicator_of_notMem hx]
    change _ = b x * G (φ x)
    rw [hb₀ x hlarge,zero_mul]

/-- Uniform control of the spatial inverse proves joint integrability in the
interpolation parameter, even if the force derivative is singular. -/
theorem signed_incr_abs_segment_integrable
    (Y Q : Pos → Pos) (b G : Pos → ℝ) (a : Pos) (R B : ℝ)
    (hR : 0<R) (hB : 0≤B) (hY : Measurable Y) (hQ : Measurable Q)
    (hbm : Measurable b) (hGm : Measurable G) (hGi : Integrable G volume)
    (hb : ∀ x, 0≤b x) (hbB : ∀ x, b x≤B) (hb₀ : ∀ x, 1<‖x‖ → b x=0)
    (hG : ∀ x, 0≤G x)
    (hgeo : ∀ θ ∈ Icc (0:ℝ) 1, ∃ φ : Pos → Pos,
      (∀ x, Y x+θ • Q x = a-R • φ x) ∧ dist (φ 0) 0≤1/8 ∧
      ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/4:ℝ≥0) ∧
      (∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ φ x) ∧
      (∀ x∈ball (0:Pos) 3, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖≤1/4)) :
    Integrable (fun p : Pos×ℝ => b p.1*G (Y p.1+p.2 • Q p.1))
      (volume.prod (volume.restrict (Icc (0:ℝ) 1))) := by
  obtain ⟨C,hC,hd⟩ := signed_incr_quarter_absolute_density
  let H := fun p : Pos×ℝ => b p.1*G (Y p.1+p.2 • Q p.1)
  have hHm : Measurable H := (hbm.comp measurable_fst).mul
    (hGm.comp ((hY.comp measurable_fst).add (measurable_snd.smul (hQ.comp measurable_fst))))
  let K := C*B*R^(-(3:ℝ))*(∫ z, G z)
  have hK₀ : 0≤K := by
    unfold K
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le hB) (Real.rpow_nonneg hR.le _))
      (integral_nonneg hG)
  have hsection : ∀ θ ∈ Icc (0:ℝ) 1,
      Integrable (fun x => H (x,θ)) volume ∧ (∫ x, ‖H (x,θ)‖) ≤ K := by
    intro θ hθ
    obtain ⟨φ,heq,hc,ha,hφ,hφn⟩ := hgeo θ hθ
    have hgm : Measurable (fun x : Pos => G (a-R • x)) :=
      hGm.comp (measurable_const.sub (measurable_id.const_smul R))
    have hGi' : Integrable (fun x : Pos => G (a-R • x)) volume := by
      have htrans : Integrable (fun x : Pos => G (a+x)) volume :=
        ((measurePreserving_add_left volume a).integrable_comp_of_integrable hGi)
      convert (integrable_comp_smul_iff volume (fun x : Pos => G (a+x))
        (neg_ne_zero.mpr hR.ne')).2 htrans using 1
      simp [sub_eq_add_neg]
    have hms : Measurable (fun x => b x * G (a-R • φ x)) := by
      simp_rw [←heq]
      exact hHm.comp (measurable_id.prodMk measurable_const)
    have hi := signed_incr_quarter_comp_integrable φ b (fun x => G (a-R • x)) B
      ha hφ hφn hbm hgm hGi' hms hB
      (fun x => by rw [Real.norm_of_nonneg (hb x)]; exact hbB x) hb₀
    refine ⟨by simpa only [H,heq] using hi,?_⟩
    simp only [H,heq,Real.norm_of_nonneg (mul_nonneg (hb _) (hG _))]
    exact hd φ b B hB hc ha hφ hφn hb (fun x _ => hbB x) hb₀ a R hR G hG hGi
  apply (integrable_prod_iff' hHm.aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact (hsection θ hθ).1
  · apply (integrable_const K).mono' hHm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (hsection θ hθ).2

end ChaosF.S7
