module
public import RepulsiveChaos.Fast.Metric.Softmax

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Topology

noncomputable def softmaxMoment {d : ℕ} (φ : Space d → ℝ) (center : Space d)
    (R u : ℝ) (j : ℕ) (z h : Space d) : ℝ :=
  ∫ ξ in Metric.closedBall (0:Space d) 1, (inner ℝ ξ h)^j*softmaxWeight φ center R u z ξ

theorem softmaxMoment_weighted {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) (R u : ℝ) (hR : 0 < R) (j : ℕ) (z h : Space d) :
    softmaxMoment φ center R u j z h =
      ∫ ξ in Metric.closedBall (0:Space d) 1, (inner ℝ ξ h)^j*softmaxExp u z ξ ∂softmaxMeasure φ center R u := by
  unfold softmaxMoment softmaxMeasure
  rw [MeasureTheory.restrict_withDensity measurableSet_closedBall,
    integral_withDensity_eq_integral_smul (softmaxDensity_continuous hφ center R u hR).measurable]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold softmaxWeight softmaxExp softmaxDensity
  rw [NNReal.smul_def,Real.coe_toNNReal _ (Real.exp_pos _).le,smul_eq_mul]
  rw [← mul_assoc, mul_comm (Real.exp _) ((inner ℝ ξ h)^j),mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem softmaxMoment_zero {d : ℕ} (φ : Space d → ℝ) (center : Space d)
    (R u : ℝ) (z h : Space d) :
    softmaxMoment φ center R u 0 z h = softmaxZ φ center R u z := by
  simp [softmaxMoment,softmaxZ]

theorem softmaxMoment_one {d : ℕ} (φ : Space d → ℝ) (center : Space d)
    (R u : ℝ) (z h : Space d) :
    softmaxMean φ center R u z h = softmaxMoment φ center R u 1 z h/softmaxZ φ center R u z := by
  simp [softmaxMean,softmaxMoment]

theorem softmaxMoment_var {d : ℕ} (φ : Space d → ℝ) (center : Space d)
    (R u : ℝ) (z h : Space d) :
    softmaxVar φ center R u z h = softmaxMoment φ center R u 2 z h/softmaxZ φ center R u z -
      (softmaxMoment φ center R u 1 z h/softmaxZ φ center R u z)^2 := by
  rw [softmaxVar,softmaxMoment_one]
  rfl

theorem softmaxMoment_line_deriv {d : ℕ} (u : ℝ) (j : ℕ) (z h ξ : Space d) :
    HasDerivAt (fun t : ℝ => (inner ℝ ξ h)^j*softmaxExp u (z+t • h) ξ)
      ((inner ℝ ξ h)^(j+1)*softmaxExp u z ξ/u) 0 := by
  have hlin := ((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ ξ h)).const_add (inner ℝ ξ z)
  have hdiv := hlin.mul_const u⁻¹
  have hh := hdiv.exp.const_mul ((inner ℝ ξ h)^j)
  convert hh using 1
  · funext t
    unfold softmaxExp
    rw [inner_add_right,inner_smul_right,div_eq_mul_inv]
    rfl
  · unfold softmaxExp
    simp [pow_succ,div_eq_mul_inv]
    ring

theorem softmaxMoment_hasDerivAt {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) (R u : ℝ) (hR : 0 < R) (j : ℕ) (z h : Space d) :
    HasDerivAt (fun t : ℝ => softmaxMoment φ center R u j (z+t • h) h)
      (softmaxMoment φ center R u (j+1) z h/u) 0 := by
  let f (t : ℝ) (ξ : Space d) := (inner ℝ ξ h)^j*softmaxExp u (z+t • h) ξ
  let μ := softmaxMeasure φ center R u
  let K := Metric.closedBall (0:Space d) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hμ : μ K ≠ ⊤ := softmaxMeasure_finite_ball hφ center R u hR
  have hf : ContDiff ℝ 1 (Function.uncurry f) := by
    have h₁ : ContDiff ℝ 1 (fun q : ℝ × Space d => q.1) := contDiff_fst
    have h₂ : ContDiff ℝ 1 (fun q : ℝ × Space d => q.2) := contDiff_snd
    have h₃ : ContDiff ℝ 1 (fun q : ℝ × Space d => z+q.1 • h) :=
      contDiff_const.add (h₁.smul contDiff_const)
    exact ((h₂.inner (𝕜:=ℝ) contDiff_const).pow j).mul
      (((softmaxExp_contDiff (d:=d) u).of_le (by simp)).comp (h₃.prodMk h₂))
  have hfd := hasFDerivAt_integral_of_contDiffOn (𝕜:=ℝ) (μ:=μ) (f:=f) (x₀:=0)
    (u:=univ) univ_mem hK hμ Subset.rfl (hf.contDiffOn)
  have he (ξ : Space d) : fderiv ℝ (fun t => f t ξ) 0 =
      (1:ℝ →L[ℝ] ℝ).smulRight ((inner ℝ ξ h)^(j+1)*softmaxExp u z ξ/u) :=
    (softmaxMoment_line_deriv u j z h ξ).hasFDerivAt.fderiv
  have hcont : Continuous (fun ξ : Space d => fderiv ℝ (fun t => f t ξ) 0) := by
    simp_rw [he]
    have hE : Continuous (fun ξ : Space d => softmaxExp u z ξ) :=
      (softmaxExp_contDiff (d:=d) u).continuous.comp (continuous_const.prodMk continuous_id)
    have hD : Continuous (fun ξ : Space d => (inner ℝ ξ h)^(j+1)*softmaxExp u z ξ/u) :=
      (((continuous_id.inner (𝕜:=ℝ) (continuous_const (y:=h))).pow _).mul hE).div_const _
    exact ((StrongDual.smulRightL ℝ ℝ ℝ) (1:ℝ →L[ℝ] ℝ)).continuous.comp hD
  have hi : IntegrableOn (fun ξ : Space d => fderiv ℝ (fun t => f t ξ) 0) K μ :=
    hcont.continuousOn.integrableOn_of_subset_isCompact hK measurableSet_closedBall Subset.rfl hμ
  have hh := hfd.hasDerivAt
  have hval : ((∫ ξ in K, fderiv ℝ (fun t => f t ξ) 0 ∂μ) (1:ℝ)) =
      softmaxMoment φ center R u (j+1) z h/u := by
    rw [ContinuousLinearMap.integral_apply hi,softmaxMoment_weighted hφ center R u hR,← integral_div]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [he,ContinuousLinearMap.smulRight_apply]
    simp
  rw [hval] at hh
  convert hh using 1
  funext t
  exact softmaxMoment_weighted hφ center R u hR j (z+t • h) h

theorem softmax_line_deriv {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z h : Space d) :
    HasDerivAt (fun t : ℝ => softmaxTest φ center R u (z+t • h))
      (softmaxMean φ center R u z h) 0 := by
  have hZ0 := (softmax_weight_facts hd hφ center hR hu z).2.2.ne'
  have hZ := softmaxMoment_hasDerivAt hφ center R u hR 0 z h
  simp_rw [softmaxMoment_zero] at hZ
  have hlog := hZ.log (by simpa using hZ0)
  have hh := hlog.const_mul u
  change HasDerivAt (fun t : ℝ => u*Real.log (softmaxZ φ center R u (z+t • h)))
    (softmaxMean φ center R u z h) 0
  convert hh using 1
  rw [softmaxMoment_one]
  simp
  field_simp [hu.ne']
  <;> ring

theorem softmaxMean_line_deriv {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z h : Space d) :
    HasDerivAt (fun t : ℝ => softmaxMean φ center R u (z+t • h) h)
      (u⁻¹*softmaxVar φ center R u z h) 0 := by
  have hZ0 := (softmax_weight_facts hd hφ center hR hu z).2.2.ne'
  have hZ := softmaxMoment_hasDerivAt hφ center R u hR 0 z h
  simp_rw [softmaxMoment_zero] at hZ
  have hM := softmaxMoment_hasDerivAt hφ center R u hR 1 z h
  have hquot := hM.div hZ (by simpa using hZ0)
  simp_rw [softmaxMoment_one]
  change HasDerivAt ((fun t : ℝ => softmaxMoment φ center R u 1 (z+t • h) h) /
    (fun t => softmaxZ φ center R u (z+t • h))) (u⁻¹*softmaxVar φ center R u z h) 0
  convert hquot using 1
  rw [softmaxMoment_var]
  simp
  field_simp [hu.ne',hZ0]
  <;> ring

theorem softmax_derivs {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z h : Space d) :
    inner ℝ (gradient (softmaxTest φ center R u) z) h = softmaxMean φ center R u z h ∧
    quad (softmaxTest φ center R u) z h = u⁻¹*softmaxVar φ center R u z h := by
  let f := softmaxTest φ center R u
  have hC := softmax_contDiff hd hφ center hR hu
  have hline (z : Space d) : HasDerivAt (fun t : ℝ => z+t • h) h 0 := by
    have hh := ((hasDerivAt_id (0:ℝ)).smul_const h).const_add z
    simpa using hh
  have hg (z : Space d) : inner ℝ (gradient f z) h = softmaxMean φ center R u z h := by
    have hf := (hC.differentiable (by simp) z).hasFDerivAt
    have hf' : HasFDerivAt f (fderiv ℝ f z) (z+(0:ℝ) • h) := by simpa [f] using hf
    have hh := hf'.comp_hasDerivAt 0 (hline z)
    have ht := softmax_line_deriv hd hφ center hR hu z h
    rw [real_inner_comm,inner_gradient_eq]
    exact hh.deriv.symm.trans ht.deriv
  refine ⟨hg z,?_⟩
  have hG := gradient_differentiable_of_contDiff hC z
  have hfG : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) z) (z+(0:ℝ) • h) := by simpa [f] using hG.hasFDerivAt
  have hh := hfG.comp_hasDerivAt 0 (hline z)
  have hI := (innerSL ℝ h).hasFDerivAt.comp_hasDerivAt 0 hh
  have hm := softmaxMean_line_deriv hd hφ center hR hu z h
  have he : (fun t : ℝ => inner ℝ h (gradient f (z+t • h))) =
      fun t => softmaxMean φ center R u (z+t • h) h := by
    funext t
    rw [real_inner_comm,hg]
  have hI' : HasDerivAt (fun t : ℝ => inner ℝ h (gradient f (z+t • h)))
      (inner ℝ h (fderiv ℝ (gradient f) z h)) 0 := by
    simpa [Function.comp_def,innerSL_apply_apply] using hI
  rw [he] at hI'
  unfold quad
  rw [real_inner_comm]
  exact hI'.deriv.symm.trans hm.deriv

end RepulsiveChaos
