module
public import RepulsiveChaos.Fast.Metric.Derivatives

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Topology

theorem softmaxMoment_integrable {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (j : ℕ) (z h : Space d) :
    IntegrableOn (fun ξ => (inner ℝ ξ h)^j*softmaxWeight φ center R u z ξ) (Metric.closedBall (0:Space d) 1) :=
  (((continuous_id.inner (𝕜:=ℝ) (continuous_const (y:=h))).pow j).mul
    (softmax_weight_facts hd hφ center hR hu z).1).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem softmax_mean_bound {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z h : Space d) :
    |softmaxMean φ center R u z h| ≤ ‖h‖ := by
  obtain ⟨_,hW,hZ⟩ := softmax_weight_facts hd hφ center hR hu z
  unfold softmaxMean
  rw [abs_div,abs_of_pos hZ]
  apply (div_le_iff₀ hZ).2
  have hi := softmaxMoment_integrable hd hφ center hR hu 1 z h
  have hbound := integral_mono_ae (hi.norm) (hW.const_mul ‖h‖) (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_closedBall (x:=(0:Space d)) (ε:=1))] with ξ hξ
    have hξ' : ‖ξ‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hξ
    have hinner : |inner ℝ ξ h| ≤ ‖h‖ := (abs_real_inner_le_norm _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right hξ' (norm_nonneg h)])
    have hw : 0 < softmaxWeight φ center R u z ξ := Real.exp_pos _
    simp only [pow_one,norm_mul,Real.norm_eq_abs,abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right hinner hw.le)
  rw [integral_const_mul] at hbound
  unfold softmaxZ
  simpa only [Real.norm_eq_abs,pow_one] using (norm_integral_le_integral_norm (f:=fun ξ => inner ℝ ξ h*softmaxWeight φ center R u z ξ)
    (μ:=volume.restrict (Metric.closedBall 0 1))).trans (by simpa only [pow_one] using hbound)

theorem softmax_var_bounds {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z h : Space d) :
    0 ≤ softmaxVar φ center R u z h ∧ softmaxVar φ center R u z h ≤ ‖h‖^2 := by
  let K := Metric.closedBall (0:Space d) 1
  let w := softmaxWeight φ center R u z
  let Z := softmaxZ φ center R u z
  let M := softmaxMean φ center R u z h
  let I₂ := softmaxMoment φ center R u 2 z h
  have hZ : 0 < Z := (softmax_weight_facts hd hφ center hR hu z).2.2
  have hW := (softmax_weight_facts hd hφ center hR hu z).2.1
  have hI1 := softmaxMoment_integrable hd hφ center hR hu 1 z h
  have hI2 := softmaxMoment_integrable hd hφ center hR hu 2 z h
  have hi2 : I₂ ≤ ‖h‖^2*Z := by
    unfold I₂ softmaxMoment Z softmaxZ
    rw [← integral_const_mul]
    apply integral_mono_ae hI2 (hW.const_mul (‖h‖^2))
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_closedBall (x:=(0:Space d)) (ε:=1))] with ξ hξ
    have hξ' : ‖ξ‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hξ
    have hinner : |inner ℝ ξ h| ≤ ‖h‖ :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right hξ' (norm_nonneg h)])
    have hh : (inner ℝ ξ h)^2 ≤ ‖h‖^2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hinner 2
    exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
  have hv : softmaxVar φ center R u z h = I₂/Z-M^2 := rfl
  rw [hv]
  constructor
  · have hM : M*Z = softmaxMoment φ center R u 1 z h := by
      unfold M
      rw [softmaxMoment_one,div_mul_cancel₀ _ hZ.ne']
    have hnon : 0 ≤ ∫ ξ in K, (inner ℝ ξ h-M)^2*w ξ :=
      integral_nonneg fun ξ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have he (ξ : Space d) : (inner ℝ ξ h-M)^2*w ξ =
        (inner ℝ ξ h)^2*w ξ - (2*M)*(inner ℝ ξ h*w ξ)+M^2*w ξ := by ring
    have hi1' : IntegrableOn (fun ξ => inner ℝ ξ h*w ξ) K := by simpa [w,K] using hI1
    simp_rw [he] at hnon
    have hh2 : IntegrableOn (fun ξ => (inner ℝ ξ h)^2*w ξ) K := hI2
    have hh1 : IntegrableOn (fun ξ => 2*M*(inner ℝ ξ h*w ξ)) K := hi1'.const_mul _
    have hh0 : IntegrableOn (fun ξ => M^2*w ξ) K := hW.const_mul _
    have hh21 : IntegrableOn (fun ξ => (inner ℝ ξ h)^2*w ξ-2*M*(inner ℝ ξ h*w ξ)) K := hh2.sub hh1
    rw [integral_add hh21 hh0,integral_sub hh2 hh1,integral_const_mul,integral_const_mul] at hnon
    change 0 ≤ I₂-2*M*(∫ ξ in K, inner ℝ ξ h*w ξ)+M^2*Z at hnon
    have he1 : (∫ ξ in K, inner ℝ ξ h*w ξ) = softmaxMoment φ center R u 1 z h := by simp [K,w,softmaxMoment]
    rw [he1,← hM] at hnon
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hZ).2
    nlinarith only [hnon]
  · have hh := (div_le_iff₀ hZ).2 hi2
    nlinarith [sq_nonneg M]

end RepulsiveChaos
