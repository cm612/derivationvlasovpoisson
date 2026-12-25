module

public import RieszChaos.ProofsB.VarSup.ProductRate
public import RieszChaos.ProofsB.VarSup.PairRate
public import RieszChaos.ProofsB.VarSup.PhysicalBound

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

private theorem varSup_accel_le (α : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (Z : Config N) (i : Fin N) :
    ‖rieszAcceleration α Z i‖ₑ ≤
      (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, varSupSing α (Z i).1 (Z j).1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold rieszAcceleration
  rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hn.le), ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]
  apply mul_le_mul_right
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg _)]
  apply Finset.sum_le_sum
  intro j _
  let x := (Z i).1 - (Z j).1
  change ENNReal.ofReal ‖rieszKernel α x‖ ≤ 1 + ENNReal.ofReal (‖x‖ ^ (-α))
  by_cases hx : x = 0
  · simp [hx, rieszKernel_zero]
  · rw [norm_rieszKernel α hx]
    exact le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ 1 from zero_le_one)

private theorem varSup_rate_cancel {f : Phase → ℝ} (hf : ∀ x, 0 < f x)
    (hm : Measurable f) (hd : ContDiff ℝ 1 f) (V : Phase → ℝ≥0∞) (hV : Measurable V) :
    (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖ / f x) * V x ∂oneParticleMeasure f) =
      ∫⁻ x, ‖fderiv ℝ f x‖ₑ * V x := by
  have hD : Measurable (fun x => ENNReal.ofReal (‖fderiv ℝ f x‖ / f x)) :=
    (((hd.continuous_fderiv one_ne_zero).norm.measurable).div hm).ennreal_ofReal
  unfold oneParticleMeasure
  have hM : Measurable (fun x => ENNReal.ofReal (‖fderiv ℝ f x‖ / f x) * V x) := hD.mul hV
  rw [lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hM]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (f x) * (ENNReal.ofReal (‖fderiv ℝ f x‖ / f x) * V x) =
    ‖fderiv ℝ f x‖ₑ * V x
  rw [← mul_assoc, ← ENNReal.ofReal_mul (hf x).le, ← ofReal_norm,
    mul_comm (f x), div_mul_cancel₀ _ (hf x).ne']

set_option maxHeartbeats 450000 in
theorem varSup_rate_integral {α : ℝ} (_hα : 2 < α ∧ α < 3) {f : Phase → ℝ}
    (hf : IsPositiveProbabilityDensity f) (hd : ContDiff ℝ 1 f)
    (N : ℕ) (hN : 2 ≤ N) (C : ℝ≥0∞)
    (hr : ∀ x : Pos, (∫⁻ y, varSupSing α x y.1 ∂oneParticleMeasure f) ≤ C) :
    (∫⁻ Z : Config N, ‖varSupRate α f Z‖ₑ) ≤
      (N : ℝ≥0∞) * ((∫⁻ x, ‖fderiv ℝ f x‖ₑ * ‖x.2‖ₑ) + (∫⁻ x, ‖fderiv ℝ f x‖ₑ) * C) := by
  let μ := oneParticleMeasure f
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_oneParticleMeasure_of_density hf
  let W (x : Phase) := ENNReal.ofReal (‖fderiv ℝ f x‖ / f x)
  let K (x y : Phase) := varSupSing α x.1 y.1
  let H (Z : Config N) := ∑ i, W (Z i) *
    (‖(Z i).2‖ₑ + (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i, K (Z i) (Z j))
  have hm := hd.continuous.measurable
  have hW : Measurable W :=
    (((hd.continuous_fderiv one_ne_zero).norm.measurable).div hm).ennreal_ofReal
  have hK : Measurable (Function.uncurry K) := by
    unfold Function.uncurry K varSupSing
    have hm' : Measurable (fun p : Phase × Phase => ‖p.1.1-p.2.1‖) :=
      (measurable_fst.fst.sub measurable_snd.fst).norm
    exact measurable_const.add (hm'.pow_const _).ennreal_ofReal
  have hH : Measurable H := by
    unfold H
    apply Finset.measurable_sum
    intro i _
    have hi : Measurable (fun Z : Config N => Z i) := measurable_pi_apply i
    refine (hW.comp hi).mul (hi.snd.eNorm.add (measurable_const.mul ?_))
    apply Finset.measurable_sum
    intro j _
    unfold K varSupSing
    have hj : Measurable (fun Z : Config N => Z j) := measurable_pi_apply j
    have hm' : Measurable (fun Z : Config N => ‖(Z i).1-(Z j).1‖) :=
      (hi.fst.sub hj.fst).norm
    exact measurable_const.add (hm'.pow_const _).ennreal_ofReal
  have hpd : Measurable (productDensity (N := N) f) := by
    unfold productDensity
    exact Finset.measurable_prod _ fun i _ => hm.comp (measurable_pi_apply i)
  have hpt (Z : Config N) : ‖varSupRate α f Z‖ₑ ≤ ENNReal.ofReal (productDensity f Z) * H Z := by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (varSup_rate_le α hd hf.positive Z)).trans ?_
    rw [ENNReal.ofReal_mul (productDensity_nonneg (fun z => (hf.positive z).le) Z)]
    apply mul_le_mul_right
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg
      (div_nonneg (norm_nonneg _) (hf.positive (Z i)).le) (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
    unfold H
    apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) (hf.positive (Z i)).le),
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
    exact mul_le_mul_right (add_le_add (le_refl _) (varSup_accel_le α hN Z i)) _
  have hν : Measure.pi (fun _ : Fin N => μ) = volume.withDensity (fun Z => ENNReal.ofReal (productDensity f Z)) :=
    initialProductLaw_eq_withDensity_productDensity hm (fun z => (hf.positive z).le)
  have hV := varSup_rate_cancel hf.positive hm hd (fun x => ‖x.2‖ₑ) measurable_snd.eNorm
  have hU := varSup_rate_cancel hf.positive hm hd (fun _ => 1) measurable_const
  simp only [mul_one] at hU
  calc
    _ ≤ ∫⁻ Z : Config N, ENNReal.ofReal (productDensity f Z) * H Z := lintegral_mono hpt
    _ = ∫⁻ Z : Config N, H Z ∂(Measure.pi fun _ : Fin N => μ) := by
      rw [hν, lintegral_withDensity_eq_lintegral_mul _ hpd.ennreal_ofReal hH]
      rfl
    _ ≤ (N : ℝ≥0∞) * ((∫⁻ x, W x * ‖x.2‖ₑ ∂μ) + (∫⁻ x, W x ∂μ) * C) :=
      varSup_pair_rate μ N hN W K hW hK C (fun x => hr x.1)
    _ = _ := by rw [hV,hU]

end RieszChaos.ProofsB
