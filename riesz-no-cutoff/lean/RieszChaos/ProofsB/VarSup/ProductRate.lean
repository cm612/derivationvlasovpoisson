module

public import RieszChaos.Proofs.PulledBackContinuity
public import RieszChaos.Information.PosteriorMeasure

/-! # Transport derivatives of product densities -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory

noncomputable def varSupRate (α : ℝ) (f : Phase → ℝ) {N : ℕ} (Z : Config N) :=
  fderiv ℝ (productDensity (N := N) f) Z (rieszParticleField α Z)

theorem varSup_prod_smooth {f : Phase → ℝ} (hf : ContDiff ℝ 1 f) (N : ℕ) :
    ContDiff ℝ 1 (productDensity (N := N) f) := by
  unfold productDensity
  exact contDiff_prod fun i _ => hf.comp
    ((ContinuousLinearMap.proj i : Config N →L[ℝ] Phase).contDiff)

theorem varSup_rate_meas (α : ℝ) {f : Phase → ℝ} (hf : ContDiff ℝ 1 f) (N : ℕ) :
    Measurable (varSupRate (N := N) α f) := by
  have hpos (i : Fin N) : Measurable (fun Z : Config N => configPosition Z i) :=
    (measurable_pi_apply i).fst
  have hacc (i : Fin N) : Measurable (fun Z : Config N => rieszAcceleration α Z i) := by
    unfold rieszAcceleration
    exact (Finset.measurable_sum _ fun j _ =>
      (Proofs.pr_rieszKernel_measurable α).comp ((hpos i).sub (hpos j))).const_smul ((N : ℝ)⁻¹)
  have hfield : Measurable (rieszParticleField (N := N) α) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply i).snd.prodMk (hacc i)
  exact ((varSup_prod_smooth hf N).continuous_fderiv_apply one_ne_zero).measurable.comp
    (measurable_id.prodMk hfield)

private theorem varSup_rate_eq (α : ℝ) {f : Phase → ℝ} (hf : ContDiff ℝ 1 f)
    {N : ℕ} (Z : Config N) :
    varSupRate α f Z = ∑ i : Fin N, (∏ j ∈ Finset.univ.erase i, f (Z j)) *
      fderiv ℝ f (Z i) (rieszParticleField α Z i) := by
  let L (i : Fin N) : Config N →L[ℝ] Phase := ContinuousLinearMap.proj i
  have h (i : Fin N) : HasFDerivAt (fun X : Config N => f (X i))
      ((fderiv ℝ f (Z i)).comp (L i)) Z :=
    (hf.differentiable (by norm_num) (Z i)).hasFDerivAt.comp Z (L i).hasFDerivAt
  have hp := HasFDerivAt.finsetProd (u := Finset.univ)
    (g := fun (i : Fin N) (X : Config N) => f (X i))
    (g' := fun i => (fderiv ℝ f (Z i)).comp (L i)) (fun i _ => h i)
  unfold varSupRate productDensity
  rw [hp.fderiv]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ (rieszParticleField α Z))
    (fun i => (∏ j ∈ Finset.univ.erase i, f (Z j)) • ((fderiv ℝ f (Z i)).comp (L i))) Finset.univ

theorem varSup_rate_le (α : ℝ) {f : Phase → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : ∀ x, 0 < f x) {N : ℕ} (Z : Config N) :
    ‖varSupRate α f Z‖ ≤ productDensity f Z *
      ∑ i, (‖fderiv ℝ f (Z i)‖ / f (Z i)) * (‖(Z i).2‖ + ‖rieszAcceleration α Z i‖) := by
  rw [varSup_rate_eq α hf Z, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hfac : 0 ≤ ∏ j ∈ Finset.univ.erase i, f (Z j) :=
    Finset.prod_nonneg fun j _ => (hp (Z j)).le
  have hfield : ‖rieszParticleField α Z i‖ ≤ ‖(Z i).2‖ + ‖rieszAcceleration α Z i‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  rw [norm_mul, Real.norm_of_nonneg hfac]
  calc
    _ ≤ (∏ j ∈ Finset.univ.erase i, f (Z j)) *
        (‖fderiv ℝ f (Z i)‖ * (‖(Z i).2‖ + ‖rieszAcceleration α Z i‖)) :=
      mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hfield (norm_nonneg _))) hfac
    _ = _ := by
      rw [productDensity, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      field_simp [(hp (Z i)).ne']

end RieszChaos.ProofsB
