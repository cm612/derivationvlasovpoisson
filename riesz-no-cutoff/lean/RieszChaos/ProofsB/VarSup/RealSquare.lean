module

public import RieszChaos.ProofsB.VarSup.Square

/-! # The real-valued convolution of the time-integrated kernel -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function Set
open scoped ENNReal

variable {X : Type} [MeasurableSpace X]

theorem varSupP_row {μ : Measure X} [IsProbabilityMeasure μ]
    {K : ℝ → X → X → ℝ≥0∞} {α T : ℝ} {R : ℝ≥0∞}
    (h : VarSupRows μ K α T R) (_hT : 0 < T) :
    ∀ x, (∫⁻ y, varSupP K T x y ∂μ) ≤ ENNReal.ofReal T * R := by
  intro x
  let ν := (volume : Measure ℝ).restrict (Icc 0 T)
  have hm : Measurable (fun p : X × ℝ => K p.2 x p.1) :=
    h.meas.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  change (∫⁻ y, ∫⁻ s, K s x y ∂ν ∂μ) ≤ _
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : ℝ, R ∂ν :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono (fun s hs => h.row s hs x))
    _ = _ := by rw [lintegral_const, mul_comm]; simp [ν, Real.volume_Icc]

theorem varSup_real_square_HS {μ : Measure X} [IsProbabilityMeasure μ]
    {K : ℝ → X → X → ℝ≥0∞} {α T : ℝ} {R : ℝ≥0∞}
    (h : VarSupRows μ K α T R) (hα : 2 < α ∧ α < 3) (hT : 0 < T) (hR : R < ⊤) :
    let P := fun x y => (varSupP K T x y).toReal
    IsHilbertSchmidtKernel μ (fun x z => ∫ y, P x y * P y z ∂μ) := by
  let P := varSupP K T
  have hp : Measurable (uncurry P) :=
    varSupKernel_integral_meas (volume.restrict (Icc 0 T)) K h.meas
  have hm (x : X) : Measurable (P x) := hp.of_uncurry_left
  have hs (x y : X) : P x y = P y x := lintegral_congr fun s => h.symm s x y
  have hfin (x : X) : ∀ᵐ y ∂μ, P x y < ⊤ :=
    ae_lt_top (hm x) ((varSupP_row h hT x).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR)).ne
  have he (x z : X) :
      (∫ y, (P x y).toReal * (P y z).toReal ∂μ) = (varSupSquare μ P x z).toReal := by
    have hz : Measurable (fun y => P y z) := hp.comp (measurable_id.prodMk measurable_const)
    simp only [← ENNReal.toReal_mul, varSupSquare]
    refine integral_toReal ((hm x).mul hz).aemeasurable ?_
    filter_upwards [hfin x, hfin z] with y hxy hzy
    exact ENNReal.mul_lt_top hxy (by rwa [hs y z])
  change IsHilbertSchmidtKernel μ (fun x z => ∫ y, (P x y).toReal * (P y z).toReal ∂μ)
  simp_rw [he]
  exact (varSupSquare_HS h hα hT hR).2

end RieszChaos.ProofsB
