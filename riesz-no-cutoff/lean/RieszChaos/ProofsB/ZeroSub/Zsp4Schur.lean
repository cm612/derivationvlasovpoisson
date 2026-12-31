module

public import RieszChaos.Proofs.KernelAdjoint

/-! # zsp_4, step 3a: a weighted Schur test in lintegral form (abstract)

If `|h z| ≤ p z ∫ κ(z,z') |f z'| dμ(z')` with a row bound `∫ κ(z,·) ≤ cr` and the weighted column
bound `∫ p(z)² κ(z,z') dμ(z) ≤ cc`, then `∫ h² ≤ cr cc ∫ f²`. No boundedness of `κ` is needed. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

theorem zsp4_schur_abs {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {p : X → ℝ} (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z)
    {κ : X → X → ℝ} (hκ : Measurable (Function.uncurry κ))
    (hκ0 : ∀ z z', 0 ≤ κ z z') {f : X → ℝ} (hf : AEMeasurable f μ) {h : X → ℝ}
    {cr cc : ℝ≥0∞} (hcr : cr ≠ ⊤)
    (hpt : ∀ᵐ z ∂μ, ENNReal.ofReal |h z| ≤
      ENNReal.ofReal (p z) * ∫⁻ z', ENNReal.ofReal (κ z z' * |f z'|) ∂μ)
    (hrow : ∀ z, ∫⁻ z', ENNReal.ofReal (κ z z') ∂μ ≤ cr)
    (hcol : ∀ z', ∫⁻ z, ENNReal.ofReal (p z ^ 2 * κ z z') ∂μ ≤ cc) :
    ∫⁻ z, ENNReal.ofReal (h z ^ 2) ∂μ ≤ cr * (cc * ∫⁻ z', ENNReal.ofReal (f z' ^ 2) ∂μ) := by
  have hsqf : ∀ z', ENNReal.ofReal |f z'| ^ 2 = ENNReal.ofReal (f z' ^ 2) := fun z' => by
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  -- per point: `h² ≤ p² cr J(z)` with `J(z) = ∫ κ f²`
  have hstepA : ∀ᵐ z ∂μ, ENNReal.ofReal (h z ^ 2) ≤
      ENNReal.ofReal (p z ^ 2) * (cr * ∫⁻ z', ENNReal.ofReal (κ z z') * ENNReal.ofReal (f z' ^ 2) ∂μ) := by
    filter_upwards [hpt] with z hpz
    have hsq : ENNReal.ofReal (h z ^ 2) = ENNReal.ofReal |h z| ^ 2 := by
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hI : ∫⁻ z', ENNReal.ofReal (κ z z' * |f z'|) ∂μ =
        ∫⁻ z', ENNReal.ofReal (κ z z') * ENNReal.ofReal |f z'| ∂μ :=
      lintegral_congr fun z' => ENNReal.ofReal_mul (hκ0 z z')
    have hI2 : ∫⁻ z', ENNReal.ofReal (κ z z') * ENNReal.ofReal |f z'| ^ 2 ∂μ =
        ∫⁻ z', ENNReal.ofReal (κ z z') * ENNReal.ofReal (f z' ^ 2) ∂μ :=
      lintegral_congr fun z' => by rw [hsqf z']
    have hmκ : Measurable fun z' => ENNReal.ofReal (κ z z') :=
      (hκ.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have hmf : AEMeasurable (fun z' => ENNReal.ofReal |f z'|) μ :=
      ((continuous_abs.measurable.comp_aemeasurable hf)).ennreal_ofReal
    have hCS := RieszChaos.Proofs.op_lintegral_cs (μ := μ) (a := fun z' => ENNReal.ofReal (κ z z'))
      (b := fun z' => ENNReal.ofReal |f z'|) hmκ.aemeasurable hmf
    have hrow' := hrow z
    calc ENNReal.ofReal (h z ^ 2) = ENNReal.ofReal |h z| ^ 2 := hsq
      _ ≤ (ENNReal.ofReal (p z) * ∫⁻ z', ENNReal.ofReal (κ z z' * |f z'|) ∂μ) ^ 2 :=
          pow_le_pow_left₀ zero_le hpz 2
      _ = ENNReal.ofReal (p z ^ 2) * (∫⁻ z', ENNReal.ofReal (κ z z') * ENNReal.ofReal |f z'| ∂μ) ^ 2 := by
          rw [hI, mul_pow, ENNReal.ofReal_pow (hp0 z)]
      _ ≤ ENNReal.ofReal (p z ^ 2) * ((∫⁻ z', ENNReal.ofReal (κ z z') ∂μ) *
            ∫⁻ z', ENNReal.ofReal (κ z z') * ENNReal.ofReal |f z'| ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hCS zero_le
      _ ≤ ENNReal.ofReal (p z ^ 2) * (cr * ∫⁻ z', ENNReal.ofReal (κ z z') * ENNReal.ofReal (f z' ^ 2) ∂μ) := by
          rw [hI2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrow' zero_le) zero_le
  have hmeasΦ : AEMeasurable (fun q : X × X => ENNReal.ofReal (p q.1 ^ 2) *
      (ENNReal.ofReal (κ q.1 q.2) * ENNReal.ofReal (f q.2 ^ 2))) (μ.prod μ) := by
    have h1 : AEMeasurable (fun q : X × X => ENNReal.ofReal (p q.1 ^ 2)) (μ.prod μ) :=
      (((hp.pow_const 2).ennreal_ofReal).comp measurable_fst).aemeasurable
    have h2 : AEMeasurable (fun q : X × X => ENNReal.ofReal (κ q.1 q.2)) (μ.prod μ) :=
      hκ.ennreal_ofReal.aemeasurable
    have h3 : AEMeasurable (fun q : X × X => ENNReal.ofReal (f q.2 ^ 2)) (μ.prod μ) :=
      ((hf.pow_const 2).ennreal_ofReal).comp_snd
    exact h1.mul (h2.mul h3)
  -- integrate in `z`, use Tonelli, then the column bound
  have hinner : ∀ z', ∫⁻ z, ENNReal.ofReal (p z ^ 2) * (ENNReal.ofReal (κ z z') *
      ENNReal.ofReal (f z' ^ 2)) ∂μ ≤ cc * ENNReal.ofReal (f z' ^ 2) := by
    intro z'
    calc ∫⁻ z, ENNReal.ofReal (p z ^ 2) * (ENNReal.ofReal (κ z z') * ENNReal.ofReal (f z' ^ 2)) ∂μ
        = ∫⁻ z, ENNReal.ofReal (p z ^ 2 * κ z z') * ENNReal.ofReal (f z' ^ 2) ∂μ :=
          lintegral_congr fun z => by rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      _ = (∫⁻ z, ENNReal.ofReal (p z ^ 2 * κ z z') ∂μ) * ENNReal.ofReal (f z' ^ 2) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ cc * ENNReal.ofReal (f z' ^ 2) := mul_le_mul_of_nonneg_right (hcol z') zero_le
  calc ∫⁻ z, ENNReal.ofReal (h z ^ 2) ∂μ
      ≤ ∫⁻ z, ENNReal.ofReal (p z ^ 2) * (cr * ∫⁻ z', ENNReal.ofReal (κ z z') *
          ENNReal.ofReal (f z' ^ 2) ∂μ) ∂μ := lintegral_mono_ae hstepA
    _ = cr * ∫⁻ z, ∫⁻ z', ENNReal.ofReal (p z ^ 2) * (ENNReal.ofReal (κ z z') *
          ENNReal.ofReal (f z' ^ 2)) ∂μ ∂μ := by
        rw [← lintegral_const_mul' _ _ hcr]
        refine lintegral_congr fun z => ?_
        rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = cr * ∫⁻ z', ∫⁻ z, ENNReal.ofReal (p z ^ 2) * (ENNReal.ofReal (κ z z') *
          ENNReal.ofReal (f z' ^ 2)) ∂μ ∂μ := by
        rw [lintegral_lintegral_swap hmeasΦ]
    _ ≤ cr * ∫⁻ z', cc * ENNReal.ofReal (f z' ^ 2) ∂μ :=
        mul_le_mul_of_nonneg_left (lintegral_mono hinner) zero_le
    _ = cr * (cc * ∫⁻ z', ENNReal.ofReal (f z' ^ 2) ∂μ) := by
        rw [lintegral_const_mul'' _ ((hf.pow_const 2).ennreal_ofReal)]

end RieszChaos.ProofsB
