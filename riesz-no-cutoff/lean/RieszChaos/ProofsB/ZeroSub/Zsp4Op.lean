module

public import RieszChaos.ProofsB.ZeroSub.Zsp4Field
public import RieszChaos.ProofsB.ZeroSub.Zsp4Schur
public import RieszChaos.ProofsB.ZeroSub.Zsp4Lp
public import RieszChaos.Proofs.Centring
public import RieszChaos.Setting.Linearised

/-! # zsp_4, step 3d: uniform operator bound of the regularised pulled-back kernel

For `R > 0` the operator `T` on `L²(vlasovMeasure F 0)` represented by the regularised
pulled-back kernel `regularisedPulledBackKernel α χ R F Φ t` has norm at most a constant
independent of `R`, `t`. The density facts are the hypotheses `hρ` (spatial mass) and `hΨ`
(score moment), both from the family. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- The total mass `∫⁻ A(y)` of the weight `A(y) = (1+‖y‖)^{-4}`. -/
noncomputable abbrev zsp4Ib : ℝ≥0∞ :=
  ∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)

theorem zsp4Ib_lt_top : zsp4Ib < ⊤ :=
  pr_weight_lintegral_lt_top pr_ipow4_integrable (fun y => Real.rpow_nonneg (by positivity) _)

/-- Change of variables along a measure-preserving map. -/
theorem zsp4_cv {μ0 μt : Measure Phase} {W : Phase → Phase} {g : Phase → ℝ≥0∞}
    (hg : Measurable g) (hW : Measurable W) (hmp : MeasurePreserving W μ0 μt) :
    ∫⁻ z, g (W z) ∂μ0 = ∫⁻ w, g w ∂μt := by
  rw [← lintegral_map hg hW, hmp.map_eq]

/-- The regularised kernel has the same norm at opposite arguments. -/
theorem zsp4_regKernel_neg {α : ℝ} {χ : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (h : Pos) :
    ‖regularisedKernel α χ R (-h)‖ = ‖regularisedKernel α χ R h‖ := by
  rw [regularisedKernel_of_pos hR, regularisedKernel_of_pos hR, norm_smul, norm_smul,
    norm_neg, pr_norm_riesz_neg]

/-- Inner bound: `∫⁻ v F(x',v) |K^R(x-x') - E(x)| dv` in terms of the density bound. -/
theorem zsp4_fiber_bound {α : ℝ} {χ : ℝ → ℝ} {R : ℝ} {F : ℝ → Phase → ℝ} {t : ℝ}
    {Cρ CE : ℝ≥0∞} (hCE : CE < ⊤) (hF0 : ∀ z, 0 ≤ F t z)
    (hρ : ∀ x : Pos, ∫⁻ v, ENNReal.ofReal (F t (x, v)) ∂(volume : Measure Pos) ≤
      Cρ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ))))
    (x x' : Pos) {g : Phase → ℝ≥0∞} (hg : ∀ v : Pos, g (x', v) ≤
      ENNReal.ofReal ‖regularisedKernel α χ R (x - x')‖ + CE) :
    ∫⁻ v, ENNReal.ofReal (F t (x', v)) * g (x', v) ∂(volume : Measure Pos) ≤
      Cρ * ENNReal.ofReal ((1 + ‖x'‖) ^ (-(4 : ℝ))) *
        (ENNReal.ofReal ‖regularisedKernel α χ R (x - x')‖ + CE) := by
  have hc : ENNReal.ofReal ‖regularisedKernel α χ R (x - x')‖ + CE ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hCE.ne⟩
  calc ∫⁻ v, ENNReal.ofReal (F t (x', v)) * g (x', v) ∂(volume : Measure Pos)
      ≤ ∫⁻ v, ENNReal.ofReal (F t (x', v)) *
          (ENNReal.ofReal ‖regularisedKernel α χ R (x - x')‖ + CE) ∂(volume : Measure Pos) :=
        lintegral_mono fun v => mul_le_mul_of_nonneg_left (hg v) zero_le
    _ = (∫⁻ v, ENNReal.ofReal (F t (x', v)) ∂(volume : Measure Pos)) *
          (ENNReal.ofReal ‖regularisedKernel α χ R (x - x')‖ + CE) :=
        lintegral_mul_const' _ _ hc
    _ ≤ Cρ * ENNReal.ofReal ((1 + ‖x'‖) ^ (-(4 : ℝ))) *
          (ENNReal.ofReal ‖regularisedKernel α χ R (x - x')‖ + CE) :=
        mul_le_mul_of_nonneg_right (hρ x') zero_le


/-- Weighted row integral uniform in the first argument: a regularised kernel row. -/
theorem zsp4_weighted_int {α : ℝ} {χ : ℝ → ℝ} {R : ℝ} (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hR : 0 < R) {Cr CE Cc : ℝ≥0∞} (hCc : Cc ≠ ⊤) (hCE : CE ≠ ⊤)
    (hrow : ∀ x : Pos, ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
      ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) ≤ Cr)
    (x : Pos) :
    ∫⁻ y, Cc * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) *
        (ENNReal.ofReal ‖regularisedKernel α χ R (x - y)‖ + CE) ∂(volume : Measure Pos)
      ≤ Cc * (Cr + CE * zsp4Ib) := by
  have hbk : Measurable fun y : Pos => ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) :=
    (((measurable_const.add measurable_norm).pow_const _)).ennreal_ofReal
  have hKm : Measurable fun y : Pos => ENNReal.ofReal ‖regularisedKernel α χ R (x - y)‖ :=
    ((pr_regKernel_measurable hχ hR).comp (measurable_const.sub measurable_id)).norm.ennreal_ofReal
  have hm1 : Measurable fun y : Pos => Cc * (ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) *
      ENNReal.ofReal ‖regularisedKernel α χ R (x - y)‖) :=
    measurable_const.mul (hbk.mul hKm)
  have hrow' : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) *
      ENNReal.ofReal ‖regularisedKernel α χ R (x - y)‖ ∂(volume : Measure Pos) ≤ Cr := by
    refine le_trans (lintegral_mono fun y => ?_) (hrow x)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (zsp4_regKernel_le_riesz hχ hR (x - y))) zero_le
  calc ∫⁻ y, Cc * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) *
        (ENNReal.ofReal ‖regularisedKernel α χ R (x - y)‖ + CE) ∂(volume : Measure Pos)
      = ∫⁻ y, (Cc * (ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) *
            ENNReal.ofReal ‖regularisedKernel α χ R (x - y)‖) +
          (Cc * CE) * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) ∂(volume : Measure Pos) :=
        lintegral_congr fun y => by ring
    _ = (∫⁻ y, Cc * (ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) *
            ENNReal.ofReal ‖regularisedKernel α χ R (x - y)‖) ∂(volume : Measure Pos)) +
          ∫⁻ y, (Cc * CE) * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
        lintegral_add_left hm1 _
    _ = Cc * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) *
            ENNReal.ofReal ‖regularisedKernel α χ R (x - y)‖ ∂(volume : Measure Pos)) +
          (Cc * CE) * zsp4Ib := by
        rw [lintegral_const_mul' _ _ hCc, lintegral_const_mul' _ _ (ENNReal.mul_ne_top hCc hCE)]
    _ ≤ Cc * Cr + (Cc * CE) * zsp4Ib := by
        gcongr
    _ = Cc * (Cr + CE * zsp4Ib) := by ring

end RieszChaos.ProofsB
