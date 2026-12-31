module

public import RieszChaos.ProofsB.ZeroSub.Zsp4Unif
public import RieszChaos.ProofsB.ZeroSub.Zsp4HS

/-! # zsp_4, uniform HS bound (B1): constant chosen before the family `F`, `Φ`, `t`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

theorem zsp4_hs_unif {α : ℝ} (hα : IsRieszExponent α) (h2 : α ≤ 2) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {Cρ CΨ : ℝ≥0∞} (hCρ : Cρ < ⊤) (hCΨ : CΨ < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ),
      (∀ z, 0 ≤ F t z) → Measurable (F t) → Measurable (Φ t 0) →
      MeasurePreserving (Φ t 0) (vlasovMeasure F 0) (vlasovMeasure F t) →
      Measurable (velocityScore F t) →
      (∀ R : ℝ, 0 < R → Measurable (fun x : Pos => regularisedRieszField α χ R F t x)) →
      (∀ x : Pos, ∫⁻ v, ENNReal.ofReal (F t (x, v)) ∂(volume : Measure Pos) ≤
        Cρ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) →
      (∀ x : Pos, ∫⁻ v, ENNReal.ofReal (‖velocityScore F t (x, v)‖ ^ 2 * F t (x, v))
        ∂(volume : Measure Pos) ≤ CΨ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) →
      ∀ R : ℝ, 0 < R → R ≤ 1 →
        ∫⁻ p, ‖regularisedPulledBackKernel α χ R F Φ t p.1 p.2‖ₑ ^ 2
          ∂((vlasovMeasure F 0).prod (vlasovMeasure F 0)) ≤ ENNReal.ofReal ((C / R) ^ 2) := by
  obtain ⟨Cs, hCs, hsq⟩ := zsp4_force_sq hα h2 hχ
  obtain ⟨CE, hCE, hEb⟩ := zsp4_field_unif hα hχ hCρ
  have hA : Cρ * (2 * Cs) < ⊤ := ENNReal.mul_lt_top hCρ (ENNReal.mul_lt_top (by norm_num) hCs)
  have hB : Cρ * zsp4Ib * (2 * (CE * CE)) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hCρ zsp4Ib_lt_top)
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hCE hCE))
  have hMtop : CΨ * zsp4Ib * (Cρ * (2 * Cs) + Cρ * zsp4Ib * (2 * (CE * CE))) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hCΨ zsp4Ib_lt_top) (ENNReal.add_lt_top.2 ⟨hA, hB⟩)
  refine ⟨Real.sqrt (CΨ * zsp4Ib * (Cρ * (2 * Cs) + Cρ * zsp4Ib * (2 * (CE * CE))) ).toReal,
    Real.sqrt_nonneg _, fun F Φ t hF0 hFm hΦm hΦmp hψm hEm hρ hΨ => ?_⟩
  have hEbd : ∀ R : ℝ, 0 < R → ∀ x : Pos, ‖regularisedRieszField α χ R F t x‖ₑ ≤ CE :=
    hEb F t hF0 hρ
  intro R hR hR1
  -- Measurability of the dominating function on `Phase × Phase`.
  have hK : Measurable fun p : Phase × Phase =>
      ‖regularisedKernel α χ R (position p.1 - position p.2)‖ :=
    ((pr_regKernel_measurable hχ hR).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).norm
  have hE : Measurable fun p : Phase × Phase =>
      ‖regularisedRieszField α χ R F t (position p.1)‖ :=
    ((hEm R hR).comp (measurable_fst.comp measurable_fst)).norm
  have hψ : Measurable fun p : Phase × Phase => ‖velocityScore F t p.1‖ :=
    (hψm.comp measurable_fst).norm
  -- The dominating function `H` of the squared kernel, at the flowed points.
  let H : Phase × Phase → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (‖velocityScore F t p.1‖ ^ 2) *
      (ENNReal.ofReal (2 * ‖regularisedKernel α χ R (position p.1 - position p.2)‖ ^ 2) +
        ENNReal.ofReal (2 * ‖regularisedRieszField α χ R F t (position p.1)‖ ^ 2))
  have hHm : Measurable H :=
    (ENNReal.measurable_ofReal.comp (hψ.pow_const 2)).mul
      ((ENNReal.measurable_ofReal.comp (measurable_const.mul (hK.pow_const 2))).add
        (ENNReal.measurable_ofReal.comp (measurable_const.mul (hE.pow_const 2))))
  -- Pointwise bound of the squared kernel by `H` at the flowed points.
  have hpt : ∀ z w : Phase, ‖regularisedPulledBackKernel α χ R F Φ t z w‖ₑ ^ 2 ≤
      H (Φ t 0 z, Φ t 0 w) := by
    intro z w
    have hreg : regularisedPulledBackKernel α χ R F Φ t z w =
        inner ℝ (velocityScore F t (Φ t 0 z))
          (regularisedKernel α χ R (position (Φ t 0 z) - position (Φ t 0 w)) -
            regularisedRieszField α χ R F t (position (Φ t 0 z))) := rfl
    rw [hreg, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    calc ENNReal.ofReal (inner ℝ (velocityScore F t (Φ t 0 z))
          (regularisedKernel α χ R (position (Φ t 0 z) - position (Φ t 0 w)) -
            regularisedRieszField α χ R F t (position (Φ t 0 z))) ^ 2)
        = ENNReal.ofReal (‖inner ℝ (velocityScore F t (Φ t 0 z))
          (regularisedKernel α χ R (position (Φ t 0 z) - position (Φ t 0 w)) -
            regularisedRieszField α χ R F t (position (Φ t 0 z)))‖ ^ 2) := by
          rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ENNReal.ofReal (‖velocityScore F t (Φ t 0 z)‖ ^ 2 *
            (2 * ‖regularisedKernel α χ R (position (Φ t 0 z) - position (Φ t 0 w))‖ ^ 2 +
              2 * ‖regularisedRieszField α χ R F t (position (Φ t 0 z))‖ ^ 2)) :=
          ENNReal.ofReal_le_ofReal (zsp4_inner_sq _ _ _)
      _ = ENNReal.ofReal (‖velocityScore F t (Φ t 0 z)‖ ^ 2) *
            (ENNReal.ofReal (2 * ‖regularisedKernel α χ R (position (Φ t 0 z) - position (Φ t 0 w))‖ ^ 2) +
              ENNReal.ofReal (2 * ‖regularisedRieszField α χ R F t (position (Φ t 0 z))‖ ^ 2)) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = H (Φ t 0 z, Φ t 0 w) := rfl
  -- Change of variables from `μ0 × μ0` to `μt × μt`.
  have hWmp : MeasurePreserving (Prod.map (Φ t 0) (Φ t 0))
      ((vlasovMeasure F 0).prod (vlasovMeasure F 0))
      ((vlasovMeasure F t).prod (vlasovMeasure F t)) := hΦmp.prod hΦmp
  have hint1 : ∫⁻ p, ‖regularisedPulledBackKernel α χ R F Φ t p.1 p.2‖ₑ ^ 2
      ∂((vlasovMeasure F 0).prod (vlasovMeasure F 0)) ≤
      ∫⁻ p, H (Prod.map (Φ t 0) (Φ t 0) p) ∂((vlasovMeasure F 0).prod (vlasovMeasure F 0)) :=
    lintegral_mono fun p => hpt p.1 p.2
  have hint2 : ∫⁻ p, H (Prod.map (Φ t 0) (Φ t 0) p)
      ∂((vlasovMeasure F 0).prod (vlasovMeasure F 0)) =
      ∫⁻ p, H p ∂((vlasovMeasure F t).prod (vlasovMeasure F t)) :=
    hWmp.lintegral_comp hHm
  -- The product of the time-`t` measures as a density on the product of Lebesgue measures.
  have hdm : Measurable fun z : Phase => ENNReal.ofReal (F t z) :=
    ENNReal.measurable_ofReal.comp hFm
  have hdens : (vlasovMeasure F t).prod (vlasovMeasure F t) =
      ((volume : Measure Phase).prod (volume : Measure Phase)).withDensity
        (fun p : Phase × Phase => ENNReal.ofReal (F t p.1) * ENNReal.ofReal (F t p.2)) := by
    rw [vlasovMeasure, prod_withDensity hdm hdm]
  have hdensm : Measurable fun p : Phase × Phase =>
      ENNReal.ofReal (F t p.1) * ENNReal.ofReal (F t p.2) :=
    (hdm.comp measurable_fst).mul (hdm.comp measurable_snd)
  -- Bound of the inner `w`-integral, uniform in `z`.
  have hinner : ∀ z : Phase,
      ∫⁻ w : Phase, (ENNReal.ofReal (F t z) * ENNReal.ofReal (F t w)) * H (z, w)
          ∂(volume : Measure Phase) ≤
        (ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) * ENNReal.ofReal (F t z)) *
          (Cρ * (2 * (ENNReal.ofReal (R ^ (-(2 : ℝ))) * Cs)) +
            Cρ * zsp4Ib * (2 * (CE * CE))) := by
    intro z
    let G1 : Pos → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (2 * ‖regularisedKernel α χ R (position z - y)‖ ^ 2)
    let c : ℝ≥0∞ := ENNReal.ofReal (2 * ‖regularisedRieszField α χ R F t (position z)‖ ^ 2)
    have hG1 : Measurable G1 :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((pr_regKernel_measurable hχ hR).comp (measurable_const.sub measurable_id)).norm.pow_const 2))
    have hfm : Measurable fun w : Phase => ENNReal.ofReal (F t w) := hdm
    have hm1 : Measurable fun w : Phase => G1 (position w) * ENNReal.ofReal (F t w) :=
      (hG1.comp measurable_fst).mul hfm
    have hm2 : Measurable fun w : Phase => c * ENNReal.ofReal (F t w) :=
      measurable_const.mul hfm
    have hsplit : ∀ w : Phase, (ENNReal.ofReal (F t z) * ENNReal.ofReal (F t w)) * H (z, w) =
        (ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) * ENNReal.ofReal (F t z)) *
          (G1 (position w) * ENNReal.ofReal (F t w) + c * ENNReal.ofReal (F t w)) := by
      intro w
      show (ENNReal.ofReal (F t z) * ENNReal.ofReal (F t w)) *
          (ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) *
            (ENNReal.ofReal (2 * ‖regularisedKernel α χ R (position z - position w)‖ ^ 2) +
              ENNReal.ofReal (2 * ‖regularisedRieszField α χ R F t (position z)‖ ^ 2))) = _
      simp only [G1, c]
      ring
    -- kernel part: `∫ G1(pos w) F(w) ≤ Cρ · 2 · (R^{-2} Cs)`
    have hKint : ∫⁻ y : Pos, G1 y * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))
        ∂(volume : Measure Pos) ≤ 2 * (ENNReal.ofReal (R ^ (-(2 : ℝ))) * Cs) := by
      calc ∫⁻ y : Pos, G1 y * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)
          = ∫⁻ y : Pos, (2 : ℝ≥0∞) * (ENNReal.ofReal (‖regularisedKernel α χ R (position z - y)‖ ^ 2) *
              ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) ∂(volume : Measure Pos) := by
            refine lintegral_congr fun y => ?_
            simp only [G1]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
            ring
        _ = (2 : ℝ≥0∞) * ∫⁻ y : Pos, ENNReal.ofReal (‖regularisedKernel α χ R (position z - y)‖ ^ 2) *
              ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) := by
            rw [lintegral_const_mul]
            exact (ENNReal.measurable_ofReal.comp
              (((pr_regKernel_measurable hχ hR).comp (measurable_const.sub measurable_id)).norm.pow_const 2)).mul
              (ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_norm).pow_const _))
        _ ≤ 2 * (ENNReal.ofReal (R ^ (-(2 : ℝ))) * Cs) :=
            mul_le_mul le_rfl (hsq R hR hR1 (position z)) zero_le zero_le
    -- field part: `c ≤ 2 (CE)²`
    have hcle : c ≤ 2 * (CE * CE) := by
      have hE' := hEbd R hR (position z)
      simp only [c]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (norm_nonneg _) 2,
        ofReal_norm]
      calc (2 : ℝ≥0∞) * ‖regularisedRieszField α χ R F t (position z)‖ₑ ^ 2
          = 2 * (‖regularisedRieszField α χ R F t (position z)‖ₑ *
              ‖regularisedRieszField α χ R F t (position z)‖ₑ) := by ring
        _ ≤ 2 * (CE * CE) := by gcongr
    have hFint : ∫⁻ w : Phase, ENNReal.ofReal (F t w) ∂(volume : Measure Phase) ≤ Cρ * zsp4Ib := by
      have h1 := zsp4_marg (G := fun _ => (1 : ℝ≥0∞)) hFm hρ measurable_const
      simp only [one_mul] at h1
      exact h1
    have hA' : ∫⁻ w : Phase, G1 (position w) * ENNReal.ofReal (F t w) ∂(volume : Measure Phase) ≤
        Cρ * (2 * (ENNReal.ofReal (R ^ (-(2 : ℝ))) * Cs)) :=
      le_trans (zsp4_marg hFm hρ hG1) (mul_le_mul le_rfl hKint zero_le zero_le)
    have hB' : ∫⁻ w : Phase, c * ENNReal.ofReal (F t w) ∂(volume : Measure Phase) ≤
        Cρ * zsp4Ib * (2 * (CE * CE)) := by
      rw [lintegral_const_mul _ hfm]
      calc c * ∫⁻ w : Phase, ENNReal.ofReal (F t w) ∂(volume : Measure Phase)
          ≤ (2 * (CE * CE)) * (Cρ * zsp4Ib) := mul_le_mul hcle hFint zero_le zero_le
        _ = Cρ * zsp4Ib * (2 * (CE * CE)) := by ring
    calc ∫⁻ w : Phase, (ENNReal.ofReal (F t z) * ENNReal.ofReal (F t w)) * H (z, w)
            ∂(volume : Measure Phase)
        = ∫⁻ w : Phase, (ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) * ENNReal.ofReal (F t z)) *
            (G1 (position w) * ENNReal.ofReal (F t w) + c * ENNReal.ofReal (F t w))
            ∂(volume : Measure Phase) := lintegral_congr fun w => hsplit w
      _ = (ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) * ENNReal.ofReal (F t z)) *
            ∫⁻ w : Phase, (G1 (position w) * ENNReal.ofReal (F t w) + c * ENNReal.ofReal (F t w))
            ∂(volume : Measure Phase) := lintegral_const_mul _ (hm1.add hm2)
      _ = (ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) * ENNReal.ofReal (F t z)) *
            (∫⁻ w : Phase, G1 (position w) * ENNReal.ofReal (F t w) ∂(volume : Measure Phase) +
              ∫⁻ w : Phase, c * ENNReal.ofReal (F t w) ∂(volume : Measure Phase)) := by
            rw [lintegral_add_left hm1]
      _ ≤ (ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) * ENNReal.ofReal (F t z)) *
            (Cρ * (2 * (ENNReal.ofReal (R ^ (-(2 : ℝ))) * Cs)) +
              Cρ * zsp4Ib * (2 * (CE * CE))) :=
            mul_le_mul le_rfl (add_le_add hA' hB') zero_le zero_le
  -- Assemble the bound.
  have hdouble : ∫⁻ p, H p ∂((vlasovMeasure F t).prod (vlasovMeasure F t)) =
      ∫⁻ z : Phase, ∫⁻ w : Phase, (ENNReal.ofReal (F t z) * ENNReal.ofReal (F t w)) * H (z, w)
        ∂(volume : Measure Phase) ∂(volume : Measure Phase) := by
    rw [hdens, lintegral_withDensity_eq_lintegral_mul _ hdensm hHm,
      lintegral_prod _ (hdensm.mul hHm).aemeasurable]
    rfl
  have hmeasz : Measurable fun z : Phase =>
      ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) * ENNReal.ofReal (F t z) :=
    (ENNReal.measurable_ofReal.comp ((hψm.norm).pow_const 2)).mul (ENNReal.measurable_ofReal.comp hFm)
  set Ein : ℝ≥0∞ := Cρ * (2 * (ENNReal.ofReal (R ^ (-(2 : ℝ))) * Cs)) +
    Cρ * zsp4Ib * (2 * (CE * CE)) with hEin_def
  have hmain : ∫⁻ z : Phase, ∫⁻ w : Phase, (ENNReal.ofReal (F t z) * ENNReal.ofReal (F t w)) * H (z, w)
        ∂(volume : Measure Phase) ∂(volume : Measure Phase) ≤ CΨ * zsp4Ib * Ein := by
    calc _ ≤ ∫⁻ z : Phase, (ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) * ENNReal.ofReal (F t z)) * Ein
          ∂(volume : Measure Phase) := lintegral_mono hinner
      _ = (∫⁻ z : Phase, ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) * ENNReal.ofReal (F t z)
            ∂(volume : Measure Phase)) * Ein := lintegral_mul_const _ hmeasz
      _ ≤ (CΨ * zsp4Ib) * Ein :=
          mul_le_mul (zsp4_mass hFm hψm hΨ) le_rfl zero_le zero_le
      _ = CΨ * zsp4Ib * Ein := rfl
  -- Replace `R^{-2}` by its lower bound `1`-dominated form.
  have hR1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (R ^ (-(2 : ℝ))) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hR hR1 (by norm_num))
  have hEin_le : Ein ≤ ENNReal.ofReal (R ^ (-(2 : ℝ))) *
      (Cρ * (2 * Cs) + Cρ * zsp4Ib * (2 * (CE * CE))) := by
    rw [hEin_def]
    calc Cρ * (2 * (ENNReal.ofReal (R ^ (-(2 : ℝ))) * Cs)) + Cρ * zsp4Ib * (2 * (CE * CE))
        ≤ ENNReal.ofReal (R ^ (-(2 : ℝ))) * (Cρ * (2 * Cs)) +
            ENNReal.ofReal (R ^ (-(2 : ℝ))) * (Cρ * zsp4Ib * (2 * (CE * CE))) :=
          add_le_add (le_of_eq (by ring)) (le_mul_of_one_le_left zero_le hR1')
      _ = ENNReal.ofReal (R ^ (-(2 : ℝ))) *
            (Cρ * (2 * Cs) + Cρ * zsp4Ib * (2 * (CE * CE))) := by ring
  have htot : ∫⁻ p, ‖regularisedPulledBackKernel α χ R F Φ t p.1 p.2‖ₑ ^ 2
      ∂((vlasovMeasure F 0).prod (vlasovMeasure F 0)) ≤
      ENNReal.ofReal (R ^ (-(2 : ℝ))) *
        (CΨ * zsp4Ib * (Cρ * (2 * Cs) + Cρ * zsp4Ib * (2 * (CE * CE)))) := by
    calc _ ≤ ∫⁻ p, H (Prod.map (Φ t 0) (Φ t 0) p) ∂((vlasovMeasure F 0).prod (vlasovMeasure F 0)) :=
          hint1
      _ = ∫⁻ p, H p ∂((vlasovMeasure F t).prod (vlasovMeasure F t)) := hint2
      _ = _ := hdouble
      _ ≤ CΨ * zsp4Ib * Ein := hmain
      _ ≤ (CΨ * zsp4Ib) * (ENNReal.ofReal (R ^ (-(2 : ℝ))) *
            (Cρ * (2 * Cs) + Cρ * zsp4Ib * (2 * (CE * CE)))) :=
          mul_le_mul le_rfl hEin_le zero_le zero_le
      _ = ENNReal.ofReal (R ^ (-(2 : ℝ))) *
            (CΨ * zsp4Ib * (Cρ * (2 * Cs) + Cρ * zsp4Ib * (2 * (CE * CE)))) := by ring
  -- Identify the right-hand side.
  set M : ℝ≥0∞ := CΨ * zsp4Ib * (Cρ * (2 * Cs) + Cρ * zsp4Ib * (2 * (CE * CE))) with hMdef
  have hreal : (Real.sqrt M.toReal / R) ^ 2 = R ^ (-(2 : ℝ)) * M.toReal := by
    rw [div_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.rpow_neg hR.le, Real.rpow_two]
    ring
  have hRHS : ENNReal.ofReal ((Real.sqrt M.toReal / R) ^ 2) =
      ENNReal.ofReal (R ^ (-(2 : ℝ))) * M := by
    rw [hreal, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ENNReal.ofReal_toReal hMtop.ne]
  rw [hRHS]
  exact htot


end RieszChaos.ProofsB
