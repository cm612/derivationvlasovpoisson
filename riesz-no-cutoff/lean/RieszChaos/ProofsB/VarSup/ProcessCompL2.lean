module

public import RieszChaos.ProofsB.VarSup.Uniform
public import RieszChaos.Estimates.BackwardDefs
public import RieszChaos.Proofs.SchurOperator

@[expose] public section

open MeasureTheory Filter RieszChaos.Proofs
open scoped ENNReal NNReal

namespace RieszChaos.ProofsB

/-- A Schur kernel on the right multiplies the squared kernel norm by at
most the square of its common row and column bound. -/
theorem varSup_process_comp_right_l2 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hp : Measurable (Function.uncurry P)) (hPi : MemLp (Function.uncurry P) 2 (μ.prod μ))
    (hQ : VarSupUniform μ Q (ENNReal.ofReal M)) :
    let F := Function.uncurry (kernelComposition μ P Q)
    MemLp F 2 (μ.prod μ) ∧
      (∫ p, (F p)^2 ∂μ.prod μ) ≤ M^2 * (∫ p, (P p.1 p.2)^2 ∂μ.prod μ) := by
  intro F
  have hFm : Measurable F := by
    have hP' : Measurable (fun q : (Phase × Phase) × Phase => P q.1.1 q.2) :=
      hp.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hQ' : Measurable (fun q : (Phase × Phase) × Phase => Q q.2 q.1.2) :=
      hQ.meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact ((hP'.mul hQ').stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  let c : ℝ≥0 := ⟨M,hM⟩
  have hcoe : (c : ℝ≥0∞) = ENNReal.ofReal M := ENNReal.ofReal_coe_nnreal.symm
  have hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖Q y x‖ₑ ∂μ ≤ c := by
    rw [hcoe]
    exact Eventually.of_forall hQ.col
  have hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖Q y x‖ₑ ∂μ ≤ c := by
    rw [hcoe]
    exact Eventually.of_forall hQ.row
  have hQm : Measurable (Function.uncurry (transposedKernel Q)) :=
    hQ.meas.comp measurable_swap
  have hsq (r : ℝ) : ‖r‖ₑ ^ (2:ℕ) = ENNReal.ofReal (r^2) := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]
  have hline (x : Phase) :
      (∫⁻ y, ENNReal.ofReal ((F (x,y))^2) ∂μ) ≤
        (c : ℝ≥0∞) * ((c : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal ((P x y)^2) ∂μ) := by
    have hPx : Measurable (P x) := hp.comp (measurable_const.prodMk measurable_id)
    have h := pr_schur_lintegral_sq hQm hrow hcol (P x) hPx.aemeasurable
    simp_rw [hsq] at h
    have he (y : Phase) : (∫ z, transposedKernel Q y z * P x z ∂μ) = F (x,y) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => mul_comm (Q z y) (P x z)
    simpa only [he] using h
  have hPs : Integrable (fun p : Phase × Phase => (P p.1 p.2)^2) (μ.prod μ) := hPi.integrable_sq
  have hL : (∫⁻ p, ENNReal.ofReal ((F p)^2) ∂μ.prod μ) ≤
      ENNReal.ofReal (M^2 * (∫ p, (P p.1 p.2)^2 ∂μ.prod μ)) := by
    rw [lintegral_prod _ (hFm.pow_const 2).ennreal_ofReal.aemeasurable]
    calc
      _ ≤ ∫⁻ x, (c : ℝ≥0∞) * ((c : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal ((P x y)^2) ∂μ) ∂μ :=
        lintegral_mono hline
      _ = _ := by
        have hPm : AEMeasurable (fun p : Phase × Phase => ENNReal.ofReal ((P p.1 p.2)^2))
            (μ.prod μ) := (hp.pow_const 2).ennreal_ofReal.aemeasurable
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          ← lintegral_prod _ hPm,
          ← ofReal_integral_eq_lintegral_ofReal hPs (Eventually.of_forall fun _ => sq_nonneg _),
          hcoe, ← mul_assoc, ← pow_two, ← ENNReal.ofReal_pow hM,
          ← ENNReal.ofReal_mul (sq_nonneg M)]
  have hFi : Integrable (fun p => (F p)^2) (μ.prod μ) :=
    ⟨(hFm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
        (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).mpr hFi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall fun _ => sq_nonneg _)] at hL
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg M) (integral_nonneg fun _ => sq_nonneg _))).mp hL

/-- For symmetric (P), the two compositions in the quadratic error are
transposes. Their sum has the corresponding uniform squared-norm bound. -/
theorem varSup_process_comp_l2 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ} {B M : ℝ} (hM : 0 ≤ M)
    (hp : Measurable (Function.uncurry P))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |P x y| ≤ C) (hs : ∀ x y, P x y = P y x)
    (hQ : VarSupUniform μ Q (ENNReal.ofReal M))
    (h2 : (∫ p, (P p.1 p.2)^2 ∂μ.prod μ) ≤ B^2) :
    let H := fun x y => kernelComposition μ P Q x y + kernelComposition μ (transposedKernel Q) P x y
    MemLp (Function.uncurry H) 2 (μ.prod μ) ∧
      (∫ p, (H p.1 p.2)^2 ∂μ.prod μ) ≤ (2*M*B)^2 := by
  intro H
  obtain ⟨C, _, hC⟩ := hb
  have hPi : MemLp (Function.uncurry P) 2 (μ.prod μ) :=
    MemLp.of_bound hp.aestronglyMeasurable C (Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs, Function.uncurry] using hC p.1 p.2)
  let F := Function.uncurry (kernelComposition μ P Q)
  obtain ⟨hF, hF2⟩ := varSup_process_comp_right_l2 hM hp hPi hQ
  let G (p : Phase × Phase) := F p.swap
  have hG : MemLp G 2 (μ.prod μ) := hF.comp_measurePreserving Measure.measurePreserving_swap
  have he (p : Phase × Phase) : kernelComposition μ (transposedKernel Q) P p.1 p.2 = G p := by
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change Q z p.1 * P z p.2 = P p.2 z * Q z p.1
    rw [hs z p.2, mul_comm]
  have heq : Function.uncurry H = F + G := by
    funext p
    change F p + kernelComposition μ (transposedKernel Q) P p.1 p.2 = F p + G p
    rw [he]
  have hH : MemLp (Function.uncurry H) 2 (μ.prod μ) := heq.symm ▸ (hF.add hG)
  refine ⟨hH, ?_⟩
  have hGeq : (∫ p, (G p)^2 ∂μ.prod μ) = ∫ p, (F p)^2 ∂μ.prod μ :=
    integral_prod_swap (fun p => (F p)^2)
  calc
    (∫ p, (H p.1 p.2)^2 ∂μ.prod μ) ≤ ∫ p, 2 * ((F p)^2 + (G p)^2) ∂μ.prod μ := by
      apply integral_mono hH.integrable_sq ((hF.integrable_sq.add hG.integrable_sq).const_mul _)
      intro p
      change ((Function.uncurry H) p)^2 ≤ _
      rw [heq, Pi.add_apply]
      change (F p + G p)^2 ≤ 2 * ((F p)^2 + (G p)^2)
      nlinarith [sq_nonneg (F p - G p)]
    _ = 4 * (∫ p, (F p)^2 ∂μ.prod μ) := by
      rw [integral_const_mul, integral_add hF.integrable_sq hG.integrable_sq, hGeq]
      ring
    _ ≤ 4 * (M^2 * B^2) :=
      mul_le_mul_of_nonneg_left (hF2.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))) (by norm_num)
    _ = _ := by ring

end RieszChaos.ProofsB
