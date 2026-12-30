module

public import RieszChaos.ProofsB.ZeroSub.ZstCenter

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- A small convex mixture and a small field change perturb the first projection
by a uniform amount controlled by the column norm moments. -/
theorem zst_first_projection_change (μ ν : Measure Phase)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (K u v : Phase → Pos) (hK : Measurable K) (hu : Measurable u) (hv : Measurable v)
    (g : Phase → Pos →L[ℝ] ℝ) (hg : Measurable g) {B C E : ℝ} (hB : 0 ≤ B)
    (hgb : ∀ x, ‖g x‖ ≤ B) (hδ : ∀ x, ‖u x - v x‖ ≤ η * E)
    (hiμ : Integrable (fun x => ‖K x - u x‖) μ)
    (hiν : Integrable (fun x => ‖K x - u x‖) ν)
    (hμ : (∫ x, ‖K x - u x‖ ∂μ) ≤ C) (hν : (∫ x, ‖K x - u x‖ ∂ν) ≤ C) :
    let τ := ENNReal.ofReal (1 - η) • μ + ENNReal.ofReal η • ν
    |-(∫ x, g x (K x - u x) ∂μ) - -(∫ x, g x (K x - v x) ∂τ)| ≤
      η * (B * E + 2 * (B * C)) := by
  intro τ
  let G (x : Phase) := g x (K x - u x)
  let R (x : Phase) := g x (u x - v x)
  have heval : Continuous (fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hGm : Measurable G := heval.measurable.comp (hg.prodMk (hK.sub hu))
  have hRm : Measurable R := heval.measurable.comp (hg.prodMk (hu.sub hv))
  have hGb (x : Phase) : ‖G x‖ ≤ B * ‖K x - u x‖ :=
    ((g x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hgb x) (norm_nonneg _))
  have hRb (x : Phase) : ‖R x‖ ≤ B * (η * E) :=
    ((g x).le_opNorm _).trans (mul_le_mul (hgb x) (hδ x) (norm_nonneg _) hB)
  have hGiμ := (hiμ.const_mul B).mono' hGm.aestronglyMeasurable (ae_of_all _ hGb)
  have hGiν := (hiν.const_mul B).mono' hGm.aestronglyMeasurable (ae_of_all _ hGb)
  have hRiμ := (integrable_const (B * (η * E)) (μ := μ)).mono'
    hRm.aestronglyMeasurable (ae_of_all _ hRb)
  have hRiν := (integrable_const (B * (η * E)) (μ := ν)).mono'
    hRm.aestronglyMeasurable (ae_of_all _ hRb)
  have hsum (H : Phase → ℝ) (h₁ : Integrable H μ) (h₂ : Integrable H ν) :
      (∫ x, H x ∂τ) = (1 - η) * (∫ x, H x ∂μ) + η * (∫ x, H x ∂ν) := by
    unfold τ
    rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
      (h₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hη'), ENNReal.toReal_ofReal hη, smul_eq_mul, smul_eq_mul]
  have hiG : Integrable G τ :=
    (hGiμ.smul_measure ENNReal.ofReal_ne_top).add_measure (hGiν.smul_measure ENNReal.ofReal_ne_top)
  have hiR : Integrable R τ :=
    (hRiμ.smul_measure ENNReal.ofReal_ne_top).add_measure (hRiν.smul_measure ENNReal.ofReal_ne_top)
  have hdiff : (fun x => g x (K x - v x)) = fun x => G x + R x := by
    funext x
    change g x (K x - v x) = g x (K x - u x) + g x (u x - v x)
    rw [← map_add]
    congr 1
    abel
  have habs (σ : Measure Phase) [IsProbabilityMeasure σ]
      (hi : Integrable (fun x => ‖K x - u x‖) σ)
      (hb : (∫ x, ‖K x - u x‖ ∂σ) ≤ C) :
      |∫ x, G x ∂σ| ≤ B * C := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul B) (ae_of_all _ hGb)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb hB
  have har (σ : Measure Phase) [IsProbabilityMeasure σ] :
      |∫ x, R x ∂σ| ≤ B * (η * E) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (B * (η * E)))
      (ae_of_all _ hRb)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  rw [hdiff, integral_add hiG hiR, hsum G hGiμ hGiν, hsum R hRiμ hRiν]
  have he :
      -(∫ x, G x ∂μ) -
        -((1 - η) * (∫ x, G x ∂μ) + η * (∫ x, G x ∂ν) +
          ((1 - η) * (∫ x, R x ∂μ) + η * (∫ x, R x ∂ν))) =
      η * ((∫ x, G x ∂ν) - (∫ x, G x ∂μ)) +
        ((1 - η) * (∫ x, R x ∂μ) + η * (∫ x, R x ∂ν)) := by ring
  change |-(∫ x, G x ∂μ) - _| ≤ _
  rw [he]
  calc
    _ ≤ η * (|(∫ x, G x ∂ν)| + |(∫ x, G x ∂μ)|) +
          ((1 - η) * |(∫ x, R x ∂μ)| + η * |(∫ x, R x ∂ν)|) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hη]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) hη
      · refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hη, abs_of_nonneg (sub_nonneg.mpr hη')]
    _ ≤ η * (B * C + B * C) + ((1 - η) * (B * (η * E)) + η * (B * (η * E))) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add (habs ν hiν hν) (habs μ hiμ hμ)) hη)
        (add_le_add (mul_le_mul_of_nonneg_left (har μ) (sub_nonneg.mpr hη'))
          (mul_le_mul_of_nonneg_left (har ν) hη))
    _ = _ := by ring

#print axioms zst_first_projection_change

end RieszChaos.ProofsB
