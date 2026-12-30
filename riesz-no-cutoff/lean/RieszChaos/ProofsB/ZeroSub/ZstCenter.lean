module

public import RieszChaos.ProofsB.VarSup.ProcessFieldCenter

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- For each row law, use the column mean of the same force and density
as in the row centring. This keeps both projections exactly zero. -/
theorem zst_field_center (μ : Measure Phase) [IsProbabilityMeasure μ]
    (K : Phase → Phase → Pos) (hK : Measurable (Function.uncurry K))
    (g : Phase → Pos →L[ℝ] ℝ) (hg : Measurable g)
    {B C : ℝ} (hB : 0 ≤ B) (hgB : ∀ x, ‖g x‖ ≤ B)
    (hcol : ∀ y, Integrable (fun x => ‖K x y‖) μ ∧ (∫ x, ‖K x y‖ ∂μ) ≤ C)
    (hki : ∀ x, Integrable (K x) μ)
    (hk0 : ∀ x, ∫ y, K x y ∂μ = 0) :
    let c (y : Phase) := -(∫ x, g x (K x y) ∂μ)
    let J (x y : Phase) := g x (K x y) + c y
    Measurable c ∧ (∀ y, |c y| ≤ B * C) ∧ Measurable (Function.uncurry J) ∧
      (∀ y, ∫ x, J x y ∂μ = 0) ∧ (∀ x, ∫ y, J x y ∂μ = 0) := by
  intro c J
  let G (x y : Phase) := g x (K x y)
  have heval : Continuous (fun q : (Pos →L[ℝ] ℝ) × Pos => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hGm : Measurable (Function.uncurry G) :=
    heval.measurable.comp ((hg.comp measurable_fst).prodMk hK)
  have hcol' (y : Phase) : Integrable (fun x => G x y) μ ∧
      (∫ x, ‖G x y‖ ∂μ) ≤ B * C := by
    have hd (x : Phase) : ‖G x y‖ ≤ B * ‖K x y‖ :=
      ((g x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hgB x) (norm_nonneg _))
    have hi := ((hcol y).1.const_mul B).mono'
      (hGm.of_uncurry_right (y := y)).aestronglyMeasurable (ae_of_all _ hd)
    refine ⟨hi, (integral_mono hi.norm ((hcol y).1.const_mul B) hd).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hcol y).2 hB
  have hprod : Integrable (Function.uncurry G) (μ.prod μ) := by
    refine (integrable_prod_iff' hGm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y => (hcol' y).1, ?_⟩
    refine (integrable_const (B * C)).mono'
      hGm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hcol' y).2
  have hc : Measurable c := hGm.stronglyMeasurable.integral_prod_left'.neg.measurable
  have hci : Integrable c μ := hprod.integral_prod_right.neg
  have hrow (x : Phase) : (∫ y, G x y ∂μ) = 0 := by
    change (∫ y, g x (K x y) ∂μ) = 0
    rw [(g x).integral_comp_comm (hki x), hk0 x, map_zero]
  have hc0 : (∫ y, c y ∂μ) = 0 := by
    dsimp only [c]
    rw [integral_neg, ← integral_integral_swap hprod]
    simp only [hrow, integral_zero, neg_zero]
  refine ⟨hc, ?_, hGm.add (hc.comp measurable_snd), ?_, ?_⟩
  · intro y
    change |-(∫ x, G x y ∂μ)| ≤ B * C
    rw [abs_neg, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (hcol' y).2
  · intro y
    change (∫ x, G x y + c y ∂μ) = 0
    rw [integral_add (hcol' y).1 (integrable_const _), integral_const, probReal_univ,
      one_smul, show c y = -(∫ x, G x y ∂μ) from rfl, add_neg_cancel]
  · intro x
    change (∫ y, G x y + c y ∂μ) = 0
    rw [integral_add ((g x).integrable_comp (hki x)) hci, hrow, hc0, add_zero]

#print axioms zst_field_center

end RieszChaos.ProofsB
