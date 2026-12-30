module

public import RieszChaos.Proofs.BeApplyCent

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs

private theorem varSup_field_proj_meas {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (g : Phase → Pos →L[ℝ] ℝ) (hg : Measurable g) :
    Measurable (fun p : Phase × Phase => g p.1 (linearisedForceKernel α f s p.1 p.2)) := by
  have hp : Measurable (fun x : Phase => position x) := measurable_fst
  have hk : Measurable (fun p : Phase × Phase => linearisedForceKernel α f s p.1 p.2) :=
    ((pr_rieszKernel_measurable α).comp ((hp.comp measurable_fst).sub (hp.comp measurable_snd))).sub
      ((pr_field_measurable hf hs).comp (hp.comp measurable_fst))
  have heval : Continuous (fun q : (Pos →L[ℝ] ℝ) × Pos => q.1 q.2) := by fun_prop
  exact heval.measurable.comp ((hg.comp measurable_fst).prodMk hk)

private theorem varSup_field_proj_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) [IsProbabilityMeasure (vlasovMeasure f s)]
    (g : Phase → Pos →L[ℝ] ℝ) (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖g x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Phase,
      Integrable (fun x => g x (linearisedForceKernel α f s x y)) (vlasovMeasure f s) ∧
      (∫ x, ‖g x (linearisedForceKernel α f s x y)‖ ∂vlasovMeasure f s) ≤ C := by
  obtain ⟨Kr, hKr, hk⟩ := be_K_norm_bound hf hα
  obtain ⟨Ce, hCe, hfield⟩ := pr_field_bounded hf.toC2
  refine ⟨B * (Kr + Ce), mul_nonneg hB (add_nonneg hKr hCe), fun y => ?_⟩
  let w (x : Phase) := B * (‖rieszKernel α (x.1 - y.1)‖ + Ce)
  have hwi : Integrable w (vlasovMeasure f s) :=
    ((hk s hs y.1).1.add (integrable_const Ce)).const_mul B
  have hw (x : Phase) : ‖g x (linearisedForceKernel α f s x y)‖ ≤ w x := by
    calc
      _ ≤ ‖g x‖ * ‖linearisedForceKernel α f s x y‖ := (g x).le_opNorm _
      _ ≤ B * ‖linearisedForceKernel α f s x y‖ := mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
      _ ≤ w x := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add le_rfl (hfield s hs x.1))) hB
  have hgi := hwi.mono' ((varSup_field_proj_meas hf hs g hg).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ hw)
  refine ⟨hgi, (integral_mono hgi.norm hwi hw).trans ?_⟩
  unfold w
  rw [integral_const_mul, integral_add (hk s hs y.1).1 (integrable_const Ce),
    integral_const, probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hk s hs y.1).2 le_rfl) hB

/-- A bounded measurable linear functional applied to the force kernel
is integrable in its first coordinate. -/
theorem varSup_field_proj_int {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) [IsProbabilityMeasure (vlasovMeasure f s)]
    (g : Phase → Pos →L[ℝ] ℝ) (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖g x‖ ≤ B) (y : Phase) :
    Integrable (fun x => g x (linearisedForceKernel α f s x y)) (vlasovMeasure f s) := by
  obtain ⟨_, _, h⟩ := varSup_field_proj_bound hα hf hs g hg hB hb
  exact (h y).1

/-- Subtracting the first-coordinate mean of the projected force kernel
makes both coordinate means vanish. -/
theorem varSup_field_center {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) [IsProbabilityMeasure (vlasovMeasure f s)]
    (g : Phase → Pos →L[ℝ] ℝ) (c : Phase → ℝ) (hg : Measurable g) (hc : Measurable c)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖g x‖ ≤ B)
    (hp : ∀ y, c y = -(∫ x, g x (linearisedForceKernel α f s x y) ∂vlasovMeasure f s)) :
    let H := fun x y => g x (linearisedForceKernel α f s x y) + c y
    Measurable (Function.uncurry H) ∧
      (∀ y, ∫ x, H x y ∂vlasovMeasure f s = 0) ∧
      (∀ x, ∫ y, H x y ∂vlasovMeasure f s = 0) := by
  let μ := vlasovMeasure f s
  let G (x y : Phase) := g x (linearisedForceKernel α f s x y)
  have hGm : Measurable (Function.uncurry G) := varSup_field_proj_meas hf hs g hg
  obtain ⟨C, hC, hcol⟩ := varSup_field_proj_bound hα hf hs g hg hB hb
  have hprod : Integrable (Function.uncurry G) (μ.prod μ) := by
    refine (integrable_prod_iff' hGm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y => (hcol y).1, ?_⟩
    refine (integrable_const C).mono' hGm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hcol y).2
  have hci : Integrable c μ := by
    rw [show c = fun y => -(∫ x, G x y ∂μ) from funext hp]
    exact hprod.integral_prod_right.neg
  have hforce (x : Phase) : Integrable (fun y => linearisedForceKernel α f s x y) μ :=
    (be_K_row_int hf hα hs x.1).sub (integrable_const _)
  have hrow (x : Phase) : (∫ y, G x y ∂μ) = 0 := by
    change (∫ y, g x (linearisedForceKernel α f s x y) ∂μ) = 0
    rw [(g x).integral_comp_comm (hforce x)]
    change g x (∫ y : Phase, rieszKernel α (x.1 - y.1) - rieszField α f s x.1
      ∂vlasovMeasure f s) = 0
    rw [integral_sub (be_K_row_int hf hα hs x.1) (integrable_const _), integral_const,
      probReal_univ, one_smul, be_E_eq hf hs, sub_self, map_zero]
  have hc0 : (∫ y, c y ∂μ) = 0 := by
    rw [show c = fun y => -(∫ x, G x y ∂μ) from funext hp, integral_neg,
      ← integral_integral_swap hprod]
    simp only [hrow, integral_zero, neg_zero]
  refine ⟨hGm.add (hc.comp measurable_snd), ?_, ?_⟩
  · intro y
    change (∫ x, G x y + c y ∂μ) = 0
    rw [integral_add (hcol y).1 (integrable_const _), integral_const, probReal_univ,
      one_smul, show c y = -(∫ x, G x y ∂μ) from hp y, add_neg_cancel]
  · intro x
    change (∫ y, G x y + c y ∂μ) = 0
    rw [integral_add ((g x).integrable_comp (hforce x)) hci, hrow, hc0, add_zero]

end RieszChaos.ProofsB
