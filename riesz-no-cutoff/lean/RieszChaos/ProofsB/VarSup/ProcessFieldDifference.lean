module

public import RieszChaos.ProofsB.VarSup.ProcessAuxUniform

@[expose] public section

open MeasureTheory Filter RieszChaos.Proofs
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

private theorem varSup_cut_kernel_norm (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (u : Pos) : ‖regularisedKernel α χ R u‖ ≤ ‖rieszKernel α u‖ := by
  have hr := div_nonneg (norm_nonneg u) hR.le
  rw [regularisedKernel_of_pos hR, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hχ.le_one hr))]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ (hχ.nonneg hr))
    (norm_nonneg _)).trans_eq (one_mul _)

private theorem varSup_reg_field_integral (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) {R s : ℝ} (hR : 0 < R) (hs : s ∈ profileTimeInterval T) (x : Pos) :
    (∫ y : Phase, regularisedKernel α χ R (x-y.1) ∂vlasovMeasure f s) =
      regularisedRieszField α χ R f s x :=
  (pr_vlasov_integral hf.toC2 hs _).trans
    (pr_fubini_bounded hf.toC2 hs (pr_regKernel_measurable hχ hR)
      (pr_regKernel_bound hα hχ hR) x)

private theorem varSup_diff_row {γ : ℝ} (hf : BaseProfile α T f) (hγ : IsRieszExponent γ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun y : Phase => ‖rieszKernel γ (x-y.1)‖) (vlasovMeasure f s) ∧
      (∫ y : Phase, ‖rieszKernel γ (x-y.1)‖ ∂vlasovMeasure f s) ≤ M := by
  obtain ⟨M, hM, hm⟩ := varSup_aux_row hf hγ
  refine ⟨M, hM, fun s hs x => ?_⟩
  simp_rw [be_K_norm_comm γ x]
  exact hm s hs x

private theorem varSup_reg_field_row (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {μ : Measure Phase} (x : Pos)
    (hi : Integrable (fun y : Phase => ‖rieszKernel α (x-y.1)‖) μ) :
    Integrable (fun y : Phase => regularisedKernel α χ R (x-y.1)) μ :=
  hi.mono' ((pr_regKernel_measurable hχ hR).comp
    (measurable_const.sub measurable_fst)).aestronglyMeasurable
    (Eventually.of_forall fun y => varSup_cut_kernel_norm hχ hR (x-y.1))

/-- The regularized, centered kernel is uniformly dominated by the
uncut force norm plus a constant. -/
theorem varSup_reg_field_bound (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
      |regularisedLinearisedKernel α χ R f s x y| ≤ C * (1 + ‖rieszKernel α (x.1-y.1)‖) := by
  obtain ⟨B, hB, hb⟩ := pr_score_bound hf.toC2
  obtain ⟨M, hM, hrow⟩ := varSup_diff_row hf hα
  refine ⟨B * (M+1), by positivity, fun R hR s hs x y => ?_⟩
  have hi := varSup_reg_field_row hχ hR x.1 (hrow s hs x.1).1
  have hE : ‖regularisedRieszField α χ R f s x.1‖ ≤ M := by
    rw [← varSup_reg_field_integral hf hα hχ hR hs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hi.norm (hrow s hs x.1).1
        (fun z => varSup_cut_kernel_norm hχ hR (x.1-z.1))).trans (hrow s hs x.1).2)
  let K := ‖rieszKernel α (x.1-y.1)‖
  have hK : 0 ≤ K := norm_nonneg _
  have hforce : ‖regularisedForceKernel α χ R f s x y‖ ≤ K + M :=
    (norm_sub_le _ _).trans (add_le_add (varSup_cut_kernel_norm hχ hR (x.1-y.1)) hE)
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hb s hs x) hforce (norm_nonneg _) hB).trans (by
      change B * (K+M) ≤ B * (M+1) * (1+K)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB
      nlinarith [mul_nonneg hM hK]))

/-- Removing the force cutoff gains the difference in the two Riesz
exponents, including for the centering field. -/
theorem varSup_force_diff {β : ℝ} (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hβ : IsRieszExponent β) (hab : α < β) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
      |linearisedKernel α f s x y - regularisedLinearisedKernel α χ R f s x y| ≤
        (C * (2*R)^(β-α)) * (1 + ‖rieszKernel β (x.1-y.1)‖) := by
  obtain ⟨B, hB, hb⟩ := pr_score_bound hf.toC2
  obtain ⟨M, hM, hrow⟩ := varSup_diff_row hf hβ
  obtain ⟨_, _, hrowα⟩ := varSup_diff_row hf hα
  refine ⟨B * (M+1), by positivity, fun R hR s hs x y => ?_⟩
  let d : ℝ := (2*R)^(β-α)
  have hd : 0 ≤ d := Real.rpow_nonneg (by positivity) _
  have hdiff (u : Pos) : ‖rieszKernel α u - regularisedKernel α χ R u‖ ≤ d * ‖rieszKernel β u‖ := by
    by_cases hfar : 2*R ≤ ‖u‖
    · rw [regularisedKernel_eq_rieszKernel_of_two_mul_le hχ hR hfar, sub_self, norm_zero]
      positivity
    · rw [regularisedKernel_of_pos hR, sub_smul, one_smul, sub_sub_cancel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ.nonneg (div_nonneg (norm_nonneg _) hR.le))]
      exact ((mul_le_mul_of_nonneg_right (hχ.le_one (div_nonneg (norm_nonneg _) hR.le))
        (norm_nonneg _)).trans_eq (one_mul _)).trans
        (varSup_riesz_gain hab (by positivity) (le_of_not_ge hfar))
  have hαi : Integrable (fun z : Phase => rieszKernel α (x.1-z.1)) (vlasovMeasure f s) :=
    ((hrowα s hs x.1).1).mono'
      ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun _ => le_rfl)
  have hRi := varSup_reg_field_row hχ hR x.1 (hrowα s hs x.1).1
  have hE : ‖rieszField α f s x.1 - regularisedRieszField α χ R f s x.1‖ ≤ d * M := by
    rw [← be_E_eq hf hs, ← varSup_reg_field_integral hf hα hχ hR hs, ← integral_sub hαi hRi]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ z : Phase, d * ‖rieszKernel β (x.1-z.1)‖ ∂vlasovMeasure f s :=
        integral_mono (hαi.sub hRi).norm ((hrow s hs x.1).1.const_mul d)
          (fun z => hdiff (x.1-z.1))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hrow s hs x.1).2 hd
  let K := ‖rieszKernel β (x.1-y.1)‖
  have hK : 0 ≤ K := norm_nonneg _
  have hforce : ‖linearisedForceKernel α f s x y - regularisedForceKernel α χ R f s x y‖ ≤
      d * (K + M) := by
    unfold linearisedForceKernel regularisedForceKernel position
    rw [show rieszKernel α (x.1-y.1) - rieszField α f s x.1 -
        (regularisedKernel α χ R (x.1-y.1) - regularisedRieszField α χ R f s x.1) =
      (rieszKernel α (x.1-y.1) - regularisedKernel α χ R (x.1-y.1)) -
        (rieszField α f s x.1 - regularisedRieszField α χ R f s x.1) by abel, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (hdiff (x.1-y.1)) hE)
  rw [linearisedKernel, regularisedLinearisedKernel, ← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hb s hs x) hforce (norm_nonneg _) hB).trans (by
      change B * (d * (K+M)) ≤ (B*(M+1)*d) * (1+K)
      calc
        _ = (B*d)*(K+M) := by ring
        _ ≤ (B*d)*((M+1)*(1+K)) := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg hM hK]) (mul_nonneg hB hd)
        _ = _ := by ring))

end RieszChaos.ProofsB
