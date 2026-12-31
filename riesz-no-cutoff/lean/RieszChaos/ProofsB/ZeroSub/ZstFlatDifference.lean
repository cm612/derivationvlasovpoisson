module

public import RieszChaos.ProofsB.ZeroSub.ZstMixture
public import RieszChaos.ProofsB.FlatOperatorBounds
public import RieszChaos.ProofsB.VarSup.ProcessAuxUniform
public import RieszChaos.ProofsB.VarSup.ProcessPowerSchur

@[expose] public section

open MeasureTheory Filter RieszChaos.Proofs
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

private theorem zst_flat_cut_kernel_norm (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (u : Pos) : ‖regularisedKernel α χ R u‖ ≤ ‖rieszKernel α u‖ := by
  have hr := div_nonneg (norm_nonneg u) hR.le
  rw [regularisedKernel_of_pos hR, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hχ.le_one hr))]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ (hχ.nonneg hr))
    (norm_nonneg _)).trans_eq (one_mul _)

private theorem zst_flat_diff_row {γ : ℝ} (hf : FlatProfile α T f) (hγ : IsRieszExponent γ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun y : Phase => ‖rieszKernel γ (x-y.1)‖) (vlasovMeasure f s) ∧
      (∫ y : Phase, ‖rieszKernel γ (x-y.1)‖ ∂vlasovMeasure f s) ≤ M := by
  obtain ⟨M, hM, hm⟩ := zst_kernel_col_uniform hf.schwartz hγ
  refine ⟨M, hM, fun s hs x => ?_⟩
  simp_rw [be_K_norm_comm γ x]
  exact hm s hs x

private theorem zst_flat_reg_field_row (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {μ : Measure Phase} (x : Pos)
    (hi : Integrable (fun y : Phase => ‖rieszKernel α (x-y.1)‖) μ) :
    Integrable (fun y : Phase => regularisedKernel α χ R (x-y.1)) μ :=
  hi.mono' ((pr_regKernel_measurable hχ hR).comp
    (measurable_const.sub measurable_fst)).aestronglyMeasurable
    (Eventually.of_forall fun y => zst_flat_cut_kernel_norm hχ hR (x-y.1))

private theorem zst_flat_reg_field_integral (hf : FlatProfile α T f)
    {R s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Pos)
    (hi : Integrable (fun y : Phase => regularisedKernel α χ R (x-y.1)) (vlasovMeasure f s)) :
    (∫ y : Phase, regularisedKernel α χ R (x-y.1) ∂vlasovMeasure f s) =
      regularisedRieszField α χ R f s x := by
  rw [FlatM4.flat_vlasov_integral hf hs]
  have hi' := (FlatM4.flat_vlasov_integrable hf hs _).1 hi
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hi')]
  unfold regularisedRieszField
  congr 1
  funext y
  change (∫ v : Pos, f s (y,v) • regularisedKernel α χ R (x-y)) = _
  rw [spatialDensity, integral_smul_const]

private theorem zst_flat_field_integral (hf : FlatProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Pos) :
    (∫ y : Phase, rieszKernel α (x-y.1) ∂vlasovMeasure f s) = rieszField α f s x := by
  rw [FlatM4.flat_vlasov_integral hf hs]
  exact fc_riesz_fubini hf hs x

private theorem zst_flat_score (hα : IsRieszExponent α) (hf : FlatProfile α T f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Phase,
      ‖velocityScore f s x‖ ≤ B * FlatM4.flatWeight f s x := by
  obtain ⟨frame⟩ := FlatM4.exists_vlasovFrame_rich hf hα
  obtain ⟨B, hB, hb⟩ := FlatM4.flat_score_bound hf hα frame
  refine ⟨B, hB, fun s hs x => ?_⟩
  by_cases hz : f s x = 0
  · rw [velocityScore_of_zero f s x hz, norm_zero, FlatM4.flatWeight, if_pos hz, mul_one]
    exact hB
  · simpa only [FlatM4.flatWeight, if_neg hz] using hb s hs x

private theorem zst_flat_weight_push (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (D : LinearisedData α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Phase) :
    FlatM4.flatWeight f s (D.Φ s 0 x) = FlatM4.flatWeight f 0 x := by
  unfold FlatM4.flatWeight
  rw [zsb_density_eq hα hf D.frame.characteristics hs x]

/-- A physical bound on the flat linearised kernel, with the weight on its score endpoint. -/
private theorem zst_flat_dom_physical (hα : IsRieszExponent α) (hf : FlatProfile α T f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
      |linearisedKernel α f s x y| ≤
        (B * FlatM4.flatWeight f s x) * (1 + ‖rieszKernel α (x.1-y.1)‖) := by
  obtain ⟨B, hB, hb⟩ := zst_flat_score hα hf
  obtain ⟨E, hE, he⟩ := FlatM4.flat_field_bounded hf hα
  refine ⟨B * (E + 1), by positivity, fun s hs x y => ?_⟩
  let w := FlatM4.flatWeight f s x
  let K := ‖rieszKernel α (x.1-y.1)‖
  have hw : 0 ≤ w := (FlatM4.flatWeight_pos f s x (hf.nonnegative s hs x)).le
  have hK : 0 ≤ K := norm_nonneg _
  have hforce : ‖linearisedForceKernel α f s x y‖ ≤ K + E :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (he s hs x.1))
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hb s hs x) hforce (norm_nonneg _) (mul_nonneg hB hw)).trans (by
      change B * w * (K + E) ≤ (B * (E + 1) * w) * (1 + K)
      calc
        _ ≤ B * w * ((E + 1) * (1 + K)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hE hK]) (mul_nonneg hB hw)
        _ = _ := by ring))

/-- Removing the force cutoff gains the difference in the two Riesz
exponents, including for the centering field. -/
private theorem zst_flat_force_diff {β : ℝ} (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (hβ : IsRieszExponent β) (hab : α < β) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
      |linearisedKernel α f s x y - regularisedLinearisedKernel α χ R f s x y| ≤
        (C * (2*R)^(β-α) * FlatM4.flatWeight f s x) * (1 + ‖rieszKernel β (x.1-y.1)‖) := by
  obtain ⟨B, hB, hb⟩ := zst_flat_score hα hf
  obtain ⟨M, hM, hrow⟩ := zst_flat_diff_row hf hβ
  obtain ⟨_, _, hrowα⟩ := zst_flat_diff_row hf hα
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
  have hRi := zst_flat_reg_field_row hχ hR x.1 (hrowα s hs x.1).1
  have hE : ‖rieszField α f s x.1 - regularisedRieszField α χ R f s x.1‖ ≤ d * M := by
    rw [← zst_flat_field_integral hf hs, ← zst_flat_reg_field_integral hf hs x.1 hRi, ← integral_sub hαi hRi]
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
  let w := FlatM4.flatWeight f s x
  have hw : 0 ≤ w := (FlatM4.flatWeight_pos f s x (hf.nonnegative s hs x)).le
  rw [linearisedKernel, regularisedLinearisedKernel, ← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hb s hs x) hforce (norm_nonneg _) (mul_nonneg hB hw)).trans (by
      change B * w * (d * (K+M)) ≤ (B*(M+1)*d*w) * (1+K)
      calc
        _ = (B*w*d)*(K+M) := by ring
        _ ≤ (B*w*d)*((M+1)*(1+K)) := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg hM hK]) (mul_nonneg (mul_nonneg hB hw) hd)
        _ = _ := by ring))


/-- The unregularised flat-profile kernel is dominated on the common frame. -/
theorem zst_flat_dom (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (D : LinearisedData α T f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
      ‖pulledBackKernel α f D.Φ s x y‖ₑ ≤ ENNReal.ofReal (B * FlatM4.flatWeight f 0 x) *
        varSupFrameKernel α T D.Φ s y x := by
  obtain ⟨B, hB, h⟩ := zst_flat_dom_physical hα hf
  refine ⟨B, hB, fun s hs x y => ?_⟩
  have hw := (FlatM4.flatWeight_pos f 0 x
    (hf.nonnegative 0 (FlatM4.pr_zero_mem_interval hf) x)).le
  have he := h s hs (D.Φ s 0 x) (D.Φ s 0 y)
  rw [zst_flat_weight_push hα hf D hs] at he
  rw [varSup_frame_norm hα hs, ← ENNReal.ofReal_mul (mul_nonneg hB hw),
    Real.enorm_eq_ofReal_abs, pulledBackKernel, be_K_norm_comm]
  exact ENNReal.ofReal_le_ofReal he

/-- The cutoff error gains the Riesz exponent difference with the same flat weight. -/
theorem zst_flat_diff (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (D : LinearisedData α T f) {β : ℝ} (hβ : IsRieszExponent β) (hab : α < β)
    (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
      ‖pulledBackKernel α f D.Φ s x y - regularisedPulledBackKernel α χ R f D.Φ s x y‖ₑ ≤
        ENNReal.ofReal (C * (2*R)^(β-α) * FlatM4.flatWeight f 0 x) *
          varSupFrameKernel β T D.Φ s y x := by
  obtain ⟨C, hC, h⟩ := zst_flat_force_diff hf hα hβ hab hχ
  refine ⟨C, hC, fun R hR s hs x y => ?_⟩
  have hw := (FlatM4.flatWeight_pos f 0 x
    (hf.nonnegative 0 (FlatM4.pr_zero_mem_interval hf) x)).le
  have he := h R hR s hs (D.Φ s 0 x) (D.Φ s 0 y)
  rw [zst_flat_weight_push hα hf D hs] at he
  rw [varSup_frame_norm hβ hs, ← ENNReal.ofReal_mul (by positivity),
    Real.enorm_eq_ofReal_abs, pulledBackKernel, regularisedPulledBackKernel, be_K_norm_comm]
  exact ENNReal.ofReal_le_ofReal he

#print axioms zst_flat_dom
#print axioms zst_flat_diff

end RieszChaos.ProofsB
