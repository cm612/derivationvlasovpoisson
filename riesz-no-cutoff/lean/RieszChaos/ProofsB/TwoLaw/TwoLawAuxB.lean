module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbp
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Conv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.TwoLaw

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10

/-- The closeness of the pair `Q` at one point, proved for the dominating density `lawD`, holds for the
sampling law `lawN N`: the integrand is dominated by `(1 + CQ)` times the Riesz pair kernel, which is
integrable for `lawD`, and `lawN N ≤ lawD` (for nonnegative integrands with finite integral). -/
lemma gaB_Q_close_lawN {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow}
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {C : ℝ}
    (hC : ∀ ξ : Phase, ∫ z : Phase,
        ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖
          ∂(vlasovMeasure lawD s) ≤ C) :
    ∀ ξ : Phase, ∫ z : Phase,
        ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖
          ∂(vlasovMeasure (lawN N) s) ≤ C := by
  intro ξ
  have hC2 : GPack α T f lawN lawD := hbase
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  obtain ⟨CQ, hCQ0, hQnorm⟩ := predictionQ_norm_le hα hχ row hd hN hl hlh
  have hfixD : Integrable (fun z : Phase => wbpKPair α ξ z) (vlasovMeasure lawD s) := by
    have hvol : Integrable (fun z' : Phase =>
        lawD s z' • rieszKernel α (position ξ - z'.1)) volume :=
      pr_riesz_integrable_law hα hC2 hs (position ξ)
    have hv : Integrable (fun z' : Phase =>
        rieszKernel α (position ξ - position z')) (vlasovMeasure lawD s) := by
      rw [RieszChaos.Proofs.pr_vlasov_integrable_gen hC2 hs
        (fun z' : Phase => rieszKernel α (position ξ - position z'))]
      simpa only [position] using hvol
    exact hv.norm
  have hmeasQ : Measurable (wbpQPair α χ row N lval ξ) :=
    (measurable_wbpQPair_uncurry α hχ row N lval).of_uncurry_left
  have key : ∀ Y W : Pos, ‖rieszKernel α Y - predictionQ α χ row N lval Y W‖
      ≤ (1 + CQ) * ‖rieszKernel α Y‖ := by
    intro Y W
    have hle := norm_sub_le (rieszKernel α Y) (predictionQ α χ row N lval Y W)
    have hQ := hQnorm Y W
    have hKeq : ‖rieszKernel α Y‖ = ‖Y‖ ^ (-α) :=
      RieszChaos.SwarmM10.norm_rieszKernel_eq α (ne_of_gt hα.pos) Y
    calc ‖rieszKernel α Y - predictionQ α χ row N lval Y W‖
        ≤ ‖rieszKernel α Y‖ + ‖predictionQ α χ row N lval Y W‖ := hle
      _ ≤ ‖rieszKernel α Y‖ + CQ * ‖Y‖ ^ (-α) := add_le_add le_rfl hQ
      _ = ‖rieszKernel α Y‖ + CQ * ‖rieszKernel α Y‖ := by rw [hKeq]
      _ = (1 + CQ) * ‖rieszKernel α Y‖ := by ring
  have hpt : ∀ z : Phase, ‖wbpQPair α χ row N lval ξ z‖ ≤ (1 + CQ) * wbpKPair α ξ z := by
    intro z
    show ‖‖rieszKernel α (position ξ - position z) -
        predictionQ α χ row N lval (position ξ - position z) (velocity ξ - velocity z)‖‖ ≤
      (1 + CQ) * ‖rieszKernel α (position ξ - position z)‖
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact key _ _
  have hQD : Integrable (fun z : Phase => wbpQPair α χ row N lval ξ z) (vlasovMeasure lawD s) :=
    (hfixD.const_mul (1 + CQ)).mono' hmeasQ.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  have hg_eq : (fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖)
      = fun z : Phase => wbpQPair α χ row N lval ξ z := by
    funext z
    simp only [wbpQPair, position, velocity]
    rw [norm_sub_rev]
  have hgD : Integrable (fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖)
      (vlasovMeasure lawD s) := by
    rw [hg_eq]
    exact hQD
  have hmain := (hbase.integral_lawN_le N hs
    (g := fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖)
    (fun z => norm_nonneg _) hgD).2
  exact hmain.trans (hC ξ)

/-- Integrability of the closeness integrand for the sampling law `lawN N`. -/
lemma gaB_Q_integrable_lawN {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow}
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (ξ : Phase) :
    Integrable (fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖)
      (vlasovMeasure (lawN N) s) := by
  have hC2 : GPack α T f lawN lawD := hbase
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  obtain ⟨CQ, hCQ0, hQnorm⟩ := predictionQ_norm_le hα hχ row hd hN hl hlh
  have hfixD : Integrable (fun z : Phase => wbpKPair α ξ z) (vlasovMeasure lawD s) := by
    have hvol : Integrable (fun z' : Phase =>
        lawD s z' • rieszKernel α (position ξ - z'.1)) volume :=
      pr_riesz_integrable_law hα hC2 hs (position ξ)
    have hv : Integrable (fun z' : Phase =>
        rieszKernel α (position ξ - position z')) (vlasovMeasure lawD s) := by
      rw [RieszChaos.Proofs.pr_vlasov_integrable_gen hC2 hs
        (fun z' : Phase => rieszKernel α (position ξ - position z'))]
      simpa only [position] using hvol
    exact hv.norm
  have hmeasQ : Measurable (wbpQPair α χ row N lval ξ) :=
    (measurable_wbpQPair_uncurry α hχ row N lval).of_uncurry_left
  have key : ∀ Y W : Pos, ‖rieszKernel α Y - predictionQ α χ row N lval Y W‖
      ≤ (1 + CQ) * ‖rieszKernel α Y‖ := by
    intro Y W
    have hle := norm_sub_le (rieszKernel α Y) (predictionQ α χ row N lval Y W)
    have hQ := hQnorm Y W
    have hKeq : ‖rieszKernel α Y‖ = ‖Y‖ ^ (-α) :=
      RieszChaos.SwarmM10.norm_rieszKernel_eq α (ne_of_gt hα.pos) Y
    calc ‖rieszKernel α Y - predictionQ α χ row N lval Y W‖
        ≤ ‖rieszKernel α Y‖ + ‖predictionQ α χ row N lval Y W‖ := hle
      _ ≤ ‖rieszKernel α Y‖ + CQ * ‖Y‖ ^ (-α) := add_le_add le_rfl hQ
      _ = ‖rieszKernel α Y‖ + CQ * ‖rieszKernel α Y‖ := by rw [hKeq]
      _ = (1 + CQ) * ‖rieszKernel α Y‖ := by ring
  have hpt : ∀ z : Phase, ‖wbpQPair α χ row N lval ξ z‖ ≤ (1 + CQ) * wbpKPair α ξ z := by
    intro z
    show ‖‖rieszKernel α (position ξ - position z) -
        predictionQ α χ row N lval (position ξ - position z) (velocity ξ - velocity z)‖‖ ≤
      (1 + CQ) * ‖rieszKernel α (position ξ - position z)‖
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact key _ _
  have hQD : Integrable (fun z : Phase => wbpQPair α χ row N lval ξ z) (vlasovMeasure lawD s) :=
    (hfixD.const_mul (1 + CQ)).mono' hmeasQ.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  have hg_eq : (fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖)
      = fun z : Phase => wbpQPair α χ row N lval ξ z := by
    funext z
    simp only [wbpQPair, position, velocity]
    rw [norm_sub_rev]
  have hgD : Integrable (fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖)
      (vlasovMeasure lawD s) := by
    rw [hg_eq]
    exact hQD
  exact (hbase.integral_lawN_le N hs
    (g := fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖)
    (fun z => norm_nonneg _) hgD).1

/-- The off-diagonal `J` kernel is integrable for the dominating density `lawD`. -/
lemma gaB_offdiag_integrable_lawD {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hframe : IsVlasovFrame α T f flow.Φ) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval) (z : Phase) :
    Integrable (fun z' : Phase => predictionJKernelOffDiag row N lval flow.Φ s z z')
      (vlasovMeasure lawD s) := by
  have hsP : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI : IsFiniteMeasure (vlasovMeasure lawD s) := hbase.isFinite hsP
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z' : Phase,
      predictionJKernelOffDiag row N lval flow.Φ s z z' ≤ C :=
    ⟨_, fun z' => predictionJKernelOffDiag_le_const_gen hframe hs row hrow hN hlval z z'⟩
  exact Integrable.of_bound
    (measurable_predictionJKernelOffDiag_fixed_first flow s row N hN hlpos z).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z' => by
      rw [Real.norm_of_nonneg (predictionJKernelOffDiag_nonneg s row hN hlpos z z')]
      exact hC z')

/-- The product of the off-diagonal `J` kernel with the Riesz kernel is integrable for `lawD`. -/
lemma gaB_offdiag_mul_kernel_integrable_lawD {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval) (z : Phase) (ζ : Pos) :
    Integrable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z' * ‖rieszKernel α (position z' - ζ)‖)
      (vlasovMeasure lawD s) := by
  have hsP : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
  have hKD : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖)
      (vlasovMeasure lawD s) := (hKr s hsP ζ).1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z' : Phase,
      predictionJKernelOffDiag row N lval flow.Φ s z z' ≤ C :=
    ⟨_, fun z' => predictionJKernelOffDiag_le_const_gen hframe hs row hrow hN hlval z z'⟩
  have hmeas1 : Measurable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z') :=
    measurable_predictionJKernelOffDiag_fixed_first flow s row N hN hlpos z
  have hmeas2 : Measurable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) := by
    have hcont : Continuous (fun z' : Phase => position z' - ζ) :=
      continuous_position_phase.sub continuous_const
    exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hcont.measurable).norm
  refine Integrable.mono' (hKD.const_mul C) (hmeas1.mul hmeas2).aestronglyMeasurable ?_
  filter_upwards with z'
  have hc0 : 0 ≤ predictionJKernelOffDiag row N lval flow.Φ s z z' :=
    predictionJKernelOffDiag_nonneg s row hN hlpos z z'
  have hk0 : 0 ≤ ‖rieszKernel α (position z' - ζ)‖ := norm_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hc0 hk0)]
  exact mul_le_mul_of_nonneg_right (hC z') hk0

end RieszChaos.ProofsB.TwoLaw
