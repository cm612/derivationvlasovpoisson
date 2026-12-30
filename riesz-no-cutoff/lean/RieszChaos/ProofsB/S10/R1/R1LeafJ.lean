module

public import RieszChaos.ProofsB.S10.R1.R1Meas
public import RieszChaos.ProofsB.S10.R1.R1Fubini

@[expose] public section
/-!
# Leaf bounds for the S10 `r = 1` row from S9, S2 and the kernel integral
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

/-- The zero-diagonal `J^l` kernel with the `1/N` prefactor. -/
noncomputable def Jker (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) : ℝ :=
  (1 / (N : ℝ)) * predictionJKernelOffDiag row N lval Φ s z z'

lemma Jker_nonneg {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hlval : IsS2Radius row N lval)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    0 ≤ Jker row N lval Φ s z z' := by
  unfold Jker
  exact mul_nonneg (by positivity) (predictionJKernelOffDiag_nonneg_of_signRow hrow hN hlval Φ s z z')

lemma Jker_comm (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    Jker row N lval Φ s z z' = Jker row N lval Φ s z' z := by
  unfold Jker
  rw [predictionJKernelOffDiag_comm]

lemma Jker_le_poly
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    {row : ScalesRow} (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z z' : Phase) :
    Jker row N lval flow.Φ s z z' ≤ 130 * (N : ℝ) := by
  unfold Jker
  have hK := predictionJKernelOffDiag_le_poly hframe hrow hN hl hs z z'
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : (1 / (N : ℝ)) * predictionJKernelOffDiag row N lval flow.Φ s z z'
      ≤ (1 / (N : ℝ)) * (130 * (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have h2 : (1 / (N : ℝ)) * (130 * (N : ℝ) ^ 2) = 130 * (N : ℝ) := by
    field_simp [ne_of_gt hNpos]
  linarith

lemma Jker_measurable
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) :
    Measurable (fun q : Phase × Phase => Jker row N lval flow.Φ s q.1 q.2) := by
  unfold Jker
  exact (measurable_predictionJKernelOffDiag_phasepair_of_signRow flow s hrow hN hl).const_mul (1 / (N : ℝ))

lemma measurable_predictionJKernelOffDiag_fst
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (z : Phase) :
    Measurable (fun z' : Phase => predictionJKernelOffDiag row N lval flow.Φ s z z') :=
  (measurable_predictionJKernelOffDiag_phasepair_of_signRow flow s hrow hN hl).comp
    (measurable_const.prodMk measurable_id)

/-- First `eq:J` estimate as a lintegral bound for `Jker`. -/
lemma Jker_first_lintegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase,
        ∫⁻ z' : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z z')
            ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ := hS9.eqJ_first row hrow η hη
  refine ⟨C, hC0, ?_⟩
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  filter_upwards [hCe, eventually_ge_atTop 1] with N hCN hN
  intro lval hlval z
  have hlpos : 0 < lval := by
    rcases hlval with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  let μ := vlasovMeasure f s
  have hmeas : Measurable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z') :=
    measurable_predictionJKernelOffDiag_fst flow s hrow hN hlpos z
  have hbound : ∀ z' : Phase,
      ‖predictionJKernelOffDiag row N lval flow.Φ s z z'‖ ≤ 130 * (N : ℝ) ^ 2 := by
    intro z'
    rw [Real.norm_eq_abs,
      abs_of_nonneg (predictionJKernelOffDiag_nonneg_of_signRow hrow hN hlval flow.Φ s z z')]
    exact predictionJKernelOffDiag_le_poly hframe hrow hN hlval hs z z'
  have hInt : Integrable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z') μ :=
    Integrable.of_bound hmeas.aestronglyMeasurable _ (Eventually.of_forall hbound)
  have hJInt : Integrable (fun z' : Phase => Jker row N lval flow.Φ s z z') μ :=
    hInt.const_mul (1 / (N : ℝ))
  have hnn : ∀ z' : Phase, 0 ≤ Jker row N lval flow.Φ s z z' :=
    fun z' => Jker_nonneg hrow hN hlval flow.Φ s z z'
  have hstep : (∫⁻ z' : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z z') ∂μ) =
      ENNReal.ofReal (∫ z' : Phase, Jker row N lval flow.Φ s z z' ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hJInt (Eventually.of_forall hnn)).symm
  rw [hstep]
  have hJeq : (∫ z' : Phase, Jker row N lval flow.Φ s z z' ∂μ) =
      (1 / (N : ℝ)) * ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z' ∂μ := by
    unfold Jker
    exact integral_const_mul _ _
  rw [hJeq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 / (N : ℝ)) * ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z' ∂μ
      ≤ (1 / (N : ℝ)) * (C * (N : ℝ) ^ η * (signH row N) ^ 2) :=
        mul_le_mul_of_nonneg_left (hCN lval hlval z) (by positivity)
    _ = C * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ) := by ring

/-- Second `eq:J` estimate (integrating the second variable) as a lintegral bound. -/
lemma Jker_weighted_lintegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase, ∀ ζ : Pos,
        ∫⁻ z' : Phase,
            ENNReal.ofReal (Jker row N lval flow.Φ s z z' *
              ‖rieszKernel α (position z' - ζ)‖) ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ := hS9.eqJ_weighted row hrow η hη
  refine ⟨C, hC0, ?_⟩
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  filter_upwards [hCe, eventually_ge_atTop 1] with N hCN hN
  intro lval hlval z ζ
  have hlpos : 0 < lval := by
    rcases hlval with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  let μ := vlasovMeasure f s
  have hmeasK : Measurable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z') :=
    measurable_predictionJKernelOffDiag_fst flow s hrow hN hlpos z
  have hKint : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) μ :=
    (hKr s hsprof ζ).1
  have hprodInt : Integrable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖) μ := by
    have hKmeas : Measurable (fun z' : Phase =>
        ‖rieszKernel α (position z' - ζ)‖) :=
      ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
        (measurable_fst.sub measurable_const)).norm
    refine Integrable.mono' (hKint.const_mul (130 * (N : ℝ) ^ 2))
      (hmeasK.aestronglyMeasurable.mul hKmeas.aestronglyMeasurable) ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (predictionJKernelOffDiag_nonneg_of_signRow hrow hN hlval flow.Φ s z z')
        (norm_nonneg _))]
    have h1 : predictionJKernelOffDiag row N lval flow.Φ s z z' ≤ 130 * (N : ℝ) ^ 2 :=
      predictionJKernelOffDiag_le_poly hframe hrow hN hlval hs z z'
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hJInt : Integrable (fun z' : Phase =>
      Jker row N lval flow.Φ s z z' * ‖rieszKernel α (position z' - ζ)‖) μ := by
    have h := hprodInt.const_mul (1 / (N : ℝ))
    refine h.congr (Eventually.of_forall fun z' => ?_)
    unfold Jker
    ring
  have hnn : ∀ z' : Phase, 0 ≤ Jker row N lval flow.Φ s z z' *
      ‖rieszKernel α (position z' - ζ)‖ := fun z' =>
    mul_nonneg (Jker_nonneg hrow hN hlval flow.Φ s z z') (norm_nonneg _)
  have hstep : (∫⁻ z' : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖) ∂μ) =
      ENNReal.ofReal (∫ z' : Phase, Jker row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hJInt (Eventually.of_forall hnn)).symm
  rw [hstep]
  have hJeq : (∫ z' : Phase, Jker row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂μ) =
      (1 / (N : ℝ)) * ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z' *
          ‖rieszKernel α (position z' - ζ)‖ ∂μ := by
    unfold Jker
    have hfun : (fun z' : Phase =>
        (1 / (N : ℝ)) * predictionJKernelOffDiag row N lval flow.Φ s z z' *
          ‖rieszKernel α (position z' - ζ)‖) =
        fun z' : Phase => (1 / (N : ℝ)) *
          (predictionJKernelOffDiag row N lval flow.Φ s z z' *
            ‖rieszKernel α (position z' - ζ)‖) := by
      funext z'; ring
    rw [hfun, integral_const_mul]
  rw [hJeq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 / (N : ℝ)) * ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z' *
          ‖rieszKernel α (position z' - ζ)‖ ∂μ
      ≤ (1 / (N : ℝ)) * (C * (N : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left (hCN lval hlval z ζ) (by positivity)
    _ = C * (N : ℝ) ^ η / (N : ℝ) := by ring

/-- Second `eq:J` estimate with the force depending on the integrated first variable. -/
lemma Jker_weighted_lintegral_fst_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ c : Phase, ∀ ζ : Pos,
        ∫⁻ z : Phase,
            ENNReal.ofReal (Jker row N lval flow.Φ s z c *
              ‖rieszKernel α (position z - ζ)‖) ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ :=
    Jker_weighted_lintegral_le hbase hframe hα hrow hs hS9 η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCe] with N hN
  intro lval hlval c ζ
  have hEq : (∫⁻ z : Phase,
        ENNReal.ofReal (Jker row N lval flow.Φ s z c *
          ‖rieszKernel α (position z - ζ)‖) ∂(vlasovMeasure f s)) =
      ∫⁻ z : Phase,
        ENNReal.ofReal (Jker row N lval flow.Φ s c z *
          ‖rieszKernel α (position z - ζ)‖) ∂(vlasovMeasure f s) := by
    refine lintegral_congr fun z => ?_
    rw [Jker_comm]
  exact hEq.trans_le (hN lval hlval c ζ)

/-! ## The force difference and bare-kernel leaves -/

end RieszChaos.ProofsB.S10.R1
