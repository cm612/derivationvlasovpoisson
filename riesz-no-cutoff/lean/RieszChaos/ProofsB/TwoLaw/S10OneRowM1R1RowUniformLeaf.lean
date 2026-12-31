module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformLeaf
public import RieszChaos.ProofsB.TwoLaw.ProofsBeApplyCent
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Engine
public import RieszChaos.ProofsB.TwoLaw.S10R1R1LeafQ
public import RieszChaos.ProofsB.TwoLaw.S2S2StatementsProved
public import RieszChaos.ProofsB.TwoLaw.S9RowUniformAdapter

/-! Version for two laws of
`RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformLeaf`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10.RowS9

lemma Jker_first_lintegral_le_row_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hS9 : S9JInputRowUniform_gen lawD α T f χ row flow) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase,
        ∫⁻ z' : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z z')
            ∂(vlasovMeasure lawD s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ := hS9.eqJ_first η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCe, eventually_ge_atTop 1] with N hCN hN
  intro s hs lval hlval z
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsFiniteMeasure (vlasovMeasure lawD s) :=
    hbase.isFinite hsprof
  have hlpos : 0 < lval := by
    rcases hlval with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  let μ := vlasovMeasure lawD s
  have hmeas : Measurable (fun z' : Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s z z') :=
    measurable_predictionJKernelOffDiag_fst flow s hrow hN hlpos z
  have hbound : ∀ z' : Phase,
      ‖predictionJKernelOffDiag row N lval flow.Φ s z z'‖ ≤ 130 * (N : ℝ) ^ 2 := by
    intro z'
    rw [Real.norm_eq_abs,
      abs_of_nonneg (predictionJKernelOffDiag_nonneg_of_signRow hrow hN hlval flow.Φ s z z')]
    exact predictionJKernelOffDiag_le_poly_gen hframe hrow hN hlval hs z z'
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
        mul_le_mul_of_nonneg_left (hCN s hs lval hlval z) (by positivity)
    _ = C * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ) := by ring

lemma Jker_weighted_lintegral_le_row_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hS9 : S9JInputRowUniform_gen lawD α T f χ row flow) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval →
        ∀ z : Phase, ∀ ζ : Pos,
        ∫⁻ z' : Phase,
            ENNReal.ofReal (Jker row N lval flow.Φ s z z' *
              ‖rieszKernel α (position z' - ζ)‖) ∂(vlasovMeasure lawD s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ := hS9.eqJ_weighted η hη
  refine ⟨C, hC0, ?_⟩
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
  filter_upwards [hCe, eventually_ge_atTop 1] with N hCN hN
  intro s hs lval hlval z ζ
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsFiniteMeasure (vlasovMeasure lawD s) :=
    hbase.isFinite hsprof
  have hlpos : 0 < lval := by
    rcases hlval with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  let μ := vlasovMeasure lawD s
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
      predictionJKernelOffDiag_le_poly_gen hframe hrow hN hlval hs z z'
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
        mul_le_mul_of_nonneg_left (hCN s hs lval hlval z ζ) (by positivity)
    _ = C * (N : ℝ) ^ η / (N : ℝ) := by ring

lemma Jker_weighted_lintegral_fst_le_row_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hS9 : S9JInputRowUniform_gen lawD α T f χ row flow) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval →
        ∀ c : Phase, ∀ ζ : Pos,
        ∫⁻ z : Phase,
            ENNReal.ofReal (Jker row N lval flow.Φ s z c *
              ‖rieszKernel α (position z - ζ)‖) ∂(vlasovMeasure lawD s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ :=
    Jker_weighted_lintegral_le_row_uniform_gen hbase hframe hα hrow hS9 η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCe] with N hN
  intro s hs lval hlval c ζ
  have hEq : (∫⁻ z : Phase,
        ENNReal.ofReal (Jker row N lval flow.Φ s z c *
          ‖rieszKernel α (position z - ζ)‖) ∂(vlasovMeasure lawD s)) =
      ∫⁻ z : Phase,
        ENNReal.ofReal (Jker row N lval flow.Φ s c z *
          ‖rieszKernel α (position z - ζ)‖) ∂(vlasovMeasure lawD s) := by
    refine lintegral_congr fun z => ?_
    rw [Jker_comm]
  exact hEq.trans_le (hN s hs lval hlval c ζ)

lemma Jker_first_lintegral_fst_le_row_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hS9 : S9JInputRowUniform_gen lawD α T f χ row flow) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval → ∀ c : Phase,
        ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z c)
            ∂(vlasovMeasure lawD s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ :=
    Jker_first_lintegral_le_row_uniform_gen hbase hframe hrow hS9 η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCe] with N hN
  intro s hs lval hlval c
  have hEq : (∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z c)
      ∂(vlasovMeasure lawD s)) =
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s c z)
        ∂(vlasovMeasure lawD s) := by
    refine lintegral_congr fun z => ?_
    rw [Jker_comm]
  exact hEq.trans_le (hN s hs lval hlval c)

lemma Qdiff_lintegral_le_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval → ∀ ξ : Phase,
        ∫⁻ z : Phase, ENNReal.ofReal (Qdiff α χ row N lval ξ z)
            ∂(vlasovMeasure lawD s) ≤
          ENNReal.ofReal (C * lval ^ (1 + (row.d : ℝ))) := by
  obtain ⟨C, hC0, hCe⟩ := s2_conditional_Q_close_proved_gen hbase hχ hrow hα hd2
  refine ⟨C, hC0, ?_⟩
  obtain ⟨Cq, hCq0, hCq⟩ := exists_Qdiff_le_Kforce hα hχ
  filter_upwards [hCe, eventually_ge_atTop 1] with N hCN hN
  intro s hs lval hlval ξ
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsFiniteMeasure (vlasovMeasure lawD s) :=
    hbase.isFinite hsprof
  have hlpos : 0 < lval := by
    rcases hlval with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with rfl | rfl
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  let μ := vlasovMeasure lawD s
  have hKint := Kforce_integrable_gen hbase hα hsprof ξ
  have hQint : Integrable (fun z : Phase => Qdiff α χ row N lval ξ z) μ := by
    refine Integrable.mono' (hKint.const_mul Cq)
      (Qdiff_measurable_fst α hχ row N lval ξ).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (Qdiff_nonneg α χ row N lval ξ z)]
    exact (hCq row hrow hN hlpos hlh ξ z)
  have hstep : (∫⁻ z : Phase, ENNReal.ofReal (Qdiff α χ row N lval ξ z) ∂μ) =
      ENNReal.ofReal (∫ z : Phase, Qdiff α χ row N lval ξ z ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hQint
      (Eventually.of_forall fun z => Qdiff_nonneg α χ row N lval ξ z)).symm
  rw [hstep]
  refine ENNReal.ofReal_le_ofReal ?_
  have hEq : (∫ z : Phase, Qdiff α χ row N lval ξ z ∂μ) =
      ∫ z : Phase, ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) -
        rieszKernel α (ξ.1 - z.1)‖ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold Qdiff
    rw [norm_sub_rev]
    simp [position, velocity]
  rw [hEq]
  exact hCN lval hlval s hsprof ξ

structure NodLeafDataUniform_gen (lawD : ℝ → Phase → ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (flow : IndependentVlasovFlow α T f) (row : ScalesRow) (ε : ℝ) where
  Cf : ℝ
  hCf0 : 0 ≤ Cf
  hfst : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, 1 ≤ N →
    ∀ lval : ℝ, IsS2Radius row N lval → ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z c)
          ∂(vlasovMeasure lawD s) ≤
        ENNReal.ofReal (Cf * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ))
  hsnd : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, 1 ≤ N →
    ∀ lval : ℝ, IsS2Radius row N lval → ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s c z)
          ∂(vlasovMeasure lawD s) ≤
        ENNReal.ofReal (Cf * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ))
  Cw : ℝ
  hCw0 : 0 ≤ Cw
  hwfst : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, 1 ≤ N →
    ∀ lval : ℝ, IsS2Radius row N lval → ∀ c : Phase, ∀ ζ : Pos,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z c *
          ‖rieszKernel α (position z - ζ)‖) ∂(vlasovMeasure lawD s) ≤
        ENNReal.ofReal (Cw * (N : ℝ) ^ ε / (N : ℝ))
  hwsnd : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, 1 ≤ N →
    ∀ lval : ℝ, IsS2Radius row N lval → ∀ c : Phase, ∀ ζ : Pos,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s c z *
          ‖rieszKernel α (position z - ζ)‖) ∂(vlasovMeasure lawD s) ≤
        ENNReal.ofReal (Cw * (N : ℝ) ^ ε / (N : ℝ))
  Cq : ℝ
  hCq0 : 0 ≤ Cq
  hq : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, 1 ≤ N →
    ∀ lval : ℝ, IsS2Radius row N lval → ∀ ξ : Phase,
      ∫⁻ z : Phase, QdiffE α χ row N lval ξ z ∂(vlasovMeasure lawD s) ≤
        ENNReal.ofReal (Cq * lval ^ (1 + (row.d : ℝ)))
  Cqk : ℝ
  hCqk0 : 0 ≤ Cqk
  hQK : ∀ (row : ScalesRow), IsSignScaleRow row → ∀ {N : ℕ}, 1 ≤ N →
    ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ z z' : Phase,
      Qdiff α χ row N lval z z' ≤ Cqk * Kforce α z z'
  Kr : ℝ
  hKr0 : 0 ≤ Kr
  hK : ∀ s ∈ profileTimeInterval T, ∀ c : Phase,
    ∫⁻ z : Phase, KforceE α c z ∂(vlasovMeasure lawD s) ≤ ENNReal.ofReal Kr

lemma exists_nodLeafData_row_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hS9 : S9JInputRowUniform_gen lawD α T f χ row flow) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : NodLeafDataUniform_gen lawD α T f χ flow row ε, True := by
  obtain ⟨Cf1, hCf1_0, hCf1⟩ :=
    Jker_first_lintegral_fst_le_row_uniform_gen hbase hframe hrow hS9 ε hε
  obtain ⟨Cf2, hCf2_0, hCf2⟩ :=
    Jker_first_lintegral_le_row_uniform_gen hbase hframe hrow hS9 ε hε
  let Cf := max Cf1 Cf2
  have hCf0 : 0 ≤ Cf := le_trans hCf1_0 (le_max_left _ _)
  obtain ⟨Cw1, hCw1_0, hCw1⟩ :=
    Jker_weighted_lintegral_fst_le_row_uniform_gen hbase hframe hα hrow hS9 ε hε
  obtain ⟨Cw2, hCw2_0, hCw2⟩ :=
    Jker_weighted_lintegral_le_row_uniform_gen hbase hframe hα hrow hS9 ε hε
  let Cw := max Cw1 Cw2
  have hCw0 : 0 ≤ Cw := le_trans hCw1_0 (le_max_left _ _)
  obtain ⟨Cq, hCq0, hCq⟩ :=
    Qdiff_lintegral_le_uniform_gen (Φ := flow.Φ) hbase hframe hχ hrow hα hd2
  obtain ⟨Cqk, hCqk0, hQK⟩ := exists_Qdiff_le_Kforce hα hχ
  obtain ⟨Kr, hKr0, hKr⟩ := Kforce_lintegral_le_gen (f := f) hbase hα
  refine ⟨{
    Cf := Cf
    hCf0 := hCf0
    hfst := ?_
    hsnd := ?_
    Cw := Cw
    hCw0 := hCw0
    hwfst := ?_
    hwsnd := ?_
    Cq := Cq
    hCq0 := hCq0
    hq := ?_
    Cqk := Cqk
    hCqk0 := hCqk0
    hQK := hQK
    Kr := Kr
    hKr0 := hKr0
    hK := hKr }, trivial⟩
  · filter_upwards [hCf1] with N hN
    intro s hs hN1 lval hlval c
    refine (hN s hs lval hlval c).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cf1 ≤ Cf := le_max_left _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by positivity
    calc Cf1 * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)
        = Cf1 * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := by ring
      _ ≤ Cf * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cf * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by ring
  · filter_upwards [hCf2] with N hN
    intro s hs hN1 lval hlval c
    refine (hN s hs lval hlval c).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cf2 ≤ Cf := le_max_right _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by positivity
    calc Cf2 * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)
        = Cf2 * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := by ring
      _ ≤ Cf * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cf * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by ring
  · filter_upwards [hCw1] with N hN
    intro s hs hN1 lval hlval c ζ
    refine (hN s hs lval hlval c ζ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cw1 ≤ Cw := le_max_left _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε / (N : ℝ) := by positivity
    calc Cw1 * (N : ℝ) ^ ε / (N : ℝ)
        = Cw1 * ((N : ℝ) ^ ε / (N : ℝ)) := by ring
      _ ≤ Cw * ((N : ℝ) ^ ε / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cw * (N : ℝ) ^ ε / (N : ℝ) := by ring
  · filter_upwards [hCw2] with N hN
    intro s hs hN1 lval hlval c ζ
    refine (hN s hs lval hlval c ζ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cw2 ≤ Cw := le_max_right _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε / (N : ℝ) := by positivity
    calc Cw2 * (N : ℝ) ^ ε / (N : ℝ)
        = Cw2 * ((N : ℝ) ^ ε / (N : ℝ)) := by ring
      _ ≤ Cw * ((N : ℝ) ^ ε / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cw * (N : ℝ) ^ ε / (N : ℝ) := by ring
  · filter_upwards [hCq] with N hN
    intro s hs hN1 lval hlval ξ
    exact hN s hs lval hlval ξ

end RieszChaos.ProofsB.S10.R1
