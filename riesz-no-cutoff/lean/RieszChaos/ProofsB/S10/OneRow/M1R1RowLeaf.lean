module

public import RieszChaos.ProofsB.S10.R1.R1LeafQ
public import RieszChaos.ProofsB.S10.R1.R1NodBound
public import RieszChaos.ProofsB.S10.R1.R1Diag01
public import RieszChaos.ProofsB.S3.GoodRowDefs
public import RieszChaos.ProofsB.S4.S4GoodDefs
public import RieszChaos.ProofsB.S9.RowAdapter

/-!
# One-row `r = 1` leaf bounds and good event

One-row counterparts of the leaf estimates in `R1LeafJ`, `R1LeafQ`,
`R1NodBound` and the diagonal good event in `R1Diag01`, replacing the
both-row `S9JInput`/`PredictionGood` by `S9JInputRow`/`PredictionGoodRow`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10.RowS9

/-! ## Leaf bounds from `S9JInputRow` -/

/-- First `eq:J` estimate as a lintegral bound for `Jker` (one row). -/
lemma Jker_first_lintegral_le_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInputRow α T f χ row flow s) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase,
        ∫⁻ z' : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z z')
            ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ := hS9.eqJ_first η hη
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
lemma Jker_weighted_lintegral_le_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInputRow α T f χ row flow s) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase, ∀ ζ : Pos,
        ∫⁻ z' : Phase,
            ENNReal.ofReal (Jker row N lval flow.Φ s z z' *
              ‖rieszKernel α (position z' - ζ)‖) ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ := hS9.eqJ_weighted η hη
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
lemma Jker_weighted_lintegral_fst_le_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInputRow α T f χ row flow s) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ c : Phase, ∀ ζ : Pos,
        ∫⁻ z : Phase,
            ENNReal.ofReal (Jker row N lval flow.Φ s z c *
              ‖rieszKernel α (position z - ζ)‖) ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ :=
    Jker_weighted_lintegral_le_row hbase hframe hα hrow hs hS9 η hη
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

/-- First `eq:J` estimate integrating over the first variable (one row). -/
lemma Jker_first_lintegral_fst_le_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInputRow α T f χ row flow s) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval → ∀ c : Phase,
        ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z c)
            ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ)) := by
  intro η hη
  obtain ⟨C, hC0, hCe⟩ :=
    Jker_first_lintegral_le_row hbase hframe hrow hs hS9 η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCe] with N hN
  intro lval hlval c
  have hEq : (∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s z c)
      ∂(vlasovMeasure f s)) =
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N lval flow.Φ s c z)
        ∂(vlasovMeasure f s) := by
    refine lintegral_congr fun z => ?_
    rw [Jker_comm]
  exact hEq.trans_le (hN lval hlval c)

/-- Bundled one-row leaf estimates used for the non-diagonal sums. -/
lemma exists_nodLeafData_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInputRow α T f χ row flow s) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : NodLeafData α T f χ flow row s ε, True := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨Cf1, hCf1_0, hCf1⟩ :=
    Jker_first_lintegral_fst_le_row hbase hframe hrow hs hS9 ε hε
  obtain ⟨Cf2, hCf2_0, hCf2⟩ :=
    Jker_first_lintegral_le_row hbase hframe hrow hs hS9 ε hε
  let Cf := max Cf1 Cf2
  have hCf0 : 0 ≤ Cf := le_trans hCf1_0 (le_max_left _ _)
  obtain ⟨Cw1, hCw1_0, hCw1⟩ :=
    Jker_weighted_lintegral_fst_le_row hbase hframe hα hrow hs hS9 ε hε
  obtain ⟨Cw2, hCw2_0, hCw2⟩ :=
    Jker_weighted_lintegral_le_row hbase hframe hα hrow hs hS9 ε hε
  let Cw := max Cw1 Cw2
  have hCw0 : 0 ≤ Cw := le_trans hCw1_0 (le_max_left _ _)
  obtain ⟨Cq, hCq0, hCq⟩ :=
    Qdiff_lintegral_le (Φ := flow.Φ) hbase hframe hχ hrow hα hd2 hs
  obtain ⟨Cqk, hCqk0, hQK⟩ := exists_Qdiff_le_Kforce hα hχ
  obtain ⟨Kr, hKr0, hKr⟩ := Kforce_lintegral_le (f := f) hbase hα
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
    hK := ?_ }, trivial⟩
  · filter_upwards [hCf1] with N hN
    intro hN1 lval hlval c
    refine (hN lval hlval c).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cf1 ≤ Cf := le_max_left _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by positivity
    calc Cf1 * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)
        = Cf1 * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := by ring
      _ ≤ Cf * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cf * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by ring
  · filter_upwards [hCf2] with N hN
    intro hN1 lval hlval c
    refine (hN lval hlval c).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cf2 ≤ Cf := le_max_right _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by positivity
    calc Cf2 * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)
        = Cf2 * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := by ring
      _ ≤ Cf * ((N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cf * (N : ℝ) ^ ε * (signH row N) ^ 2 / (N : ℝ) := by ring
  · filter_upwards [hCw1] with N hN
    intro hN1 lval hlval c ζ
    refine (hN lval hlval c ζ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cw1 ≤ Cw := le_max_left _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε / (N : ℝ) := by positivity
    calc Cw1 * (N : ℝ) ^ ε / (N : ℝ)
        = Cw1 * ((N : ℝ) ^ ε / (N : ℝ)) := by ring
      _ ≤ Cw * ((N : ℝ) ^ ε / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cw * (N : ℝ) ^ ε / (N : ℝ) := by ring
  · filter_upwards [hCw2] with N hN
    intro hN1 lval hlval c ζ
    refine (hN lval hlval c ζ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : Cw2 ≤ Cw := le_max_right _ _
    have hbase0 : 0 ≤ (N : ℝ) ^ ε / (N : ℝ) := by positivity
    calc Cw2 * (N : ℝ) ^ ε / (N : ℝ)
        = Cw2 * ((N : ℝ) ^ ε / (N : ℝ)) := by ring
      _ ≤ Cw * ((N : ℝ) ^ ε / (N : ℝ)) := mul_le_mul_of_nonneg_right hle hbase0
      _ = Cw * (N : ℝ) ^ ε / (N : ℝ) := by ring
  · filter_upwards [hCq] with N hN
    intro hN1 lval hlval ξ
    exact hN lval hlval ξ
  · intro c
    exact hKr s hsprof c

/-! ## One-row good event for the diagonal term -/

/-- One-row sufficient form of the good event `eq:good`: only the row sums
of `H^l` for the fixed row are bounded by `C` times the target.  It
contains `PredictionGoodRow C`. -/
def R1GoodRow (C : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ)
    (Z : Config N) : Prop :=
  ∀ (j : Fin 2) (i j₁ j₂ : Fin N),
    predictionHSum row N (predictionRadii row N j) flow.Φ s i j₁ j₂ Z ≤
      C * predictionTarget row N j

lemma R1GoodRow_of_PredictionGoodRow {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow} {s : ℝ} {N : ℕ}
    {Z : Config N} {C : ℝ} (hN : 1 ≤ N)
    (h : PredictionGoodRow C α T f χ row flow s N Z) :
    R1GoodRow C α T f χ row flow s N Z := by
  intro j i j₁ j₂
  have hrow := h j i j₁ j₂
  unfold PredictionRowGoodAt at hrow
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (signH row N) :=
    ⟨le_refl 0, (signH_pos'' row hN).le⟩
  have hbound := hrow 0 h0
  have hpos : 0 < predictionRadii row N j := by
    fin_cases j
    · simpa [predictionRadii] using signB_pos' row hN
    · simpa [predictionRadii] using signBPrime_pos' row hN
  have hcoef : 0 ≤ signH row N / predictionRadii row N j :=
    div_nonneg (signH_pos'' row hN).le hpos.le
  have hterm : 0 ≤ (signH row N / predictionRadii row N j) *
      ‖predictionForceProcess α T χ f row flow s N
        (predictionRadii row N j) i j₁ j₂ 0 Z‖ :=
    mul_nonneg hcoef (norm_nonneg _)
  linarith

lemma measurableSet_R1GoodRow {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow} {s : ℝ} {N : ℕ} {C : ℝ} :
    MeasurableSet {Z : Config N | R1GoodRow C α T f χ row flow s N Z} := by
  have hfac : ∀ (j : Fin 2) (i j₁ j₂ : Fin N),
      MeasurableSet {Z : Config N | predictionHSum row N
        (predictionRadii row N j) flow.Φ s i j₁ j₂ Z ≤
          C * predictionTarget row N j} := by
    intro j i j₁ j₂
    exact measurableSet_le
      (measurable_predictionHSum row N (predictionRadii row N j)
        flow s i j₁ j₂) measurable_const
  have hEq : {Z : Config N | R1GoodRow C α T f χ row flow s N Z} =
      ⋂ j : Fin 2, ⋂ i : Fin N, ⋂ j₁ : Fin N, ⋂ j₂ : Fin N,
        {Z : Config N | predictionHSum row N (predictionRadii row N j)
          flow.Φ s i j₁ j₂ Z ≤ C * predictionTarget row N j} := by
    ext Z
    simp [R1GoodRow]
  rw [hEq]
  exact MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j₁ =>
      MeasurableSet.iInter fun j₂ => hfac j i j₁ j₂

/-- On the one-row good event the coarse row sums of `J^b` are bounded by
`K * Cg * predictionTarget row N 0`. -/
lemma R1GoodRow_rowsum {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow} {s : ℝ} {N : ℕ} {Z : Config N}
    {Cg K : ℝ} (hCg : 0 ≤ Cg) (hK : 0 ≤ K)
    (hgood : R1GoodRow Cg α T f χ row flow s N Z)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hKH : ∀ k p : Fin N,
      predictionJ row N (signB row N) flow.Φ s k p Z ≤
        K * predictionH row N (signB row N) flow.Φ s k p Z)
    (i j : Fin N) :
    ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤ K * (Cg * predictionTarget row N 0) := by
  intro k hk
  have hH : predictionHSum row N (signB row N) flow.Φ s k i j Z ≤
      Cg * predictionTarget row N 0 := by
    have h0 := hgood 0 k i j
    simpa [predictionRadii_zero] using h0
  have hdiag : predictionJ row N (signB row N) flow.Φ s k k Z = 0 :=
    predictionJ_self_eq_zero _ _ _ _ _ _ _
  calc predictionRowSum (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) k
      = ∑ v ∈ (predictionIndexSet i j).erase k,
          predictionJ row N (signB row N) flow.Φ s k v Z := by
        unfold predictionRowSum predictionJMatrix
        exact (Finset.sum_erase (s := predictionIndexSet i j)
          (f := fun v => predictionJ row N (signB row N) flow.Φ s k v Z) hdiag).symm
    _ ≤ ∑ v ∈ (predictionIndexSet i j).erase k,
          K * predictionH row N (signB row N) flow.Φ s k v Z :=
        Finset.sum_le_sum fun v _ => hKH k v
    _ = K * ∑ v ∈ (predictionIndexSet i j).erase k,
          predictionH row N (signB row N) flow.Φ s k v Z := by
        rw [Finset.mul_sum]
    _ = K * predictionHSum row N (signB row N) flow.Φ s k i j Z := by
        congr 1
        unfold predictionHSum
        congr 1
        ext l
        simp only [Finset.mem_erase, mem_predictionIndexSet, mem_predictionOmitIndex]
    _ ≤ K * (Cg * predictionTarget row N 0) :=
        mul_le_mul_of_nonneg_left hH hK

end RieszChaos.ProofsB.S10.R1
