module

public import RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformDiag
public import RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformMoment
public import RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformMomentDefs
public import RieszChaos.ProofsB.S10.RowControlUniform
public import RieszChaos.ProofsB.S10.OneRow.M1MomentDefs
public import RieszChaos.ProofsB.S9.RowUniformAdapter
public import RieszChaos.ProofsB.S3.GoodRowUniform

/-!
# Uniform-in-`s` one-row S10 `r = 1` assembly

Adapts `R1Bound02` to `R1GoodRow` (implied by `PredictionGoodRow`) and
`S9JInputRowUniform`, with `R1MomentInputUniform` as the moment input.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10.RowS9

/-- One-row exact `B1B0W_mean` field: the `r = 1` row mean is bounded by
`C N^η (h² b^{1+d} + N^{-1})`, uniformly in `i j`, from `S9JInputRow`,
the proved one-row `r = 0` bound and the explicit `L^p` moment input
`R1MomentInput`. -/
theorem B1B0W_mean_proved_of_moment_row_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hS9 : S9JInputRowUniform α T f χ row flow)
    (hmom : RieszChaos.ProofsB.S10.M1.R1MomentInputUniform α T f χ row flow) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin N,
        (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  classical
  intro η hη
  have hε : 0 < η / 2 := by positivity
  obtain ⟨D, -⟩ := exists_nodLeafData_row_uniform hbase hframe hχ hrow hα hd2 hS9
    (ε := η / 2) hε
  obtain ⟨C0, hC00, hC0ev⟩ :=
    predictionBStar_W_mean_le_row_uniform hbase hframe hχ hrow hα hd2 hS9 η hη
  -- the `r = 0` bound for the `B_1^* W` mean row
  have hbnd0 : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (hN : 1 ≤ N) (i j : Fin N),
      (∫ Z, rowMeanB1W α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
        C0 * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    filter_upwards [hC0ev] with N hN
    intro s hs hN1 i j
    exact (hN s hs hN1 i j (signBPrime row N) (Or.inr rfl)).2
  -- the good-event probability, from the proved one-row S3 good event
  have hgoodprob : ∀ Dd : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (productLaw f s N).real
        {Z : Config N | ¬ R1GoodRow 1 α T f χ row flow s N Z} ≤
        (N : ℝ) ^ (-Dd) := by
    intro Dd
    filter_upwards [prediction_good_probability_row_uniform hα hrow hd2
        hbase hframe hχ Dd, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    intro s hs
    have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
    have hprob1 : IsProbabilityMeasure (vlasovMeasure f s) :=
      hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
    have hprob1' : IsProbabilityMeasure (oneParticleMeasure (f s)) := hprob1
    have : IsProbabilityMeasure (productLaw f s N) := by
      unfold productLaw productMeasure
      infer_instance
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hN s hs)
    intro Z hZ hPG
    exact hZ (R1GoodRow_of_PredictionGoodRow hN1 hPG)
  -- the diagonal bound
  obtain ⟨Cm, M, hCm, hmom_ev⟩ := hmom
  have hCf0 : 0 ≤ D.Cf := D.hCf0
  have hCw0 : 0 ≤ D.Cw := D.hCw0
  have hCq0 : 0 ≤ D.Cq := D.hCq0
  have hCqk0 : 0 ≤ D.Cqk := D.hCqk0
  have hKr0 : 0 ≤ D.Kr := D.hKr0
  obtain ⟨Cd, hCd0, hCdev⟩ := integral_diagPart_le_row_uniform (f := f) (χ := χ) (flow := flow)
    (row := row) hbase hframe hχ hrow hα hS9 hC00 (by norm_num : (0:ℝ) ≤ 1) η hη
    hbnd0 hgoodprob hCm hmom_ev
  refine ⟨4 * D.Cf ^ 2 * D.Cq + 8 * D.Cqk * D.Cw * D.Cf + 4 * D.Cf ^ 2 * D.Kr + Cd,
    by positivity, ?_⟩
  filter_upwards [D.hfst, D.hsnd, D.hwfst, D.hwsnd, D.hq, hbnd0, hCdev, hmom_ev,
    eventually_ge_atTop (1 : ℕ)] with N hfstN hsndN hwfstN hwsndN hqN hbN hCdN hmomN hN1
  intro s hs i j
  have hN : 1 ≤ N := hN1
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  let μ := productLaw f s N
  let A0 : ℝ := D.Cf * (N : ℝ) ^ (η / 2) * (signH row N) ^ 2 / (N : ℝ)
  let Aws : ℝ := D.Cqk * (D.Cw * (N : ℝ) ^ (η / 2) / (N : ℝ))
  let Aq : ℝ := D.Cq * (signB row N) ^ (1 + (row.d : ℝ))
  let B : ℝ := (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNhalf : 0 ≤ (N : ℝ) ^ (η / 2) := Real.rpow_nonneg hNpos.le _
  have hH2 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
  have hh2le : (signH row N) ^ 2 ≤ 1 := by
    have hle := signH_le_one'' row hrow hN
    have hpos := (signH_pos'' row hN).le
    nlinarith
  have hbpow0 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
    Real.rpow_nonneg (signB_pos' row hN).le (1 + (row.d : ℝ))
  have hA00 : 0 ≤ A0 := by
    dsimp [A0]
    have := (signH_pos'' row hN).le
    positivity
  have hAws0 : 0 ≤ Aws := by
    dsimp [Aws]
    have := Real.rpow_nonneg hNpos.le (η / 2)
    positivity
  have hAq0 : 0 ≤ Aq := by
    dsimp [Aq]
    have := Real.rpow_nonneg (signB_pos' row hN).le (1 + (row.d : ℝ))
    positivity
  have hBnn : 0 ≤ B := by
    dsimp [B]
    have h1 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le (1 + (row.d : ℝ))
    positivity
  have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le η
  -- leaf data
  have hfst1 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
        ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0 :=
    fun c => hfstN s hs hN (signBPrime row N) (Or.inr rfl) c
  have hsnd1 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s c z)
        ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0 :=
    fun c => hsndN s hs hN (signBPrime row N) (Or.inr rfl) c
  have hfst0 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c)
        ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0 :=
    fun c => hfstN s hs hN (signB row N) (Or.inl rfl) c
  have hsnd0 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
        ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0 :=
    fun c => hsndN s hs hN (signB row N) (Or.inl rfl) c
  have hQK : ∀ z z' : Phase,
      Qdiff α χ row N (signB row N) z z' ≤ D.Cqk * Kforce α z z' :=
    D.hQK row hrow hN (signB_pos' row hN) (signB_le_signH row hrow hN)
  have hq : ∀ c : Phase, ∫⁻ z : Phase,
      QdiffE α χ row N (signB row N) c z ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aq :=
    fun c => hqN s hs hN (signB row N) (Or.inl rfl) c
  have hK : ∀ c : Phase,
      ∫⁻ z : Phase, KforceE α c z ∂(vlasovMeasure f s) ≤ ENNReal.ofReal D.Kr :=
    fun c => D.hK s hsprof c
  -- weighted leaves: pull the constant `Cqk` out of the `lintegral`
  have hw1 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
        (D.Cqk * Kforce α c z)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws := by
    intro c
    have hbase_le := hwfstN s hs hN (signBPrime row N) (Or.inr rfl) c (position c)
    have hpt : ∀ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
        (D.Cqk * Kforce α c z)) =
        ENNReal.ofReal D.Cqk * ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          ‖rieszKernel α (position z - position c)‖) := by
      intro z
      have hKc : Kforce α c z = ‖rieszKernel α (position z - position c)‖ := by
        rw [Kforce_comm α c z]; rfl
      rw [hKc,
        show Jker row N (signBPrime row N) flow.Φ s z c *
            (D.Cqk * ‖rieszKernel α (position z - position c)‖) =
          D.Cqk * (Jker row N (signBPrime row N) flow.Φ s z c *
            ‖rieszKernel α (position z - position c)‖) by ring,
        ENNReal.ofReal_mul D.hCqk0]
    calc ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          (D.Cqk * Kforce α c z)) ∂(vlasovMeasure f s)
        = ∫⁻ z : Phase, ENNReal.ofReal D.Cqk *
            ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position c)‖) ∂(vlasovMeasure f s) :=
          lintegral_congr hpt
      _ = ENNReal.ofReal D.Cqk * ∫⁻ z : Phase,
            ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position c)‖) ∂(vlasovMeasure f s) :=
          lintegral_const_mul _ (measurable_weighted_norm_fst (α := α) flow s hrow hN
            (Or.inr rfl) c)
      _ ≤ ENNReal.ofReal D.Cqk * ENNReal.ofReal (D.Cw * (N : ℝ) ^ (η / 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hbase_le zero_le
      _ = ENNReal.ofReal Aws := by
          rw [← ENNReal.ofReal_mul D.hCqk0]
  have hw0 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
        (D.Cqk * Kforce α c z)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws := by
    intro c
    have hbase_le := hwsndN s hs hN (signB row N) (Or.inl rfl) c (position c)
    have hpt : ∀ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
        (D.Cqk * Kforce α c z)) =
        ENNReal.ofReal D.Cqk * ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
          ‖rieszKernel α (position z - position c)‖) := by
      intro z
      have hKc : Kforce α c z = ‖rieszKernel α (position z - position c)‖ := by
        rw [Kforce_comm α c z]; rfl
      rw [hKc,
        show Jker row N (signB row N) flow.Φ s c z *
            (D.Cqk * ‖rieszKernel α (position z - position c)‖) =
          D.Cqk * (Jker row N (signB row N) flow.Φ s c z *
            ‖rieszKernel α (position z - position c)‖) by ring,
        ENNReal.ofReal_mul D.hCqk0]
    calc ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
          (D.Cqk * Kforce α c z)) ∂(vlasovMeasure f s)
        = ∫⁻ z : Phase, ENNReal.ofReal D.Cqk *
            ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
              ‖rieszKernel α (position z - position c)‖) ∂(vlasovMeasure f s) :=
          lintegral_congr hpt
      _ = ENNReal.ofReal D.Cqk * ∫⁻ z : Phase,
            ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
              ‖rieszKernel α (position z - position c)‖) ∂(vlasovMeasure f s) :=
          lintegral_const_mul _ (measurable_weighted_norm_snd (α := α) flow s hrow hN
            (Or.inl rfl) c)
      _ ≤ ENNReal.ofReal D.Cqk * ENNReal.ofReal (D.Cw * (N : ℝ) ^ (η / 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hbase_le zero_le
      _ = ENNReal.ofReal Aws := by
          rw [← ENNReal.ofReal_mul D.hCqk0]
  have hw1_same : ∀ c z0 : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
        (D.Cqk * Kforce α z z0)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws := by
    intro c z0
    have hbase_le := hwfstN s hs hN (signBPrime row N) (Or.inr rfl) c (position z0)
    have hpt : ∀ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
        (D.Cqk * Kforce α z z0)) =
        ENNReal.ofReal D.Cqk * ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          ‖rieszKernel α (position z - position z0)‖) := by
      intro z
      rw [show Jker row N (signBPrime row N) flow.Φ s z c *
            (D.Cqk * Kforce α z z0) =
          D.Cqk * (Jker row N (signBPrime row N) flow.Φ s z c *
            ‖rieszKernel α (position z - position z0)‖) by
            unfold Kforce; ring,
        ENNReal.ofReal_mul D.hCqk0]
    have hmeas : Measurable (fun z : Phase => ENNReal.ofReal
        (Jker row N (signBPrime row N) flow.Φ s z c *
          ‖rieszKernel α (position z - position z0)‖)) := by
      have hJ := measurable_Jker_ofReal_fst (α := α) flow s hrow hN
        (Or.inr (rfl : signBPrime row N = signBPrime row N)) c
      have hK : Measurable (fun z : Phase => ‖rieszKernel α (position z - position z0)‖) := by
        have hpos : Measurable (fun z : Phase => position z - position z0) :=
          measurable_fst.sub measurable_const
        exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos).norm
      have hEq : (fun z : Phase => ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          ‖rieszKernel α (position z - position z0)‖)) =
          fun z => ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c) *
            ENNReal.ofReal (‖rieszKernel α (position z - position z0)‖) := by
        funext z
        exact ENNReal.ofReal_mul (Jker_nonneg hrow hN (Or.inr rfl) flow.Φ s z c)
      rw [hEq]
      exact hJ.mul hK.ennreal_ofReal
    calc ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          (D.Cqk * Kforce α z z0)) ∂(vlasovMeasure f s)
        = ∫⁻ z : Phase, ENNReal.ofReal D.Cqk *
            ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position z0)‖) ∂(vlasovMeasure f s) :=
          lintegral_congr hpt
      _ = ENNReal.ofReal D.Cqk * ∫⁻ z : Phase,
            ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position z0)‖) ∂(vlasovMeasure f s) :=
          lintegral_const_mul _ hmeas
      _ ≤ ENNReal.ofReal D.Cqk * ENNReal.ofReal (D.Cw * (N : ℝ) ^ (η / 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hbase_le zero_le
      _ = ENNReal.ofReal Aws := by
          rw [← ENNReal.ofReal_mul D.hCqk0]
  have hw0_same : ∀ c z0 : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
        (D.Cqk * Kforce α z z0)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws := by
    intro c z0
    have hbase_le := hwfstN s hs hN (signB row N) (Or.inl rfl) c (position z0)
    have hpt : ∀ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
        (D.Cqk * Kforce α z z0)) =
        ENNReal.ofReal D.Cqk * ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
          ‖rieszKernel α (position z - position z0)‖) := by
      intro z
      rw [show Jker row N (signB row N) flow.Φ s z c *
            (D.Cqk * Kforce α z z0) =
          D.Cqk * (Jker row N (signB row N) flow.Φ s z c *
            ‖rieszKernel α (position z - position z0)‖) by
            unfold Kforce; ring,
        ENNReal.ofReal_mul D.hCqk0]
    have hmeas : Measurable (fun z : Phase => ENNReal.ofReal
        (Jker row N (signB row N) flow.Φ s z c *
          ‖rieszKernel α (position z - position z0)‖)) := by
      have hJ := measurable_Jker_ofReal_fst (α := α) flow s hrow hN
        (Or.inl (rfl : signB row N = signB row N)) c
      have hK : Measurable (fun z : Phase => ‖rieszKernel α (position z - position z0)‖) := by
        have hpos : Measurable (fun z : Phase => position z - position z0) :=
          measurable_fst.sub measurable_const
        exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hpos).norm
      have hEq : (fun z : Phase => ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
          ‖rieszKernel α (position z - position z0)‖)) =
          fun z => ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c) *
            ENNReal.ofReal (‖rieszKernel α (position z - position z0)‖) := by
        funext z
        exact ENNReal.ofReal_mul (Jker_nonneg hrow hN (Or.inl rfl) flow.Φ s z c)
      rw [hEq]
      exact hJ.mul hK.ennreal_ofReal
    calc ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
          (D.Cqk * Kforce α z z0)) ∂(vlasovMeasure f s)
        = ∫⁻ z : Phase, ENNReal.ofReal D.Cqk *
            ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position z0)‖) ∂(vlasovMeasure f s) :=
          lintegral_congr hpt
      _ = ENNReal.ofReal D.Cqk * ∫⁻ z : Phase,
            ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position z0)‖) ∂(vlasovMeasure f s) :=
          lintegral_const_mul _ hmeas
      _ ≤ ENNReal.ofReal D.Cqk * ENNReal.ofReal (D.Cw * (N : ℝ) ^ (η / 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hbase_le zero_le
      _ = ENNReal.ofReal Aws := by
          rw [← ENNReal.ofReal_mul D.hCqk0]
  -- the four region bounds as `lintegral` estimates
  have hLA1 := lintegral_nA1_le (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hs hN i j D.hCqk0 hQK hA00 hAws0 hAq0 hfst1 hsnd0 hw1 hw0 hq
  have hLA2 := lintegral_nA2_le (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hs hN i j D.hCqk0 hQK hA00 hAws0 hAq0
    hfst1 hsnd1 hfst0 hsnd0 hw1_same hw0_same hq
  have hLA3 := lintegral_nA3_le (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hs hN i j hA00 D.hKr0 hfst1 hsnd0 hK
  have hLA4 := lintegral_nA4_le (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hs hN i j hA00 D.hKr0 hsnd1 hsnd0 hK
  -- integrability of the four sums
  have hi1 : Integrable (fun Z : Config N => nA1 α χ row N flow.Φ s i j Z) μ :=
    integrable_nA1 (f := f) (χ := χ) (flow := flow) hbase hframe hχ hrow hα hs hN i j
  have hi2 : Integrable (fun Z : Config N => nA2 α χ row N flow.Φ s i j Z) μ :=
    integrable_nA2 (f := f) (χ := χ) (flow := flow) hbase hframe hχ hrow hα hs hN i j
  have hi3 : Integrable (fun Z : Config N => nA3 α χ row N flow.Φ s i j Z) μ :=
    integrable_nA3 (f := f) (χ := χ) (flow := flow) hbase hframe hrow hα hs hN i j
  have hi4 : Integrable (fun Z : Config N => nA4 α χ row N flow.Φ s i j Z) μ :=
    integrable_nA4 (f := f) (χ := χ) (flow := flow) hbase hframe hrow hα hs hN i j
  have hdi : Integrable (fun Z : Config N => diagPart α χ row N flow.Φ s i j Z) μ :=
    integrable_diagPart (f := f) (χ := χ) (flow := flow) hbase hframe hχ hrow hα hs hN i j
  -- Bochner bounds
  have hI1 : (∫ Z, nA1 α χ row N flow.Φ s i j Z ∂μ) ≤
      2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0) :=
    integral_le_of_lintegral_ofReal (nA1_nonneg row hN s hrow i j) hi1 hLA1 (by positivity)
  have hI2 : (∫ Z, nA2 α χ row N flow.Φ s i j Z ∂μ) ≤
      2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0) :=
    integral_le_of_lintegral_ofReal (nA2_nonneg row hN s hrow i j) hi2 hLA2 (by positivity)
  have hI3 : (∫ Z, nA3 α χ row N flow.Φ s i j Z ∂μ) ≤
      2 * (N : ℝ) * (A0 * A0 * D.Kr) :=
    integral_le_of_lintegral_ofReal (nA3_nonneg row hN s hrow i j) hi3 hLA3 (by positivity)
  have hI4 : (∫ Z, nA4 α χ row N flow.Φ s i j Z ∂μ) ≤
      2 * (N : ℝ) * (A0 * A0 * D.Kr) :=
    integral_le_of_lintegral_ofReal (nA4_nonneg row hN s hrow i j) hi4 hLA4 (by positivity)
  have hId : (∫ Z, diagPart α χ row N flow.Φ s i j Z ∂μ) ≤
      Cd * (N : ℝ) ^ η * B := hCdN s hs hN i j
  -- combine
  have hnl : ∀ Z : Config N, r1RowMeanK α χ row N flow.Φ s i j Z =
      diagPart α χ row N flow.Φ s i j Z + (nA1 α χ row N flow.Φ s i j Z +
        (nA2 α χ row N flow.Φ s i j Z + (nA3 α χ row N flow.Φ s i j Z +
          nA4 α χ row N flow.Φ s i j Z))) := by
    intro Z
    rw [rowMeanK_eq_diagPart_add_nodiagPart, nodiagPart_eq_nA1_add_nA2_add_nA3_add_nA4]
    ring
  have hI : (∫ Z, r1RowMeanK α χ row N flow.Φ s i j Z ∂μ) =
      (∫ Z, diagPart α χ row N flow.Φ s i j Z ∂μ) +
        ((∫ Z, nA1 α χ row N flow.Φ s i j Z ∂μ) +
          ((∫ Z, nA2 α χ row N flow.Φ s i j Z ∂μ) +
            ((∫ Z, nA3 α χ row N flow.Φ s i j Z ∂μ) +
              (∫ Z, nA4 α χ row N flow.Φ s i j Z ∂μ)))) := by
    have e1 : (∫ Z, (nA1 α χ row N flow.Φ s i j Z + (nA2 α χ row N flow.Φ s i j Z +
        (nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z))) ∂μ) =
        (∫ Z, nA1 α χ row N flow.Φ s i j Z ∂μ) +
          (∫ Z, (nA2 α χ row N flow.Φ s i j Z +
            (nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z)) ∂μ) :=
      integral_add hi1 (hi2.add (hi3.add hi4))
    have e2 : (∫ Z, (nA2 α χ row N flow.Φ s i j Z +
        (nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z)) ∂μ) =
        (∫ Z, nA2 α χ row N flow.Φ s i j Z ∂μ) +
          (∫ Z, (nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z) ∂μ) :=
      integral_add hi2 (hi3.add hi4)
    have e3 : (∫ Z, (nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z) ∂μ) =
        (∫ Z, nA3 α χ row N flow.Φ s i j Z ∂μ) +
          (∫ Z, nA4 α χ row N flow.Φ s i j Z ∂μ) :=
      integral_add hi3 hi4
    calc (∫ Z, r1RowMeanK α χ row N flow.Φ s i j Z ∂μ)
        = ∫ Z, (diagPart α χ row N flow.Φ s i j Z + (nA1 α χ row N flow.Φ s i j Z +
            (nA2 α χ row N flow.Φ s i j Z + (nA3 α χ row N flow.Φ s i j Z +
              nA4 α χ row N flow.Φ s i j Z)))) ∂μ :=
          integral_congr_ae (Eventually.of_forall hnl)
      _ = (∫ Z, diagPart α χ row N flow.Φ s i j Z ∂μ) +
            (∫ Z, (nA1 α χ row N flow.Φ s i j Z + (nA2 α χ row N flow.Φ s i j Z +
              (nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z))) ∂μ) :=
          integral_add hdi (hi1.add (hi2.add (hi3.add hi4)))
      _ = (∫ Z, diagPart α χ row N flow.Φ s i j Z ∂μ) +
            ((∫ Z, nA1 α χ row N flow.Φ s i j Z ∂μ) +
              (∫ Z, (nA2 α χ row N flow.Φ s i j Z +
                (nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z)) ∂μ)) := by
          rw [e1]
      _ = (∫ Z, diagPart α χ row N flow.Φ s i j Z ∂μ) +
            ((∫ Z, nA1 α χ row N flow.Φ s i j Z ∂μ) +
              ((∫ Z, nA2 α χ row N flow.Φ s i j Z ∂μ) +
                (∫ Z, (nA3 α χ row N flow.Φ s i j Z + nA4 α χ row N flow.Φ s i j Z) ∂μ))) := by
          rw [e2]
      _ = (∫ Z, diagPart α χ row N flow.Φ s i j Z ∂μ) +
            ((∫ Z, nA1 α χ row N flow.Φ s i j Z ∂μ) +
              ((∫ Z, nA2 α χ row N flow.Φ s i j Z ∂μ) +
                ((∫ Z, nA3 α χ row N flow.Φ s i j Z ∂μ) +
                  (∫ Z, nA4 α χ row N flow.Φ s i j Z ∂μ)))) := by
          rw [e3]
  have hIall : (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂μ) =
      (∫ Z, r1RowMeanK α χ row N flow.Φ s i j Z ∂μ) :=
    integral_congr_ae (r1RowMean_ae_eq_r1RowMeanK (f := f) hbase (flow := flow) hframe
      row N hs χ i j)
  have hh2b0 : 0 ≤ (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) := by
    have h1 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le (1 + (row.d : ℝ))
    exact mul_nonneg h1 h2
  have hfin := r1_row_const_ineq (Cf := D.Cf) (Cw := D.Cw) (Cq := D.Cq) (Cqk := D.Cqk)
    (Kr := D.Kr) (Cd := Cd) (N := (N : ℝ)) (Nη := (N : ℝ) ^ η)
    (Nηh := (N : ℝ) ^ (η / 2)) (h2 := (signH row N) ^ 2)
    (bp := (signB row N) ^ (1 + (row.d : ℝ)))
    hCf0 hCw0 hCq0 hCqk0 hKr0 hCd0 hH2 hh2le hbpow0 hNpos hNη0 (N_rpow_half_mul hN η)
  have hmiddle : (∫ Z, diagPart α χ row N flow.Φ s i j Z ∂μ) +
          ((∫ Z, nA1 α χ row N flow.Φ s i j Z ∂μ) +
            ((∫ Z, nA2 α χ row N flow.Φ s i j Z ∂μ) +
              ((∫ Z, nA3 α χ row N flow.Φ s i j Z ∂μ) +
                (∫ Z, nA4 α χ row N flow.Φ s i j Z ∂μ)))) ≤
      Cd * (N : ℝ) ^ η * B +
          ((2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0)) +
            ((2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0)) +
              ((2 * (N : ℝ) * (A0 * A0 * D.Kr)) + (2 * (N : ℝ) * (A0 * A0 * D.Kr))))) := by
    linarith [hId, hI1, hI2, hI3, hI4]
  calc (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂μ)
      = (∫ Z, diagPart α χ row N flow.Φ s i j Z ∂μ) +
          ((∫ Z, nA1 α χ row N flow.Φ s i j Z ∂μ) +
            ((∫ Z, nA2 α χ row N flow.Φ s i j Z ∂μ) +
              ((∫ Z, nA3 α χ row N flow.Φ s i j Z ∂μ) +
                (∫ Z, nA4 α χ row N flow.Φ s i j Z ∂μ)))) := by
        rw [hIall, hI]
    _ ≤ Cd * (N : ℝ) ^ η * B +
          ((2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0)) +
            ((2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0)) +
              ((2 * (N : ℝ) * (A0 * A0 * D.Kr)) + (2 * (N : ℝ) * (A0 * A0 * D.Kr))))) := hmiddle
    _ ≤ (4 * D.Cf ^ 2 * D.Cq + 8 * D.Cqk * D.Cw * D.Cf + 4 * D.Cf ^ 2 * D.Kr + Cd) *
          (N : ℝ) ^ η * B := by
        simpa only [B, A0, Aws, Aq] using hfin

end RieszChaos.ProofsB.S10.R1
