module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.TwoLaw.TwoLawAuxA
public import RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformAssemble
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1R1RowUniformDiag
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1R1RowUniformLeaf
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1R1RowUniformMomentDefs
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Decomp
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Int
public import RieszChaos.ProofsB.TwoLaw.S10R1R1SumB
public import RieszChaos.ProofsB.TwoLaw.S10R1R1SumBounds
public import RieszChaos.ProofsB.TwoLaw.S10RowControlUniform
public import RieszChaos.ProofsB.TwoLaw.S9RowUniformAdapter

/-! Version for two laws of
`RieszChaos.ProofsB.S10.OneRow.M1R1RowUniformAssemble`:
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

theorem B1B0W_mean_proved_of_moment_row_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hS9 : S9JInputRowUniform_gen lawD α T f χ row flow)
    (hmom : RieszChaos.ProofsB.S10.M1.R1MomentInputUniform_gen lawN α T f χ row flow) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i j : Fin N,
        (∫ Z, r1RowMean α χ row N flow.Φ s i j Z ∂(productLaw (lawN N) s N)) ≤
          C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  classical
  intro η hη
  have hε : 0 < η / 2 := by positivity
  obtain ⟨D, -⟩ := exists_nodLeafData_row_uniform_gen hbase hframe hχ hrow hα hd2 hS9
    (ε := η / 2) hε
  obtain ⟨C0, hC00, hC0ev⟩ :=
    predictionBStar_W_mean_le_row_uniform_gen hbase hframe hχ hrow hα hd2 hS9 η hη
  
  have hbnd0 : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (hN : 1 ≤ N) (i j : Fin N),
      (∫ Z, rowMeanB1W α χ row N flow.Φ s i j Z ∂(productLaw (lawN N) s N)) ≤
        C0 * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    filter_upwards [hC0ev] with N hN
    intro s hs hN1 i j
    exact (hN s hs hN1 i j (signBPrime row N) (Or.inr rfl)).2
  
  have hgoodprob : ∀ Dd : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (productLaw (lawN N) s N).real
        {Z : Config N | ¬ R1GoodRow 1 α T f χ row flow s N Z} ≤
        (N : ℝ) ^ (-Dd) := by
    intro Dd
    filter_upwards [prediction_good_probability_row_uniform_law hα hrow hd2
        hbase hframe hχ Dd, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    intro s hs
    have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
    have hprob1 : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
      hbase.lawN_prob N _ hsprof
    have hprob1' : IsProbabilityMeasure (oneParticleMeasure ((lawN N) s)) := hprob1
    have : IsProbabilityMeasure (productLaw (lawN N) s N) := by
      unfold productLaw productMeasure
      infer_instance
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hN s hs)
    intro Z hZ hPG
    exact hZ (R1GoodRow_of_PredictionGoodRow hN1 hPG)
  
  obtain ⟨Cm, M, hCm, hmom_ev⟩ := hmom
  have hCf0 : 0 ≤ D.Cf := D.hCf0
  have hCw0 : 0 ≤ D.Cw := D.hCw0
  have hCq0 : 0 ≤ D.Cq := D.hCq0
  have hCqk0 : 0 ≤ D.Cqk := D.hCqk0
  have hKr0 : 0 ≤ D.Kr := D.hKr0
  obtain ⟨Cd, hCd0, hCdev⟩ := integral_diagPart_le_row_uniform_gen (f := f) (χ := χ) (flow := flow)
    (row := row) hbase hframe hχ hrow hα hS9 hC00 (by norm_num : (0:ℝ) ≤ 1) η hη
    hbnd0 hgoodprob hCm hmom_ev
  refine ⟨4 * D.Cf ^ 2 * D.Cq + 8 * D.Cqk * D.Cw * D.Cf + 4 * D.Cf ^ 2 * D.Kr + Cd,
    by positivity, ?_⟩
  filter_upwards [D.hfst, D.hsnd, D.hwfst, D.hwsnd, D.hq, hbnd0, hCdev, hmom_ev,
    eventually_ge_atTop (1 : ℕ)] with N hfstN hsndN hwfstN hwsndN hqN hbN hCdN hmomN hN1
  intro s hs i j
  have hN : 1 ≤ N := hN1
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  let μ := productLaw (lawN N) s N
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
  
  have hfst1 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
        ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0 :=
    fun c => gaA_lintegral_lawN_le hbase N hsprof (hfstN s hs hN (signBPrime row N) (Or.inr rfl) c)
  have hsnd1 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s c z)
        ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0 :=
    fun c => gaA_lintegral_lawN_le hbase N hsprof (hsndN s hs hN (signBPrime row N) (Or.inr rfl) c)
  have hfst0 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c)
        ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0 :=
    fun c => gaA_lintegral_lawN_le hbase N hsprof (hfstN s hs hN (signB row N) (Or.inl rfl) c)
  have hsnd0 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
        ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal A0 :=
    fun c => gaA_lintegral_lawN_le hbase N hsprof (hsndN s hs hN (signB row N) (Or.inl rfl) c)
  have hQK : ∀ z z' : Phase,
      Qdiff α χ row N (signB row N) z z' ≤ D.Cqk * Kforce α z z' :=
    D.hQK row hrow hN (signB_pos' row hN) (signB_le_signH row hrow hN)
  have hq : ∀ c : Phase, ∫⁻ z : Phase,
      QdiffE α χ row N (signB row N) c z ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Aq :=
    fun c => gaA_lintegral_lawN_le hbase N hsprof (hqN s hs hN (signB row N) (Or.inl rfl) c)
  have hK : ∀ c : Phase,
      ∫⁻ z : Phase, KforceE α c z ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal D.Kr :=
    fun c => gaA_lintegral_lawN_le hbase N hsprof (D.hK s hsprof c)
  
  have hw1 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
        (D.Cqk * Kforce α c z)) ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Aws := by
    intro c
    have hbase_le := gaA_lintegral_lawN_le hbase N hsprof (hwfstN s hs hN (signBPrime row N) (Or.inr rfl) c (position c))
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
          (D.Cqk * Kforce α c z)) ∂(vlasovMeasure (lawN N) s)
        = ∫⁻ z : Phase, ENNReal.ofReal D.Cqk *
            ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position c)‖) ∂(vlasovMeasure (lawN N) s) :=
          lintegral_congr hpt
      _ = ENNReal.ofReal D.Cqk * ∫⁻ z : Phase,
            ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position c)‖) ∂(vlasovMeasure (lawN N) s) :=
          lintegral_const_mul _ (measurable_weighted_norm_fst (α := α) flow s hrow hN
            (Or.inr rfl) c)
      _ ≤ ENNReal.ofReal D.Cqk * ENNReal.ofReal (D.Cw * (N : ℝ) ^ (η / 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hbase_le zero_le
      _ = ENNReal.ofReal Aws := by
          rw [← ENNReal.ofReal_mul D.hCqk0]
  have hw0 : ∀ c : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
        (D.Cqk * Kforce α c z)) ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Aws := by
    intro c
    have hbase_le := gaA_lintegral_lawN_le hbase N hsprof (hwsndN s hs hN (signB row N) (Or.inl rfl) c (position c))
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
          (D.Cqk * Kforce α c z)) ∂(vlasovMeasure (lawN N) s)
        = ∫⁻ z : Phase, ENNReal.ofReal D.Cqk *
            ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
              ‖rieszKernel α (position z - position c)‖) ∂(vlasovMeasure (lawN N) s) :=
          lintegral_congr hpt
      _ = ENNReal.ofReal D.Cqk * ∫⁻ z : Phase,
            ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
              ‖rieszKernel α (position z - position c)‖) ∂(vlasovMeasure (lawN N) s) :=
          lintegral_const_mul _ (measurable_weighted_norm_snd (α := α) flow s hrow hN
            (Or.inl rfl) c)
      _ ≤ ENNReal.ofReal D.Cqk * ENNReal.ofReal (D.Cw * (N : ℝ) ^ (η / 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hbase_le zero_le
      _ = ENNReal.ofReal Aws := by
          rw [← ENNReal.ofReal_mul D.hCqk0]
  have hw1_same : ∀ c z0 : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
        (D.Cqk * Kforce α z z0)) ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Aws := by
    intro c z0
    have hbase_le := gaA_lintegral_lawN_le hbase N hsprof (hwfstN s hs hN (signBPrime row N) (Or.inr rfl) c (position z0))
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
          (D.Cqk * Kforce α z z0)) ∂(vlasovMeasure (lawN N) s)
        = ∫⁻ z : Phase, ENNReal.ofReal D.Cqk *
            ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position z0)‖) ∂(vlasovMeasure (lawN N) s) :=
          lintegral_congr hpt
      _ = ENNReal.ofReal D.Cqk * ∫⁻ z : Phase,
            ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position z0)‖) ∂(vlasovMeasure (lawN N) s) :=
          lintegral_const_mul _ hmeas
      _ ≤ ENNReal.ofReal D.Cqk * ENNReal.ofReal (D.Cw * (N : ℝ) ^ (η / 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hbase_le zero_le
      _ = ENNReal.ofReal Aws := by
          rw [← ENNReal.ofReal_mul D.hCqk0]
  have hw0_same : ∀ c z0 : Phase, ∫⁻ z : Phase,
      ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
        (D.Cqk * Kforce α z z0)) ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Aws := by
    intro c z0
    have hbase_le := gaA_lintegral_lawN_le hbase N hsprof (hwfstN s hs hN (signB row N) (Or.inl rfl) c (position z0))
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
          (D.Cqk * Kforce α z z0)) ∂(vlasovMeasure (lawN N) s)
        = ∫⁻ z : Phase, ENNReal.ofReal D.Cqk *
            ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position z0)‖) ∂(vlasovMeasure (lawN N) s) :=
          lintegral_congr hpt
      _ = ENNReal.ofReal D.Cqk * ∫⁻ z : Phase,
            ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
              ‖rieszKernel α (position z - position z0)‖) ∂(vlasovMeasure (lawN N) s) :=
          lintegral_const_mul _ hmeas
      _ ≤ ENNReal.ofReal D.Cqk * ENNReal.ofReal (D.Cw * (N : ℝ) ^ (η / 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hbase_le zero_le
      _ = ENNReal.ofReal Aws := by
          rw [← ENNReal.ofReal_mul D.hCqk0]
  
  have hLA1 := lintegral_nA1_le_gen (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hs hN i j D.hCqk0 hQK hA00 hAws0 hAq0 hfst1 hsnd0 hw1 hw0 hq
  have hLA2 := lintegral_nA2_le_gen (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hs hN i j D.hCqk0 hQK hA00 hAws0 hAq0
    hfst1 hsnd1 hfst0 hsnd0 hw1_same hw0_same hq
  have hLA3 := lintegral_nA3_le_gen (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hs hN i j hA00 D.hKr0 hfst1 hsnd0 hK
  have hLA4 := lintegral_nA4_le_gen (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hs hN i j hA00 D.hKr0 hsnd1 hsnd0 hK
  
  have hi1 : Integrable (fun Z : Config N => nA1 α χ row N flow.Φ s i j Z) μ :=
    integrable_nA1_gen (f := f) (χ := χ) (flow := flow) hbase hframe hχ hrow hα hs hN i j
  have hi2 : Integrable (fun Z : Config N => nA2 α χ row N flow.Φ s i j Z) μ :=
    integrable_nA2_gen (f := f) (χ := χ) (flow := flow) hbase hframe hχ hrow hα hs hN i j
  have hi3 : Integrable (fun Z : Config N => nA3 α χ row N flow.Φ s i j Z) μ :=
    integrable_nA3_gen (f := f) (χ := χ) (flow := flow) hbase hframe hrow hα hs hN i j
  have hi4 : Integrable (fun Z : Config N => nA4 α χ row N flow.Φ s i j Z) μ :=
    integrable_nA4_gen (f := f) (χ := χ) (flow := flow) hbase hframe hrow hα hs hN i j
  have hdi : Integrable (fun Z : Config N => diagPart α χ row N flow.Φ s i j Z) μ :=
    integrable_diagPart_gen (f := f) (χ := χ) (flow := flow) hbase hframe hχ hrow hα hs hN i j
  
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
    integral_congr_ae (r1RowMean_ae_eq_r1RowMeanK_gen (f := f) hbase (flow := flow) hframe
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
