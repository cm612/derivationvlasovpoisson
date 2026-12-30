module

public import RieszChaos.ProofsB.S10.R1.R1Diag01
public import RieszChaos.ProofsB.S10.R1.R1Int
public import RieszChaos.ProofsB.S10.AllR.S10AllR
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Fields
public import RieszChaos.ProofsB.S3.GoodInputsS2
public import RieszChaos.ProofsB.S3.GoodAux

@[expose] public section
/-!
# S10 `r = 1`: the diagonal (`k = b`) part of the row

The `r = 1` row splits as `diagPart + nodiagPart` (`R1Decomp`).  The four
non-diagonal sums are bounded in `R1Sum` / `R1SumB`.  This module treats
the diagonal term `diagPart`, i.e. the case `k = r'` of TeX 1665: on the
row good event (`PredictionGood`, TeX `eq:good`) the coarse row sums of
`J^b` are bounded by `1`, so `diagPart` is comparable to the `r = 0`
mean row `rowMeanB1W`; off the good event the deterministic polynomial
bound `J^b <= 130 N` (`Jker_le_poly`) is used.  The complement of a
measurable sufficient good event `R1Good` is controlled by Hölder
(`setIntegral_le_moment_rpow`) from an explicit `L^p` moment bound of the
`r = 0` mean row.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB
/-- Integral bound for the diagonal part `diagPart`: on the measurable good
event `R1Good` it is bounded by twice the `r = 0` mean row, and its
complement by Hölder from an explicit `L^p` moment bound (`1 < p`) of the
`r = 0` mean row, using the good-event probability `N^{-D}`. -/
theorem integral_diagPart_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS9 : S9JInput α T f χ flow s)
    {C0 Cg : ℝ} (hC0 : 0 ≤ C0) (hCg : 0 ≤ Cg) (η : ℝ) (hη : 0 < η)
    (hbnd : ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N),
      (∫ Z, rowMeanB1W α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
        C0 * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹))
    (hgoodprob : ∀ D : ℝ, ∀ᶠ N : ℕ in atTop,
      (productLaw f s N).real {Z : Config N | ¬ R1Good Cg α T f χ flow s N Z} ≤
        (N : ℝ) ^ (-D))
    {Cm M : ℝ} (hCm : 0 ≤ Cm)
    (hrow43 : ∀ᶠ N : ℕ in atTop, ∀ i j : Fin N,
      ∫⁻ Z : Config N, ENNReal.ofReal ((rowMeanB1W α χ row N flow.Φ s i j Z) ^ (4 / 3 : ℝ))
          ∂(productLaw f s N) ≤ ENNReal.ofReal (Cm * (N : ℝ) ^ M)) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N) (i j : Fin N),
      (∫ Z, diagPart α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
        Cd * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  classical
  obtain ⟨K, hK0, hK⟩ := hS9.le_H
  set D : ℝ := 3 * M + 4 * η + 16 with hDdef
  have hKpred : ∀ᶠ N : ℕ in atTop, K * (Cg * predictionTarget row N 0) ≤ 1 := by
    have hpA : 0 < predictionA0 row - predictionKappa := by
      have := predictionKappa_lt_A0 row hrow; linarith
    filter_upwards [eventual_const_mul_lengthScale_le (p := predictionA0 row - predictionKappa)
      (q := 0) (C := K * Cg) (by positivity) hpA] with N hN
    have h1 : predictionTarget row N 0 = lengthScale (predictionA0 row - predictionKappa) N := by
      have := predictionTarget_eq_lengthScale row N 0
      simpa using this
    have h2 : lengthScale (0 : ℝ) N = 1 := by simp [lengthScale]
    rw [h1]
    rw [show K * (Cg * lengthScale (predictionA0 row - predictionKappa) N) =
      (K * Cg) * lengthScale (predictionA0 row - predictionKappa) N by ring]
    exact hN.trans_eq h2
  refine ⟨2 * C0 + 260 * Cm ^ (3 / 4 : ℝ), by positivity, ?_⟩
  filter_upwards [hbnd, hrow43, hgoodprob D, hKpred, eventually_ge_atTop (1 : ℕ)]
    with N hbN hrow43N hprob hKp hN1
  intro hN i j
  let μ := productLaw f s N
  let G : Set (Config N) := {Z : Config N | R1Good Cg α T f χ flow s N Z}
  let B : ℝ := (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hBnn : 0 ≤ B := by
    dsimp [B]
    have h1 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le _
    positivity
  have hNη : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le _
  have hrowmean_nn : ∀ Z, 0 ≤ rowMeanB1W α χ row N flow.Φ s i j Z := fun Z =>
    rowMeanB1W_nonneg hrow hN i j Z
  have hh2b : 0 ≤ (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) := by
    have h2 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le _
    positivity
  have hNin : 0 ≤ (N : ℝ)⁻¹ := by positivity
  -- integrability of the mean row and of `diagPart`
  have hrm_int : Integrable (fun Z => rowMeanB1W α χ row N flow.Φ s i j Z) μ :=
    predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs hN i j (Or.inr rfl)
  have hdiag_int : Integrable (fun Z => diagPart α χ row N flow.Φ s i j Z) μ :=
    integrable_diagPart (f := f) (χ := χ) (flow := flow) hbase hframe hχ hrow hα hs hN i j
  have hGmeas : MeasurableSet G := measurableSet_R1Good
  have hprob1 : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe (profileTimeInterval_subset hs)
  have : IsProbabilityMeasure (vlasovMeasure f s) := hprob1
  have hprob1' : IsProbabilityMeasure (oneParticleMeasure (f s)) := hprob1
  have hprobP : IsProbabilityMeasure μ := by
    dsimp [μ]
    unfold productLaw productMeasure
    infer_instance
  have hdist_ae : ∀ᵐ Z ∂μ, ∀ a b : Fin N, a ≠ b → Z a ≠ Z b :=
    ae_phase_pair_ne (f := f) (s := s) (N := N)
  -- good-event pointwise bound
  have hgood_le : ∀ᵐ Z ∂μ, Z ∈ G →
      diagPart α χ row N flow.Φ s i j Z ≤
        2 * (K * (Cg * predictionTarget row N 0)) * rowMeanB1W α χ row N flow.Φ s i j Z := by
    filter_upwards [hdist_ae] with Z hZ hZG
    exact diagPart_le_of_rowsum hframe hrow hN i j hZ
      (R1Good_rowsum (χ := χ) hCg hK0 hZG hrow hN
        (fun k p' => hK row hrow N hN (signB row N) (Or.inl rfl) k p' Z) i j)
  -- deterministic bound off the good event
  have hbad_le : ∀ᵐ Z ∂μ, Z ∈ Gᶜ →
      diagPart α χ row N flow.Φ s i j Z ≤ 260 * (N : ℝ) * rowMeanB1W α χ row N flow.Φ s i j Z := by
    filter_upwards [hdist_ae] with Z hZ _
    exact diagPart_le_det hframe hrow hs hN i j hZ
  have hsplit := integral_add_compl (μ := μ) (f := fun Z => diagPart α χ row N flow.Φ s i j Z)
    hGmeas hdiag_int
  -- good part
  have hG_le : (∫ Z in G, diagPart α χ row N flow.Φ s i j Z ∂μ) ≤
      2 * C0 * (N : ℝ) ^ η * B := by
    have hintG : Integrable (fun Z => diagPart α χ row N flow.Φ s i j Z) (μ.restrict G) :=
      hdiag_int.restrict (s := G)
    have hintR : Integrable (fun Z => 2 * (K * (Cg * predictionTarget row N 0)) *
        rowMeanB1W α χ row N flow.Φ s i j Z) (μ.restrict G) :=
      (hrm_int.restrict (s := G)).const_mul _
    have hmono : (∫ Z in G, diagPart α χ row N flow.Φ s i j Z ∂μ) ≤
        ∫ Z in G, 2 * (K * (Cg * predictionTarget row N 0)) *
          rowMeanB1W α χ row N flow.Φ s i j Z ∂μ := by
      refine integral_mono_ae hintG hintR ?_
      filter_upwards [ae_restrict_of_ae hgood_le, ae_restrict_mem hGmeas]
        with Z hZ hZG
      exact hZ hZG
    have hconst : (∫ Z in G, 2 * (K * (Cg * predictionTarget row N 0)) *
          rowMeanB1W α χ row N flow.Φ s i j Z ∂μ) =
        2 * (K * (Cg * predictionTarget row N 0)) *
          ∫ Z in G, rowMeanB1W α χ row N flow.Φ s i j Z ∂μ :=
      integral_const_mul _ _
    have hle_int : (∫ Z in G, rowMeanB1W α χ row N flow.Φ s i j Z ∂μ) ≤
        ∫ Z, rowMeanB1W α χ row N flow.Φ s i j Z ∂μ :=
      setIntegral_le_integral hrm_int (Eventually.of_forall hrowmean_nn)
    have hb := hbN hN i j
    have hρ1 : 0 ≤ K * (Cg * predictionTarget row N 0) := by
      have := predictionTarget_pos row hrow hN 0
      positivity
    have hintGnn : 0 ≤ ∫ Z in G, rowMeanB1W α χ row N flow.Φ s i j Z ∂μ :=
      integral_nonneg fun Z => hrowmean_nn Z
    calc (∫ Z in G, diagPart α χ row N flow.Φ s i j Z ∂μ)
        ≤ ∫ Z in G, 2 * (K * (Cg * predictionTarget row N 0)) *
            rowMeanB1W α χ row N flow.Φ s i j Z ∂μ := hmono
      _ = 2 * (K * (Cg * predictionTarget row N 0)) *
            ∫ Z in G, rowMeanB1W α χ row N flow.Φ s i j Z ∂μ := hconst
      _ ≤ 2 * 1 * ∫ Z in G, rowMeanB1W α χ row N flow.Φ s i j Z ∂μ := by
            apply mul_le_mul_of_nonneg_right _ hintGnn
            linarith [hKp]
      _ ≤ 2 * (C0 * (N : ℝ) ^ η * B) := by
            have := hle_int.trans hb
            linarith
      _ = 2 * C0 * (N : ℝ) ^ η * B := by ring
  -- bad part
  have hmeas_rm : Measurable (fun Z : Config N => rowMeanB1W α χ row N flow.Φ s i j Z) :=
    measurable_predictionRowMean_BStar hχ flow s row N hN (signBPrime_pos' row hN) i j
  have hGc_le : (∫ Z in Gᶜ, diagPart α χ row N flow.Φ s i j Z ∂μ) ≤
      260 * Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ η * B := by
    have hintGc : Integrable (fun Z => diagPart α χ row N flow.Φ s i j Z) (μ.restrict Gᶜ) :=
      hdiag_int.restrict (s := Gᶜ)
    have hintR : Integrable (fun Z => 260 * (N : ℝ) *
        rowMeanB1W α χ row N flow.Φ s i j Z) (μ.restrict Gᶜ) :=
      (hrm_int.restrict (s := Gᶜ)).const_mul _
    have hmono : (∫ Z in Gᶜ, diagPart α χ row N flow.Φ s i j Z ∂μ) ≤
        ∫ Z in Gᶜ, 260 * (N : ℝ) * rowMeanB1W α χ row N flow.Φ s i j Z ∂μ := by
      refine integral_mono_ae hintGc hintR ?_
      filter_upwards [ae_restrict_of_ae hbad_le, ae_restrict_mem hGmeas.compl]
        with Z hZ hZG
      exact hZ hZG
    have hconst : (∫ Z in Gᶜ, 260 * (N : ℝ) * rowMeanB1W α χ row N flow.Φ s i j Z ∂μ) =
        260 * (N : ℝ) * ∫ Z in Gᶜ, rowMeanB1W α χ row N flow.Φ s i j Z ∂μ :=
      integral_const_mul _ _
    have hCmN_nn : 0 ≤ Cm * (N : ℝ) ^ M := by
      have := Real.rpow_nonneg hNpos.le M
      positivity
    have hMp_nn : 0 ≤ (N : ℝ) ^ (-D) := Real.rpow_nonneg hNpos.le _
    have hholder := holder_bad_lintegral_le (μ := μ) hGmeas.compl hmeas_rm hrowmean_nn
      hCmN_nn (hrow43N i j) hprob hMp_nn
    have hconv : (∫ Z in Gᶜ, rowMeanB1W α χ row N flow.Φ s i j Z ∂μ) =
        (∫⁻ Z in Gᶜ, ENNReal.ofReal (rowMeanB1W α χ row N flow.Φ s i j Z) ∂μ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (μ := μ.restrict Gᶜ)
        (Eventually.of_forall hrowmean_nn) hmeas_rm.aestronglyMeasurable]
    have hpow_eq : (Cm * (N : ℝ) ^ M) ^ (3 / 4 : ℝ) * ((N : ℝ) ^ (-D)) ^ (1 / 4 : ℝ) =
        Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(η + 4)) := by
      rw [Real.mul_rpow hCm (Real.rpow_nonneg hNpos.le M)]
      have h1 : ((N : ℝ) ^ M) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (M * (3 / 4)) := by
        rw [← Real.rpow_mul hNpos.le]
      have h2 : ((N : ℝ) ^ (-D)) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (-D * (1 / 4)) := by
        rw [← Real.rpow_mul hNpos.le]
      rw [h1, h2, mul_assoc, ← Real.rpow_add hNpos]
      congr 1
      rw [hDdef]
      ring
    have hstep_le : (∫ Z in Gᶜ, rowMeanB1W α χ row N flow.Φ s i j Z ∂μ) ≤
        Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(η + 4)) := by
      rw [hconv]
      have hnn : 0 ≤ Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(η + 4)) := by
        have h1 : 0 ≤ Cm ^ (3 / 4 : ℝ) := Real.rpow_nonneg hCm _
        have h2 : 0 ≤ (N : ℝ) ^ (-(η + 4)) := Real.rpow_nonneg hNpos.le _
        positivity
      have hle : (∫⁻ Z in Gᶜ, ENNReal.ofReal (rowMeanB1W α χ row N flow.Φ s i j Z) ∂μ) ≤
          ENNReal.ofReal (Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(η + 4))) := by
        rw [← hpow_eq]
        exact hholder
      exact ENNReal.toReal_le_of_le_ofReal hnn hle
    have hbase_le : 260 * (N : ℝ) * (Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(η + 4))) ≤
        260 * Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ η * B := by
      have hCm34 : 0 ≤ Cm ^ (3 / 4 : ℝ) := Real.rpow_nonneg hCm _
      have e1 : (N : ℝ) * (N : ℝ) ^ (-(η + 4)) = (N : ℝ) ^ (1 + -(η + 4)) := by
        rw [Real.rpow_add hNpos, Real.rpow_one]
      have e2 : (N : ℝ) ^ (1 + -(η + 4)) ≤ (N : ℝ) ^ η * B := by
        have hexp : 1 + -(η + 4) ≤ η - 1 := by linarith
        have hstep1 : (N : ℝ) ^ (1 + -(η + 4)) ≤ (N : ℝ) ^ (η - 1) :=
          Real.rpow_le_rpow_of_exponent_le hNge1 hexp
        have hstep2 : (N : ℝ) ^ (η - 1) = (N : ℝ) ^ η * (N : ℝ) ^ ((-1 : ℝ)) := by
          rw [show η - 1 = η + (-1 : ℝ) by ring, Real.rpow_add hNpos]
        have hstep3 : (N : ℝ) ^ ((-1 : ℝ)) ≤ B := by
          have h1 : (N : ℝ) ^ ((-1 : ℝ)) = (N : ℝ)⁻¹ := Real.rpow_neg_one N
          rw [h1]
          dsimp [B]
          linarith [hh2b]
        calc (N : ℝ) ^ (1 + -(η + 4)) ≤ (N : ℝ) ^ (η - 1) := hstep1
          _ = (N : ℝ) ^ η * (N : ℝ) ^ ((-1 : ℝ)) := hstep2
          _ ≤ (N : ℝ) ^ η * B := mul_le_mul_of_nonneg_left hstep3 hNη
      calc 260 * (N : ℝ) * (Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(η + 4)))
          = 260 * Cm ^ (3 / 4 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (-(η + 4))) := by ring
        _ = 260 * Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 + -(η + 4)) := by rw [e1]
        _ ≤ 260 * Cm ^ (3 / 4 : ℝ) * ((N : ℝ) ^ η * B) :=
              mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = 260 * Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ η * B := by ring
    calc (∫ Z in Gᶜ, diagPart α χ row N flow.Φ s i j Z ∂μ)
        ≤ ∫ Z in Gᶜ, 260 * (N : ℝ) * rowMeanB1W α χ row N flow.Φ s i j Z ∂μ := hmono
      _ = 260 * (N : ℝ) * ∫ Z in Gᶜ, rowMeanB1W α χ row N flow.Φ s i j Z ∂μ := hconst
      _ ≤ 260 * (N : ℝ) * (Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(η + 4))) :=
            mul_le_mul_of_nonneg_left hstep_le (by positivity)
      _ ≤ 260 * Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ η * B := hbase_le
  calc (∫ Z, diagPart α χ row N flow.Φ s i j Z ∂μ)
      = (∫ Z in G, diagPart α χ row N flow.Φ s i j Z ∂μ) +
          (∫ Z in Gᶜ, diagPart α χ row N flow.Φ s i j Z ∂μ) := hsplit.symm
    _ ≤ 2 * C0 * (N : ℝ) ^ η * B + 260 * Cm ^ (3 / 4 : ℝ) * (N : ℝ) ^ η * B :=
          add_le_add hG_le hGc_le
    _ = (2 * C0 + 260 * Cm ^ (3 / 4 : ℝ)) * (N : ℝ) ^ η * B := by ring


end RieszChaos.ProofsB.S10.R1
