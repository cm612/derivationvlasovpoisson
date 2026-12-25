module

public import RieszChaos.ProofsB.GenLiminfDefs

/-!
# Gaussian CLT-transfer input (M4 for the Gaussian reference law)

Extracted from the Gaussian `liminf` common analysis: for every sequence
`t_N → 0` with `L/2 ≤ t_N log N` eventually, the `genLimDX` CDF limits hold
at every threshold.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

theorem gaussianRefLiminfCLTInput
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) :
    RefLiminfCLTInput (f := f) D Gd .gaussian (fun _ => 0) := by
  intro tSeq L hL htpos htend hLt x
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let A : ℝ := genLimThr Gd.c L
  let a : ℝ := genLimA Gd.c
  have hapos : 0 < a := by
    dsimp [a, genLimA]
    exact Real.sqrt_pos.mpr (by have := Gd.hc; positivity)
  have hApos : 0 < A := by
    dsimp [A, genLimThr]
    exact mul_pos hapos (Real.sqrt_pos.mpr hL)
  have hA2 : A ^ 2 = Gd.c * L / 64000 := by
    dsimp [A, genLimThr, genLimA]
    rw [mul_pow, Real.sq_sqrt (by have := Gd.hc; positivity : 0 ≤ Gd.c / 64000),
      Real.sq_sqrt hL.le]
    ring
  let mN : ℕ → ℕ := fun N => gaussianHeadlineM N
  let l : ℕ → ℕ := fun N => (gaussianHeadlineFamily Gd N).l
  let φ : ∀ N : ℕ, Fin (l N) → Phase → ℝ := fun N => (gaussianHeadlineFamily Gd N).φ
  let hφ : ∀ N : ℕ, ∀ b : Fin (l N), IsCentredTest (vlasovMeasure f 0) (φ N b) :=
    fun N => (gaussianHeadlineFamily Gd N).hφ
  let horth : ∀ N : ℕ, Orthonormal ℝ
      (fun b : Fin (l N) => centredTestClass (vlasovMeasure f 0) (φ N b) (hφ N b)) :=
    fun N => (gaussianHeadlineFamily Gd N).horth
  let hCb : ∀ N : ℕ, ∀ b : Fin (l N),
      IsCbBound 3 (φ N b) (Gd.Cj 3 * (mN N : ℝ) ^ 6) :=
    fun N => (gaussianHeadlineFamily Gd N).hCb3
  let hCb1 : ∀ N : ℕ, ∀ b : Fin (l N),
      IsCbOneBound (φ N b) (2 * (Gd.Cj 1 * (mN N : ℝ) ^ 4)) :=
    fun N => (gaussianHeadlineFamily Gd N).hCb1
  have hml : ∀ᶠ N : ℕ in atTop, (l N : ℝ) ≤ Gd.C6 * (mN N : ℝ) ^ 6 :=
    Filter.Eventually.of_forall fun N => (gaussianHeadlineFamily Gd N).hl
  let tStar : ℝ := min T Gd.tStar
  have htStar_pos : 0 < tStar := lt_min hbase.hT Gd.htStar
  have htStar_le_T : tStar ≤ T := min_le_left _ _
  have htStar_le_Gd : tStar ≤ Gd.tStar := min_le_right _ _
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_uniform_bound_gauss D hbase.hT
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_norm_bound_gauss D hbase.hT
  let MB : ℝ := MT * MU * tStar * (MU + 1)
  have hMB0 : 0 ≤ MB := by
    dsimp [MB]; have := Gd.hc; positivity
  let ρf : ℕ → ℝ := fun N => (N : ℝ) ^ (-(1 / 25 : ℝ))
  let Yf : ℕ → ℝ := fun N => (N : ℝ) ^ (1 / 50 : ℝ)
  let S0 : ℝ := Gd.c * L / 4000
  have hS0pos : 0 < S0 := by
    have := Gd.hc; dsimp [S0]; positivity
  -- eventual facts
  have hK0pos : 0 < L / 2 := by linarith
  have hMfacts := eventually_gaussianHeadlineM_facts Gd.m0
  have hSmallArith := eventually_smallTime_arith_headline (K0 := L / 2) hK0pos
  have hSmallTube := eventually_smallTubeStart_gaussianHeadlineM_le
    (K := L / 2) (c := 1) (by positivity) one_pos
  have hτT : ∀ᶠ N : ℕ in atTop, tSeq N ≤ T := by
    have h := htend.eventually (Iic_mem_nhds hbase.hT)
    simpa using h
  have hτGd : ∀ᶠ N : ℕ in atTop, tSeq N ≤ Gd.tStar := by
    have h := htend.eventually (Iic_mem_nhds Gd.htStar)
    simpa using h
  have hτStar : ∀ᶠ N : ℕ in atTop, tSeq N ≤ tStar := by
    have h := htend.eventually (Iic_mem_nhds htStar_pos)
    filter_upwards [h] with N hN
    exact hN
  have hA2pos8 : 0 < 8 * A ^ 2 := by positivity
  have hCloseScaled := eventually_close_MB_rho_Y_gen (MB / (8 * A ^ 2))
  let δ0 : ℝ := 1 / 6 - 2 * (1 / 1000 : ℝ) / 3 - 1 / 50 - 1 / 25
  have hδ0pos : 0 < δ0 := by dsimp [δ0]; norm_num
  have hAllEv : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ Gd.m0 ≤ mN N ∧
        Real.log (N : ℝ) / 1000 ≤ Real.log (mN N : ℝ) ∧
        (mN N : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) ∧
        0 < Real.log (N : ℝ) ∧
        (L / 2) / Real.log (N : ℝ) ≤ tSeq N ∧
        (∀ t : ℝ, (L / 2) / Real.log (N : ℝ) ≤ t → 0 < t →
          ((mN N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ))) ∧
        smallTubeStart (mN N) ≤ (L / 2) / Real.log (N : ℝ) ∧
        smallTubeStart (mN N) ≤ tSeq N ∧
        tSeq N ≤ T ∧ tSeq N ≤ Gd.tStar ∧ tSeq N ≤ tStar ∧
        MB * ρf N * (2 * Yf N + ρf N) < 8 * A ^ 2 := by
    filter_upwards [hMfacts, hSmallArith, hSmallTube, hLt, hτT, hτGd, hτStar,
      hCloseScaled] with N h1 h2 h3 h4 h5 h6 h7 h8
    have hNpos : 0 < (N : ℝ) := by
      have hN2 : 2 ≤ N := h1.1
      exact_mod_cast (show 0 < N by omega)
    have hlogpos : 0 < Real.log (N : ℝ) := h2.1
    have htge : (L / 2) / Real.log (N : ℝ) ≤ tSeq N := by
      rw [div_le_iff₀ hlogpos]
      simpa [mul_comm] using h4
    have hstart : smallTubeStart (mN N) ≤ tSeq N := by
      exact le_trans (by simpa [mN] using h3) htge
    have hclose' : MB * ρf N * (2 * Yf N + ρf N) < 8 * A ^ 2 := by
      have hEq : (MB / (8 * A ^ 2)) * ρf N * (2 * Yf N + ρf N) =
          (MB * ρf N * (2 * Yf N + ρf N)) / (8 * A ^ 2) := by ring
      rw [hEq] at h8
      have hlt := (div_lt_iff₀ hA2pos8).mp h8
      have : (1 / 3 : ℝ) * (8 * A ^ 2) < 8 * A ^ 2 := by nlinarith [hA2pos8]
      linarith
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, htge,
      by simpa [mN] using h2.2, by simpa [mN] using h3, hstart, h5, h6, h7, hclose'⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hAllEv
  -- tube lower bound
  have hS0le : ∀ᶠ N : ℕ in atTop, Gd.c * L / 2000 ≤ genLimS D Gd tSeq N := by
    filter_upwards [hAllEv] with N hN
    rcases hN with ⟨hN2, hm0, hlogm, hmMax, hlogpos, htge, hsmallTime,
      hsmallTube, hstart, hτT, hτGd, hτStar, hclose⟩
    have hlow := (gaussianHeadlineFamily Gd N).hlow hm0
      TubeOperatorChoice.covariance (tSeq N) hstart hτGd
    have hlow' : Gd.c * tSeq N * Real.log (mN N : ℝ) ≤
        gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (tSeq N)
          (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ) := by
      rw [gaussPLMatrixEnergy_tubeCovMatrix (D := D) (τ := tSeq N)
        (φ := (gaussianHeadlineFamily Gd N).φ)
        (hφ := (gaussianHeadlineFamily Gd N).hφ)]
      simpa [mN] using hlow
    have h1 : tSeq N * (Real.log (N : ℝ) / 1000) ≤ tSeq N * Real.log (mN N : ℝ) :=
      mul_le_mul_of_nonneg_left hlogm (le_of_lt (htpos N))
    have hge := (div_le_iff₀ hlogpos).mp htge
    have h2 : L / 2000 ≤ tSeq N * (Real.log (N : ℝ) / 1000) := by
      have hdiv := div_le_div_of_nonneg_right hge (by norm_num : (0 : ℝ) ≤ 1000)
      have hEq : ((L / 2) / Real.log (N : ℝ)) * Real.log (N : ℝ) / 1000 =
          L / 2000 := by field_simp [hlogpos.ne']; ring
      have hge' : L / 2000 ≤ (tSeq N * Real.log (N : ℝ)) / 1000 := by
        have hEq2 : (L / 2) / 1000 = L / 2000 := by ring
        rw [← hEq2]
        exact hdiv
      calc L / 2000 ≤ (tSeq N * Real.log (N : ℝ)) / 1000 := hge'
        _ = tSeq N * (Real.log (N : ℝ) / 1000) := by ring
    have h3 : Gd.c * L / 2000 ≤ Gd.c * tSeq N * Real.log (mN N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left (le_trans h2 (le_trans h1 (by
        exact le_rfl))) Gd.hc.le
      -- hm : Gd.c*(L/2000) ≤ Gd.c*(tSeq*logm)
      have hEq : Gd.c * (L / 2000) = Gd.c * L / 2000 := by ring
      have hEq2 : Gd.c * (tSeq N * Real.log (mN N : ℝ)) =
          Gd.c * tSeq N * Real.log (mN N : ℝ) := by ring
      rwa [hEq, hEq2] at hm
    have hS_lower : Gd.c * L / 2000 ≤ gaussPLMatrixEnergy
        (gaussPLTubeCovMatrix D (tSeq N) (gaussianHeadlineFamily Gd N).φ
          (gaussianHeadlineFamily Gd N).hφ) := by
      refine le_trans h3 ?_
      simpa [mul_assoc] using hlow'
    have hEqS : genLimS D Gd tSeq N = gaussPLMatrixEnergy
        (gaussPLTubeCovMatrix D (tSeq N) (gaussianHeadlineFamily Gd N).φ
          (gaussianHeadlineFamily Gd N).hφ) := rfl
    rw [hEqS]
    exact hS_lower
  -- CLT hypotheses
  have hτ_event : ∀ᶠ N : ℕ in atTop, 0 < tSeq N ∧ tSeq N ≤ T := by
    filter_upwards [hAllEv] with N hN
    rcases hN with ⟨hN2, hm0, hlogm, hmMax, hlogpos, htge, hsmallTime,
      hsmallTube, hstart, hτT', hτGd', hτStar', hclose'⟩
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    exact ⟨htpos N, hτT'⟩
  have hm_event : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) ≤ (mN N : ℝ) ∧ (mN N : ℝ) ≤ 2 * ((N : ℝ) ^ (1 / 500 : ℝ)) := by
    filter_upwards [hAllEv, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    rcases hN with ⟨hN2, hm0, hlogm, hmMax, hlogpos, htge, hsmallTime,
      hsmallTube, hstart, hτT', hτGd', hτStar', hclose'⟩
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h2 : (2 : ℝ) ≤ (mN N : ℝ) := by
      exact_mod_cast le_trans Gd.hm0 hm0
    have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := by
      have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have := Real.rpow_le_rpow zero_le_one hNge (by norm_num : (0 : ℝ) ≤ 1 / 500)
      simpa using this
    have hle : (mN N : ℝ) ≤ 2 * ((N : ℝ) ^ (1 / 500 : ℝ)) := by
      nlinarith [hmMax, hpow1]
    exact ⟨by linarith, hle⟩
  -- CLT limits
  have hS0le' : ∀ᶠ N : ℕ in atTop, S0 ≤ genLimS D Gd tSeq N := by
    have hS0small : S0 ≤ Gd.c * L / 2000 := by
      dsimp [S0]
      have hc := Gd.hc
      nlinarith [hL]
    filter_upwards [hS0le] with N hN
    exact le_trans hS0small hN
  have hCLTX := PathLossMixture.gaussianQuadraticCLTX_general (D := D) hbase.hT
    (m := mN) (C3 := Gd.Cj 3) (C6 := Gd.C6) (le_of_lt (Gd.hCj 3))
    (le_of_lt Gd.hC6) tSeq l φ hφ horth hCb hml hτ_event htend hm_event
    S0 hS0pos hS0le' x
  -- limit of `Q(D_X)`
  have hDX_lim : Tendsto (fun N : ℕ =>
      (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
        (genLimDX D Gd tSeq x N))
      atTop (𝓝 (standardNormalCDF (-x))) := by
    have hXsets : ∀ᶠ N : ℕ in atTop,
        (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
            (genLimDX D Gd tSeq x N) =
          1 - (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
            {Z : Config N |
              gaussPLQuadraticForm (genLimB D Gd tSeq N)
                  (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z) /
                Real.sqrt (2 * genLimS D Gd tSeq N) ≤ x} := by
      filter_upwards [hAllEv, hS0le] with N hN hSlow
      rcases hN with ⟨hN2, hm0, hlogm, hmMax, hlogpos, htge, hsmallTime,
        hsmallTube, hstart, hτT', hτGd', hτStar', hclose'⟩
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hSpos : 0 < genLimS D Gd tSeq N := by
        have hSn0 : 0 < Gd.c * L / 2000 := by have := Gd.hc; positivity
        linarith
      have hsqrtpos : 0 < Real.sqrt (2 * genLimS D Gd tSeq N) :=
        Real.sqrt_pos.mpr (by linarith)
      have hτprof : tSeq N ∈ profileTimeInterval T :=
        ⟨le_of_lt (htpos N), by linarith [hτT', hbase.hT]⟩
      have hXmeas : Measurable (fun Z : Config N => gaussPLVectorX D.Φ (tSeq N)
          (gaussianHeadlineFamily Gd N).φ Z) :=
        measurable_gaussPLVectorX_any D hτprof N
          (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ
      have hPXmeas : Measurable (fun Z : Config N =>
          gaussPLQuadraticForm (genLimB D Gd tSeq N)
            (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z)) :=
        measurable_gaussPLQuadraticForm (genLimB D Gd tSeq N) hXmeas
      have hX_meas_set : MeasurableSet {Z : Config N |
          gaussPLQuadraticForm (genLimB D Gd tSeq N)
              (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z) /
            Real.sqrt (2 * genLimS D Gd tSeq N) ≤ x} :=
        measurableSet_le (hPXmeas.div measurable_const) measurable_const
      haveI hprobQ : IsProbabilityMeasure
          (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)) :=
        isProbabilityMeasure_referenceLaw_gaussian_of_pathLossProfile hbase hτprof N
      have hseteq : genLimDX D Gd tSeq x N =
          ({Z : Config N |
            gaussPLQuadraticForm (genLimB D Gd tSeq N)
                (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z) /
              Real.sqrt (2 * genLimS D Gd tSeq N) ≤ x} : Set (Config N))ᶜ := by
        ext Z
        simp only [genLimDX, Set.mem_setOf_eq, Set.mem_compl_iff, not_le, gt_iff_lt]
        rw [lt_div_iff₀ hsqrtpos]
      rw [hseteq]
      exact probReal_compl_eq_one_sub hX_meas_set
    have hlim1 : Tendsto (fun N : ℕ =>
        1 - (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
          {Z : Config N |
            gaussPLQuadraticForm (genLimB D Gd tSeq N)
                (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z) /
              Real.sqrt (2 * genLimS D Gd tSeq N) ≤ x}) atTop
        (𝓝 (1 - standardNormalCDF x)) :=
      tendsto_const_nhds.sub hCLTX
    have hfinal := hlim1.congr' (hXsets.mono fun N h => h.symm)
    simpa [standardNormalCDF_neg_gen x] using hfinal
  exact hDX_lim

end

end RieszChaos
