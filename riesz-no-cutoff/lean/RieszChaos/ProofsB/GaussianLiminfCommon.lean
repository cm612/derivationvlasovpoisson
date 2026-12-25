module

public import RieszChaos.ProofsB.GaussianLiminfDefs

/-!
# Common finite-scale liminf analysis for the Gaussian path-loss theorem
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

set_option maxHeartbeats 700000 in
/-- Common `liminf` data at a finite scale `L > 0`: CLT limits at the fixed
thresholds `xp = A + u/(2A)` and `ym = A - u/(2A)`, together with a
vanishing bad-probability bound which transfers `E_Y` to `D_X` on the good
path event. -/
lemma gaussian_liminf_common
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D)
    (hback0 : GaussianBackwardTestAdjoint D.Φ D)
    {S : (N : ℕ) → ℝ → Config N → Config N}
    (hS : ∀ N : ℕ, IsRieszParticleFlow 2 (S N))
    {tSeq : ℕ → ℝ} (htpos : ∀ N : ℕ, 0 < tSeq N)
    (htend : Tendsto tSeq atTop (𝓝 0))
    {L : ℝ} (hL : 0 < L)
    (hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ))
    {u : ℝ} (hu : 0 ≤ u) :
    let A : ℝ := gaussLimThr Gd.c L
    let xp : ℝ := A + u / (2 * A)
    let ym : ℝ := A - u / (2 * A)
    ∃ bad : ℕ → ℝ, Tendsto bad atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ =>
        (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
          (gaussLimDX D Gd tSeq xp N))
        atTop (𝓝 (standardNormalCDF (-xp))) ∧
      Tendsto (fun N : ℕ =>
        (initialProductLaw (f 0) N).real
          (gaussLimEY D Gd tSeq ym N))
        atTop (𝓝 (standardNormalCDF ym)) ∧
      ∀ᶠ N : ℕ in atTop,
        (initialProductLaw (f 0) N).real
          (gaussLimEY D Gd tSeq ym N ∩ (gaussLimH (f := f) S tSeq N) ∩
            {Z0 : Config N | S N (tSeq N) Z0 ∉ gaussLimDX D Gd tSeq xp N}) ≤
          bad N := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  intro A xp ym
  let a : ℝ := gaussLimA Gd.c
  have hapos : 0 < a := by
    dsimp [a, gaussLimA]
    exact Real.sqrt_pos.mpr (by have := Gd.hc; positivity)
  have hApos : 0 < A := by
    dsimp [A, gaussLimThr]
    exact mul_pos hapos (Real.sqrt_pos.mpr hL)
  have hA2 : A ^ 2 = Gd.c * L / 64000 := by
    dsimp [A, gaussLimThr, gaussLimA]
    rw [mul_pow, Real.sq_sqrt (by have := Gd.hc; positivity : 0 ≤ Gd.c / 64000),
      Real.sq_sqrt hL.le]
    ring
  have hxym : xp + ym = 2 * A := by
    dsimp [xp, ym]
    field_simp [hApos.ne']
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
  let Cb0 : ℝ := Classical.choose hback0
  have hCb0spec := Classical.choose_spec hback0
  have hCb0pos : 0 < Cb0 := hCb0spec.1
  have hbackall := hCb0spec.2
  let CbPath : ℝ := 2 * Cb0 * Gd.Cj 1
  have hCbPathpos : 0 < CbPath := by
    have h1 : 0 < Gd.Cj 1 := Gd.hCj 1
    dsimp [CbPath]; positivity
  obtain ⟨Cpath, hCpath0, hCpath⟩ :=
    ProofsB.gaussianPathwiseComparison_pointwise_of_profile
      (T := T) (f := f) (Φ := D.Φ) hbase D.frame gaussianHeadlineM
      (Gd.Cj 3) (1 / 1000 : ℝ) CbPath Gd.C6 hCbPathpos
  let CY : ℝ := max (PathLossMixture.gaussPLYPolyConst Cb0 (Gd.Cj 3) Gd.C6) 0
  have hCY0 : 0 ≤ CY := le_max_right _ _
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
  have hCloseScaled := eventually_close_MB_rho_Y (MB / (8 * A ^ 2))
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
  have hS0le : ∀ᶠ N : ℕ in atTop, Gd.c * L / 2000 ≤ gaussLimS D Gd tSeq N := by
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
    have hEqS : gaussLimS D Gd tSeq N = gaussPLMatrixEnergy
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
  have hS0le' : ∀ᶠ N : ℕ in atTop, S0 ≤ gaussLimS D Gd tSeq N := by
    have hS0small : S0 ≤ Gd.c * L / 2000 := by
      dsimp [S0]
      have hc := Gd.hc
      nlinarith [hL]
    filter_upwards [hS0le] with N hN
    exact le_trans hS0small hN
  have hCLTX := PathLossMixture.gaussianQuadraticCLTX_general (D := D) hbase.hT
    (m := mN) (C3 := Gd.Cj 3) (C6 := Gd.C6) (le_of_lt (Gd.hCj 3))
    (le_of_lt Gd.hC6) tSeq l φ hφ horth hCb hml hτ_event htend hm_event
    S0 hS0pos hS0le' xp
  have hCLTY := PathLossMixture.gaussianQuadraticCLTY_general (D := D) hbase.hT
    (Φ := D.Φ) (hback := hback0) (m := mN) (C3 := Gd.Cj 3) (C6 := Gd.C6)
    (le_of_lt (Gd.hCj 3)) (le_of_lt Gd.hC6) tSeq l φ hφ horth hCb hml
    hτ_event htend hm_event S0 hS0pos hS0le' (-ym)
  -- limit of `Q(D_X)`
  have hDX_lim : Tendsto (fun N : ℕ =>
      (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
        (gaussLimDX D Gd tSeq xp N))
      atTop (𝓝 (standardNormalCDF (-xp))) := by
    have hXsets : ∀ᶠ N : ℕ in atTop,
        (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
            (gaussLimDX D Gd tSeq xp N) =
          1 - (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
            {Z : Config N |
              gaussPLQuadraticForm (gaussLimB D Gd tSeq N)
                  (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z) /
                Real.sqrt (2 * gaussLimS D Gd tSeq N) ≤ xp} := by
      filter_upwards [hAllEv, hS0le] with N hN hSlow
      rcases hN with ⟨hN2, hm0, hlogm, hmMax, hlogpos, htge, hsmallTime,
        hsmallTube, hstart, hτT', hτGd', hτStar', hclose'⟩
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hSpos : 0 < gaussLimS D Gd tSeq N := by
        have hSn0 : 0 < Gd.c * L / 2000 := by have := Gd.hc; positivity
        linarith
      have hsqrtpos : 0 < Real.sqrt (2 * gaussLimS D Gd tSeq N) :=
        Real.sqrt_pos.mpr (by linarith)
      have hτprof : tSeq N ∈ profileTimeInterval T :=
        ⟨le_of_lt (htpos N), by linarith [hτT', hbase.hT]⟩
      have hXmeas : Measurable (fun Z : Config N => gaussPLVectorX D.Φ (tSeq N)
          (gaussianHeadlineFamily Gd N).φ Z) :=
        measurable_gaussPLVectorX_any D hτprof N
          (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ
      have hPXmeas : Measurable (fun Z : Config N =>
          gaussPLQuadraticForm (gaussLimB D Gd tSeq N)
            (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z)) :=
        measurable_gaussPLQuadraticForm (gaussLimB D Gd tSeq N) hXmeas
      have hX_meas_set : MeasurableSet {Z : Config N |
          gaussPLQuadraticForm (gaussLimB D Gd tSeq N)
              (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z) /
            Real.sqrt (2 * gaussLimS D Gd tSeq N) ≤ xp} :=
        measurableSet_le (hPXmeas.div measurable_const) measurable_const
      haveI hprobQ : IsProbabilityMeasure
          (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)) :=
        isProbabilityMeasure_referenceLaw_gaussian_of_pathLossProfile hbase hτprof N
      have hseteq : gaussLimDX D Gd tSeq xp N =
          ({Z : Config N |
            gaussPLQuadraticForm (gaussLimB D Gd tSeq N)
                (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z) /
              Real.sqrt (2 * gaussLimS D Gd tSeq N) ≤ xp} : Set (Config N))ᶜ := by
        ext Z
        simp only [gaussLimDX, Set.mem_setOf_eq, Set.mem_compl_iff, not_le, gt_iff_lt]
        rw [lt_div_iff₀ hsqrtpos]
      rw [hseteq]
      exact probReal_compl_eq_one_sub hX_meas_set
    have hlim1 : Tendsto (fun N : ℕ =>
        1 - (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
          {Z : Config N |
            gaussPLQuadraticForm (gaussLimB D Gd tSeq N)
                (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z) /
              Real.sqrt (2 * gaussLimS D Gd tSeq N) ≤ xp}) atTop
        (𝓝 (1 - standardNormalCDF xp)) :=
      tendsto_const_nhds.sub hCLTX
    have hfinal := hlim1.congr' (hXsets.mono fun N h => h.symm)
    simpa [standardNormalCDF_neg xp] using hfinal
  -- limit of `G0(E_Y)`
  have hEY_lim : Tendsto (fun N : ℕ =>
      (initialProductLaw (f 0) N).real (gaussLimEY D Gd tSeq ym N))
      atTop (𝓝 (standardNormalCDF ym)) := by
    have hYsets : ∀ᶠ N : ℕ in atTop,
        (initialProductLaw (f 0) N).real (gaussLimEY D Gd tSeq ym N) =
          1 - (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              (gaussPLQuadraticForm (gaussLimB D Gd tSeq N)
                    (gaussPLVectorY D (tSeq N) (gaussianHeadlineFamily Gd N).φ
                      (gaussianHeadlineFamily Gd N).hφ Z0) -
                  gaussLimS D Gd tSeq N) /
                Real.sqrt (2 * gaussLimS D Gd tSeq N) ≤ -ym} := by
      filter_upwards [hAllEv, hS0le] with N hN hSlow
      rcases hN with ⟨hN2, hm0, hlogm, hmMax, hlogpos, htge, hsmallTime,
        hsmallTube, hstart, hτT', hτGd', hτStar', hclose'⟩
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hYmeas : Measurable (fun Z0 : Config N => gaussPLVectorY D (tSeq N)
          (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ Z0) :=
        measurable_gaussPLVectorY_any D N (gaussianHeadlineFamily Gd N).φ
          (gaussianHeadlineFamily Gd N).hφ
      have hPYmeas : Measurable (fun Z0 : Config N =>
          gaussPLQuadraticForm (gaussLimB D Gd tSeq N)
            (gaussPLVectorY D (tSeq N) (gaussianHeadlineFamily Gd N).φ
              (gaussianHeadlineFamily Gd N).hφ Z0)) :=
        measurable_gaussPLQuadraticForm (gaussLimB D Gd tSeq N) hYmeas
      have hY_meas_set : MeasurableSet {Z0 : Config N |
          (gaussPLQuadraticForm (gaussLimB D Gd tSeq N)
                (gaussPLVectorY D (tSeq N) (gaussianHeadlineFamily Gd N).φ
                  (gaussianHeadlineFamily Gd N).hφ Z0) -
              gaussLimS D Gd tSeq N) /
            Real.sqrt (2 * gaussLimS D Gd tSeq N) ≤ -ym} :=
        measurableSet_le ((hPYmeas.sub measurable_const).div measurable_const)
          measurable_const
      haveI hprob0 : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
        isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
      have hseteq : gaussLimEY D Gd tSeq ym N =
          ({Z0 : Config N |
            (gaussPLQuadraticForm (gaussLimB D Gd tSeq N)
                  (gaussPLVectorY D (tSeq N) (gaussianHeadlineFamily Gd N).φ
                    (gaussianHeadlineFamily Gd N).hφ Z0) -
                gaussLimS D Gd tSeq N) /
              Real.sqrt (2 * gaussLimS D Gd tSeq N) ≤ -ym} : Set (Config N))ᶜ := by
        ext Z0
        simp only [gaussLimEY, Set.mem_setOf_eq, Set.mem_compl_iff, not_le, gt_iff_lt]
      rw [hseteq]
      exact probReal_compl_eq_one_sub hY_meas_set
    have hlim1 : Tendsto (fun N : ℕ =>
        1 - (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            (gaussPLQuadraticForm (gaussLimB D Gd tSeq N)
                  (gaussPLVectorY D (tSeq N) (gaussianHeadlineFamily Gd N).φ
                    (gaussianHeadlineFamily Gd N).hφ Z0) -
                gaussLimS D Gd tSeq N) /
              Real.sqrt (2 * gaussLimS D Gd tSeq N) ≤ -ym}) atTop
        (𝓝 (1 - standardNormalCDF (-ym))) :=
      tendsto_const_nhds.sub hCLTY
    have hfinal := hlim1.congr' (hYsets.mono fun N h => h.symm)
    have hPhi : 1 - standardNormalCDF (-ym) = standardNormalCDF ym := by
      rw [standardNormalCDF_neg ym]
      ring
    simpa [hPhi] using hfinal
  -- bad sequences
  let badSumBound : ℕ → ℝ := fun N =>
    (Cpath * tSeq N * (mN N : ℝ) ^ 10 *
        (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) / (ρf N)
  let badYBound : ℕ → ℝ := fun N =>
    CY * (mN N : ℝ) ^ 18 / (Yf N) ^ 2
  let bad : ℕ → ℝ := fun N => badSumBound N + badYBound N
  have hbadSum_dom : ∀ᶠ N : ℕ in atTop,
      badSumBound N ≤
        Cpath * tStar * ((Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (-δ0)) := by
    filter_upwards [hAllEv, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    rcases hN with ⟨hN2, hm0, hlogm, hmMax, hlogpos, htge, hsmallTime,
      hsmallTube, hstart, hτT', hτGd', hτStar', hclose'⟩
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hm10_le : (mN N : ℝ) ^ 10 ≤ (N : ℝ) ^ (1 / 50 : ℝ) := by
      have hbase_nn : 0 ≤ (mN N : ℝ) := Nat.cast_nonneg _
      have hpow := pow_le_pow_left₀ hbase_nn (by simpa [mN] using hmMax) 10
      have hEq : (((N : ℝ) ^ (1 / 500 : ℝ)) ^ 10) = (N : ℝ) ^ (1 / 50 : ℝ) := by
        calc ((N : ℝ) ^ (1 / 500 : ℝ)) ^ 10
            = ((N : ℝ) ^ (1 / 500 : ℝ)) ^ (10 : ℝ) := (Real.rpow_natCast _ 10).symm
          _ = (N : ℝ) ^ ((1 / 500 : ℝ) * 10) := by rw [Real.rpow_mul hNpos.le]
          _ = (N : ℝ) ^ (1 / 50 : ℝ) := by norm_num
      have hEq' : ((N : ℝ) ^ (500⁻¹ : ℝ)) ^ 10 = (N : ℝ) ^ (1 / 50 : ℝ) := by
        simpa [one_div] using hEq
      exact hpow.trans (le_of_eq hEq')
    have hρinv : (ρf N)⁻¹ = (N : ℝ) ^ (1 / 25 : ℝ) := by
      dsimp [ρf]
      rw [Real.rpow_neg hNpos.le (1 / 25 : ℝ), inv_inv]
    have hdiv_eq : badSumBound N =
        Cpath * (tSeq N * (mN N : ℝ) ^ 10 *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 25 : ℝ)) := by
      dsimp [badSumBound]
      rw [div_eq_mul_inv, hρinv]
      ring
    have hpow_combine :
        (N : ℝ) ^ (1 / 50 : ℝ) *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (N : ℝ) ^ (1 / 25 : ℝ) =
          (N : ℝ) ^ (-δ0) := by
      calc (N : ℝ) ^ (1 / 50 : ℝ) *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (N : ℝ) ^ (1 / 25 : ℝ)
          = (N : ℝ) ^ ((1 / 50 : ℝ) +
              (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3)) *
              (N : ℝ) ^ (1 / 25 : ℝ) := by rw [← Real.rpow_add hNpos]
        _ = (N : ℝ) ^ (((1 / 50 : ℝ) +
              (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3)) + 1 / 25) := by
              rw [← Real.rpow_add hNpos]
        _ = (N : ℝ) ^ (-δ0) := by
              congr 1; dsimp [δ0]; norm_num
    rw [hdiv_eq]
    have hlog23_nn : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg hlogpos.le _
    have hexp_nn : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) :=
      Real.rpow_nonneg hNpos.le _
    have hN25_nn : 0 ≤ (N : ℝ) ^ (1 / 25 : ℝ) := Real.rpow_nonneg hNpos.le _
    have hmul1 : tSeq N * (mN N : ℝ) ^ 10 ≤ tStar * (N : ℝ) ^ (1 / 50 : ℝ) :=
      mul_le_mul hτStar' hm10_le (pow_nonneg (Nat.cast_nonneg _) 10) htStar_pos.le
    have hstep :
        tSeq N * (mN N : ℝ) ^ 10 *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 25 : ℝ) ≤
          tStar * (N : ℝ) ^ (1 / 50 : ℝ) *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 25 : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hN25_nn
      refine mul_le_mul_of_nonneg_right ?_ hlog23_nn
      exact mul_le_mul_of_nonneg_right hmul1 hexp_nn
    have hCstep := mul_le_mul_of_nonneg_left hstep hCpath0
    have hright_eq :
        Cpath * (tStar * (N : ℝ) ^ (1 / 50 : ℝ) *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 25 : ℝ)) =
          Cpath * tStar * ((Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (-δ0)) := by
      calc Cpath * (tStar * (N : ℝ) ^ (1 / 50 : ℝ) *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 25 : ℝ))
          = Cpath * (tStar * ((Real.log (N : ℝ)) ^ (2 / 3 : ℝ) *
              ((N : ℝ) ^ (1 / 50 : ℝ) *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
                (N : ℝ) ^ (1 / 25 : ℝ)))) := by ring
        _ = Cpath * tStar * ((Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (-δ0)) := by
            rw [hpow_combine]
            ring
    exact hCstep.trans_eq hright_eq
  have hbadSum_lim : Tendsto badSumBound atTop (𝓝 0) := by
    have hupper : Tendsto (fun N : ℕ =>
        Cpath * tStar * ((Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (-δ0)))
        atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_mul_log23 hδ0pos).const_mul (Cpath * tStar)
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ hbadSum_dom
    filter_upwards [hAllEv] with N hN
    rcases hN with ⟨hN2, hm0, hlogm, hmMax, hlogpos, htge, hsmallTime,
      hsmallTube, hstart, hτT', hτGd', hτStar', hclose'⟩
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hm_nonneg : 0 ≤ (mN N : ℝ) := Nat.cast_nonneg _
    dsimp [badSumBound]
    have hρpos : 0 < ρf N := Real.rpow_pos_of_pos hNpos _
    have hlog23_nn : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg hlogpos.le _
    have hexp_nn : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) :=
      Real.rpow_nonneg hNpos.le _
    have hA : 0 ≤ Cpath * tSeq N := mul_nonneg hCpath0 (le_of_lt (htpos N))
    have hB : 0 ≤ Cpath * tSeq N * (mN N : ℝ) ^ 10 :=
      mul_nonneg hA (pow_nonneg hm_nonneg 10)
    have hC : 0 ≤ Cpath * tSeq N * (mN N : ℝ) ^ 10 *
        (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) :=
      mul_nonneg hB hexp_nn
    have hD : 0 ≤ Cpath * tSeq N * (mN N : ℝ) ^ 10 *
        (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
      mul_nonneg hC hlog23_nn
    exact div_nonneg hD hρpos.le
  have hbadY_dom : ∀ᶠ N : ℕ in atTop,
      badYBound N ≤ CY * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
    filter_upwards [hAllEv, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    rcases hN with ⟨hN2, hm0, hlogm, hmMax, hlogpos, htge, hsmallTime,
      hsmallTube, hstart, hτT', hτGd', hτStar', hclose'⟩
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hm18_le : (mN N : ℝ) ^ 18 ≤ (N : ℝ) ^ (9 / 250 : ℝ) := by
      have hbase_nn : 0 ≤ (mN N : ℝ) := Nat.cast_nonneg _
      have hpow := pow_le_pow_left₀ hbase_nn (by simpa [mN] using hmMax) 18
      have hEq : (((N : ℝ) ^ (1 / 500 : ℝ)) ^ 18) = (N : ℝ) ^ (9 / 250 : ℝ) := by
        calc ((N : ℝ) ^ (1 / 500 : ℝ)) ^ 18
            = ((N : ℝ) ^ (1 / 500 : ℝ)) ^ (18 : ℝ) := (Real.rpow_natCast _ 18).symm
          _ = (N : ℝ) ^ ((1 / 500 : ℝ) * 18) := by rw [Real.rpow_mul hNpos.le]
          _ = (N : ℝ) ^ (9 / 250 : ℝ) := by norm_num
      have hEq' : ((N : ℝ) ^ (500⁻¹ : ℝ)) ^ 18 = (N : ℝ) ^ (9 / 250 : ℝ) := by
        simpa [one_div] using hEq
      exact hpow.trans (le_of_eq hEq')
    have hYf_sq : (Yf N) ^ 2 = (N : ℝ) ^ (1 / 25 : ℝ) := by
      dsimp [Yf]
      calc ((N : ℝ) ^ (1 / 50 : ℝ)) ^ 2
          = ((N : ℝ) ^ (1 / 50 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ = (N : ℝ) ^ ((1 / 50 : ℝ) * 2) := by rw [Real.rpow_mul hNpos.le]
        _ = (N : ℝ) ^ (1 / 25 : ℝ) := by norm_num
    have hdiv_eq : badYBound N = CY * ((mN N : ℝ) ^ 18 * (N : ℝ) ^ (-(1 / 25 : ℝ))) := by
      dsimp [badYBound]
      rw [hYf_sq, div_eq_mul_inv]
      rw [Real.rpow_neg hNpos.le (1 / 25 : ℝ)]
      ring
    rw [hdiv_eq]
    have hprod_le : (mN N : ℝ) ^ 18 * (N : ℝ) ^ (-(1 / 25 : ℝ)) ≤
        (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
      calc (mN N : ℝ) ^ 18 * (N : ℝ) ^ (-(1 / 25 : ℝ))
          ≤ (N : ℝ) ^ (9 / 250 : ℝ) * (N : ℝ) ^ (-(1 / 25 : ℝ)) :=
            mul_le_mul_of_nonneg_right hm18_le (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
            rw [← Real.rpow_add hNpos]
            congr 1; norm_num
    exact mul_le_mul_of_nonneg_left hprod_le hCY0
  have hbadY_lim : Tendsto badYBound atTop (𝓝 0) := by
    have hup : Tendsto (fun N : ℕ => CY * (N : ℝ) ^ (-(1 / 250 : ℝ))) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ => x ^ (-(1 / 250 : ℝ))) atTop (𝓝 0) := by
        simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 250)
      have hcomp := h.comp tendsto_natCast_atTop_atTop
      simpa using hcomp.const_mul CY
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ hbadY_dom
    filter_upwards [hAllEv] with N hN
    rcases hN with ⟨hN2, hm0, hlogm, hmMax, hlogpos, htge, hsmallTime,
      hsmallTube, hstart, hτT', hτGd', hτStar', hclose'⟩
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    dsimp [badYBound]
    have hYfpos : 0 < Yf N := Real.rpow_pos_of_pos hNpos _
    have hm_nonneg : 0 ≤ (mN N : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (mul_nonneg hCY0 (pow_nonneg hm_nonneg 18)) (sq_nonneg _)
  have hbad_lim : Tendsto bad atTop (𝓝 0) := by
    simpa [bad] using hbadSum_lim.add hbadY_lim
  refine ⟨bad, hbad_lim, hDX_lim, hEY_lim, ?_⟩
  have hTransfer : ∀ᶠ N : ℕ in atTop,
      (initialProductLaw (f 0) N).real
        (gaussLimEY D Gd tSeq ym N ∩ gaussLimH (f := f) S tSeq N ∩
          {Z0 : Config N | S N (tSeq N) Z0 ∉ gaussLimDX D Gd tSeq xp N}) ≤
        bad N := by
    filter_upwards [hAllEv, hS0le, eventually_ge_atTop (1 : ℕ)] with N hN hSlow hN1
    rcases hN with ⟨hN2, hm0, hlogm, hmMax, hlogpos, htge, hsmallTime,
      hsmallTube, hstart, hτT', hτGd', hτStar', hclose'⟩
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    let μ0 : Measure (Config N) := initialProductLaw (f 0) N
    haveI hprob0 : IsProbabilityMeasure μ0 :=
      isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
    let Bn : Matrix (Fin (l N)) (Fin (l N)) ℝ := gaussLimB D Gd tSeq N
    let Sn : ℝ := gaussLimS D Gd tSeq N
    have hτprof : tSeq N ∈ profileTimeInterval T :=
      ⟨le_of_lt (htpos N), by linarith [hτT', hbase.hT]⟩
    have hm1nat : 1 ≤ gaussianHeadlineM N := by
      have := gaussianHeadlineM_ge_two N
      omega
    have hm1real : (1 : ℝ) ≤ (mN N : ℝ) := by
      have h2 : (2 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
        exact_mod_cast gaussianHeadlineM_ge_two N
      dsimp [mN]
      linarith
    have hC3nn : 0 ≤ Gd.Cj 3 := le_of_lt (Gd.hCj 3)
    have hC6nn : 0 ≤ Gd.C6 := le_of_lt Gd.hC6
    have hmlN : (l N : ℝ) ≤ Gd.C6 * (mN N : ℝ) ^ 6 :=
      (gaussianHeadlineFamily Gd N).hl
    -- chosen backward tests and the pathwise integral bound
    let Am : ℝ := 2 * (Gd.Cj 1 * (mN N : ℝ) ^ 4)
    have hCb1N : ∀ b : Fin (l N), IsCbOneBound (φ N b) Am := by
      intro b
      simpa [Am] using hCb1 N b
    have hsmoothN : ∀ b : Fin (l N), IsSmoothBounded (φ N b) := by
      intro b
      exact (hCb N b).isSmoothBounded (cbBound_nonneg (hCb N b))
    let atest : Fin (l N) → ℝ → Phase → ℝ :=
      fun b s => (Classical.choose (hbackall (φ N b) Am (hCb1N b)
        (hsmoothN b) (tSeq N) hτprof)) s
    have hbackatest : ∀ b : Fin (l N),
        IsBackwardTest 2 T f D.Φ (atest b) ∧
          atest b (tSeq N) = φ N b ∧
          ∀ s ∈ profileTimeInterval T,
            IsCbOneBound (atest b s) (CbPath * (mN N : ℝ) ^ 4) := by
      intro b
      have hspec := Classical.choose_spec (hbackall (φ N b) Am (hCb1N b)
        (hsmoothN b) (tSeq N) hτprof)
      refine ⟨?_, ?_, ?_⟩
      · simpa [atest] using hspec.1
      · simpa [atest] using hspec.2.1
      · intro s hs
        have hb := hspec.2.2.1 s hs
        have heqcoef : Classical.choose hback0 * Am =
            CbPath * (mN N : ℝ) ^ 4 := by
          dsimp [Am, CbPath, Cb0]
          ring
        have hfun : (Classical.choose (hbackall (φ N b) Am (hCb1N b)
            (hsmoothN b) (tSeq N) hτprof)) s = atest b s := rfl
        rw [hfun] at hb
        simpa [heqcoef] using hb
    have hpath_emp := hCpath (S := S) hS N hN2 (tSeq N) (htpos N) hτT'
      (tSeq N) (by linarith [htpos N]) le_rfl (l N)
      (gaussianHeadlineTestFamily Gd N) atest hbackatest
      (gaussianHeadlineFamily Gd N).hl hm1nat (hsmallTime (tSeq N) htge (htpos N))
    have hae_vec := jointChosenEmpiricalVector_ae_eq_gaussPLVectorY (T := T) (f := f)
      (l := l N) (N := N) hbase D (Cb := Cb0) hbackall (φ N) (hφ N)
      (A := Am) hCb1N hsmoothN hτprof
    have hae_sum : (fun Z0 : Config N =>
          ∑ b : Fin (l N),
            |gaussPLVectorX D.Φ (tSeq N) (φ N) (S N (tSeq N) Z0) b -
              empiricalField (fun z : Phase => atest b 0 z) Z0|)
        =ᵐ[μ0] fun Z0 : Config N =>
          ∑ b : Fin (l N),
            |gaussPLVectorX D.Φ (tSeq N) (φ N) (S N (tSeq N) Z0) b -
              gaussPLVectorY D (tSeq N) (φ N) (hφ N) Z0 b| := by
      filter_upwards [hae_vec] with Z0 hvec
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcoord := congrFun hvec b
      have hcoord' : empiricalField (fun z : Phase => atest b 0 z) Z0 =
          gaussPLVectorY D (tSeq N) (φ N) (hφ N) Z0 b := by
        dsimp [jointEmpiricalVector] at hcoord
        have hfun : (fun z : Phase =>
            chosenBackwardZero D hbackall (φ N b) Am (hCb1N b)
              (hsmoothN b) (tSeq N) z) =
            fun z : Phase => atest b 0 z := by
          funext z
          simp [chosenBackwardZero, hτprof, atest]
        rw [hfun] at hcoord
        exact hcoord
      rw [hcoord']
    have hPathIntY :
        (∫ Z0 : Config N,
          (if pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0 ≤
              (1 / 1000 : ℝ) * Real.log (N : ℝ)
            then ∑ b : Fin (l N),
              |gaussPLVectorX D.Φ (tSeq N) (φ N) (S N (tSeq N) Z0) b -
                gaussPLVectorY D (tSeq N) (φ N) (hφ N) Z0 b|
            else 0) ∂(initialProductLaw (f 0) N)) ≤
          Cpath * tSeq N * (mN N : ℝ) ^ 10 *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
      have hcongr_ae :
          (fun Z0 : Config N =>
            (if pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0 ≤
                (1 / 1000 : ℝ) * Real.log (N : ℝ)
              then ∑ b : Fin (l N),
                |gaussPLVectorX D.Φ (tSeq N) (φ N) (S N (tSeq N) Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|
              else 0))
          =ᵐ[μ0] fun Z0 : Config N =>
            (if pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0 ≤
                (1 / 1000 : ℝ) * Real.log (N : ℝ)
              then ∑ b : Fin (l N),
                |gaussPLVectorX D.Φ (tSeq N) (φ N) (S N (tSeq N) Z0) b -
                  gaussPLVectorY D (tSeq N) (φ N) (hφ N) Z0 b|
              else 0) := by
        filter_upwards [hae_sum] with Z0 hZ
        by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0 ≤
            (1 / 1000 : ℝ) * Real.log (N : ℝ) <;> simp [hH, hZ]
      have hEq := integral_congr_ae (μ := μ0) hcongr_ae
      have hEq' : (∫ Z0 : Config N,
            (if pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0 ≤
                (1 / 1000 : ℝ) * Real.log (N : ℝ)
              then ∑ b : Fin (l N),
                |gaussPLVectorX D.Φ (tSeq N) (φ N) (S N (tSeq N) Z0) b -
                  gaussPLVectorY D (tSeq N) (φ N) (hφ N) Z0 b|
              else 0) ∂(initialProductLaw (f 0) N)) =
          ∫ Z0 : Config N,
            (if pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0 ≤
                (1 / 1000 : ℝ) * Real.log (N : ℝ)
              then ∑ b : Fin (l N),
                |gaussPLVectorX D.Φ (tSeq N) (φ N) (S N (tSeq N) Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|
              else 0) ∂(initialProductLaw (f 0) N) := by
        simpa [μ0] using hEq.symm
      rw [hEq']
      simpa [μ0, mN, gaussianHeadlineTestFamily] using hpath_emp
    -- Markov bounds for the two bad events
    let Hset : Set (Config N) := gaussLimH (f := f) S tSeq N
    have hHmeas : MeasurableSet Hset := by
      have hle : MeasurableSet {Z0 : Config N |
          pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0 ≤
            (1 / 1000 : ℝ) * Real.log (N : ℝ)} :=
        measurableSet_le (measurable_pathVN_of_profile hbase continuous_const
          (fun _ => le_rfl) hN2 (hS N) hτT') measurable_const
      simpa [Hset, gaussLimH] using hle
    let AbsSumY : Config N → ℝ := fun Z0 =>
      ∑ b : Fin (l N),
        |gaussPLVectorX D.Φ (tSeq N) (φ N) (S N (tSeq N) Z0) b -
          gaussPLVectorY D (tSeq N) (φ N) (hφ N) Z0 b|
    let Gsum : Config N → ℝ := fun Z0 => if Z0 ∈ Hset then AbsSumY Z0 else 0
    have hAbs_int : Integrable AbsSumY μ0 := by
      have h := integrable_pathwiseAbsSum_gaussPL (T := T) (f := f) D hbase.hT
        (Φ := D.Φ) hback0 (S := S N) (hS N) (τ := tSeq N) hτprof
        (l := l N) (φ := φ N) (hφ := hφ N) (horth := horth N)
        (C3 := Gd.Cj 3) (C6 := Gd.C6) (m := (mN N : ℝ))
        hC3nn hC6nn hm1real (hCb N) hmlN hN1
      simpa [AbsSumY, μ0] using h
    have hGsum_int : Integrable Gsum μ0 := by
      have h := hAbs_int.indicator hHmeas
      have hfun : Gsum = Hset.indicator AbsSumY := by
        funext Z0
        by_cases hZ : Z0 ∈ Hset <;> simp [Gsum, Set.indicator, hZ]
      rw [hfun]
      exact h
    have hGsum_nonneg : ∀ Z0, 0 ≤ Gsum Z0 := by
      intro Z0
      dsimp [Gsum, AbsSumY]
      split_ifs
      · exact Finset.sum_nonneg fun b _ => abs_nonneg _
      · exact le_rfl
    have hρpos : 0 < ρf N := Real.rpow_pos_of_pos hNpos _
    have hmark_sum := markov_strict_le (μ := μ0) hGsum_nonneg hGsum_int hρpos
    have hBadSumBound : μ0.real {Z0 : Config N | ρf N < Gsum Z0} ≤ badSumBound N := by
      calc μ0.real {Z0 : Config N | ρf N < Gsum Z0}
          ≤ (∫ Z0 : Config N, Gsum Z0 ∂μ0) / (ρf N) := hmark_sum
        _ ≤ (Cpath * tSeq N * (mN N : ℝ) ^ 10 *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) / (ρf N) := by
            refine div_le_div_of_nonneg_right ?_ hρpos.le
            have h1 : (∫ Z0 : Config N, Gsum Z0 ∂μ0) =
                ∫ Z0 : Config N,
                  (if pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0 ≤
                      (1 / 1000 : ℝ) * Real.log (N : ℝ)
                    then ∑ b : Fin (l N),
                      |gaussPLVectorX D.Φ (tSeq N) (φ N) (S N (tSeq N) Z0) b -
                        gaussPLVectorY D (tSeq N) (φ N) (hφ N) Z0 b|
                    else 0) ∂(initialProductLaw (f 0) N) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun Z0 => ?_)
              simp [Gsum, Hset, AbsSumY, gaussLimH, μ0]
            rw [h1]
            exact hPathIntY
        _ = badSumBound N := by rfl
    -- Y norm bound
    let Yvec : Config N → EuclideanSpace ℝ (Fin (l N)) := fun Z0 =>
      WithLp.toLp 2 (gaussPLVectorY D (tSeq N) (φ N) (hφ N) Z0)
    obtain ⟨hIntSqY, hBoundSqY⟩ :=
      gaussPLVectorY_norm_sq_integrable_and_le D hbase.hT hback0 hτprof
        (φ N) (hφ N) (horth N) hC3nn hC6nn hm1real (hCb N) hmlN hN1
    have hYsq_nonneg : ∀ Z0, 0 ≤ ‖Yvec Z0‖ ^ 2 := fun Z0 => sq_nonneg _
    have hYbpos : 0 < Yf N := Real.rpow_pos_of_pos hNpos _
    have hmark_Y := markov_strict_le (μ := μ0) hYsq_nonneg
      (by simpa [Yvec, μ0] using hIntSqY) (ε := (Yf N) ^ 2) (sq_pos_of_pos hYbpos)
    have hIntSq_bound : (∫ Z0 : Config N, ‖Yvec Z0‖ ^ 2 ∂μ0) ≤
        CY * (mN N : ℝ) ^ 18 := by
      have h1 : (∫ Z0 : Config N, ‖Yvec Z0‖ ^ 2 ∂μ0) ≤
          PathLossMixture.gaussPLYPolyConst (Classical.choose hback0)
            (Gd.Cj 3) Gd.C6 * (mN N : ℝ) ^ 18 := by
        simpa [Yvec, μ0, mN] using hBoundSqY
      have hm_nonneg : 0 ≤ (mN N : ℝ) ^ 18 := pow_nonneg (Nat.cast_nonneg _) 18
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm_nonneg)
    let BadY : Set (Config N) := {Z0 : Config N | Yf N < ‖Yvec Z0‖}
    have hBadYBound : μ0.real BadY ≤ badYBound N := by
      have hsub : BadY ⊆ {Z0 : Config N | (Yf N) ^ 2 < ‖Yvec Z0‖ ^ 2} := by
        intro Z0 hZ0
        change Yf N < ‖Yvec Z0‖ at hZ0
        change (Yf N) ^ 2 < ‖Yvec Z0‖ ^ 2
        have hnormpos : 0 < ‖Yvec Z0‖ := lt_trans hYbpos hZ0
        calc (Yf N) ^ 2 = Yf N * Yf N := by ring
          _ < ‖Yvec Z0‖ * Yf N := mul_lt_mul_of_pos_right hZ0 hYbpos
          _ < ‖Yvec Z0‖ * ‖Yvec Z0‖ := mul_lt_mul_of_pos_left hZ0 hnormpos
          _ = ‖Yvec Z0‖ ^ 2 := by ring
      calc μ0.real BadY
          ≤ μ0.real {Z0 : Config N | (Yf N) ^ 2 < ‖Yvec Z0‖ ^ 2} :=
            measureReal_mono hsub
        _ ≤ (∫ Z0 : Config N, ‖Yvec Z0‖ ^ 2 ∂μ0) / (Yf N) ^ 2 := hmark_Y
        _ ≤ (CY * (mN N : ℝ) ^ 18) / (Yf N) ^ 2 :=
            div_le_div_of_nonneg_right hIntSq_bound (sq_nonneg _)
        _ = badYBound N := by rfl
    -- inclusion of the transfer exception into the two bad events
    have hsubset :
        gaussLimEY D Gd tSeq ym N ∩ gaussLimH (f := f) S tSeq N ∩
          {Z0 : Config N | S N (tSeq N) Z0 ∉ gaussLimDX D Gd tSeq xp N} ⊆
          {Z0 : Config N | ρf N < Gsum Z0} ∪ BadY := by
      intro Z0 hZ0
      rcases hZ0 with ⟨⟨hEY, hHmem⟩, hNotDX⟩
      by_cases hbad : Z0 ∈ {Z0 : Config N | ρf N < Gsum Z0} ∪ BadY
      · exact hbad
      · exfalso
        have hNotBad1 : ¬ ρf N < Gsum Z0 := fun h => hbad (Or.inl h)
        have hNotBad2 : ¬ Z0 ∈ BadY := fun h => hbad (Or.inr h)
        have hAbs_le : AbsSumY Z0 ≤ ρf N := by
          have hG : Gsum Z0 = AbsSumY Z0 := by
            dsimp [Gsum]
            rw [if_pos (by simpa [Hset, gaussLimH] using hHmem)]
          have hle : ¬ (ρf N < AbsSumY Z0) := by
            intro h; exact hNotBad1 (by simpa [← hG] using h)
          exact le_of_not_gt hle
        have hY_le : ‖Yvec Z0‖ ≤ Yf N := by
          have : ¬ Yf N < ‖Yvec Z0‖ := by simpa [BadY] using hNotBad2
          exact le_of_not_gt this
        have hSpos : 0 < Sn := by
          have hEq32 : 32 * A ^ 2 = Gd.c * L / 2000 := by
            rw [hA2]; ring
          have h32 : 32 * A ^ 2 ≤ Sn := by
            dsimp [Sn]
            rw [hEq32]
            exact hSlow
          have : 0 < 32 * A ^ 2 := by positivity
          linarith
        have hsqrtpos : 0 < Real.sqrt (2 * Sn) := Real.sqrt_pos.mpr (by linarith)
        let xv : Fin (l N) → ℝ :=
          gaussPLVectorX D.Φ (tSeq N) (φ N) (S N (tSeq N) Z0)
        let yv : Fin (l N) → ℝ :=
          gaussPLVectorY D (tSeq N) (φ N) (hφ N) Z0
        have hSum : ∑ b : Fin (l N), |xv b - yv b| ≤ ρf N := by
          simpa [AbsSumY, xv, yv] using hAbs_le
        have hdx : ‖WithLp.toLp 2 xv - WithLp.toLp 2 yv‖ ≤ ρf N := by
          have heq : WithLp.toLp 2 xv - WithLp.toLp 2 yv = WithLp.toLp 2 (xv - yv) := by
            apply WithLp.ofLp_injective
            simp
          rw [heq]
          exact (euclid_norm_toLp_le_sum_abs (xv - yv)).trans
            (by simpa [Pi.sub_apply] using hSum)
        have hy : ‖WithLp.toLp 2 yv‖ ≤ Yf N := by simpa [Yvec, yv] using hY_le
        have hx : ‖WithLp.toLp 2 xv‖ ≤ Yf N + ρf N := by
          have htri : WithLp.toLp 2 xv =
              (WithLp.toLp 2 xv - WithLp.toLp 2 yv) + WithLp.toLp 2 yv := by abel
          rw [htri]
          have := add_le_add hdx hy
          have hnorm := norm_add_le (WithLp.toLp 2 xv - WithLp.toLp 2 yv)
            (WithLp.toLp 2 yv)
          linarith
        have hBnorm : ‖Bn‖ ≤ MB := by
          have := norm_tubeCovMatrix_le_of_time_le (D := D) (hT := hbase.hT)
            (MT := MT) (MU := MU) (tStar := tStar) (τ := tSeq N)
            hMT0 hMU0 hMT hMU (le_of_lt (htpos N)) hτStar' htStar_le_T
            (φ := φ N) (hφ := hφ N) (horth := horth N)
          simpa [Bn, gaussLimB, MB] using this
        have hquad_close :
            |gaussPLQuadraticForm Bn xv - gaussPLQuadraticForm Bn yv| ≤
              MB * ρf N * (2 * Yf N + ρf N) := by
          have hle := abs_gaussPLQuadraticForm_sub_le (B := Bn) (x := xv) (y := yv)
          have hMBle := hBnorm
          have hprod1 : ‖Bn‖ * ‖WithLp.toLp 2 xv - WithLp.toLp 2 yv‖ *
              (‖WithLp.toLp 2 xv‖ + ‖WithLp.toLp 2 yv‖) ≤
                MB * ρf N * (2 * Yf N + ρf N) := by
            have hsum_le : ‖WithLp.toLp 2 xv‖ + ‖WithLp.toLp 2 yv‖ ≤
                2 * Yf N + ρf N := by linarith
            have h1 : ‖Bn‖ * ‖WithLp.toLp 2 xv - WithLp.toLp 2 yv‖ ≤ MB * ρf N :=
              mul_le_mul hMBle hdx (norm_nonneg _) hMB0
            exact mul_le_mul h1 hsum_le (by positivity) (by positivity)
          exact hle.trans hprod1
        have hquad_lt :
            |gaussPLQuadraticForm Bn xv - gaussPLQuadraticForm Bn yv| < 8 * A ^ 2 :=
          lt_of_le_of_lt hquad_close hclose'
        -- margin from `32 A² ≤ Sn`
        let r : ℝ := Real.sqrt (2 * Sn)
        have hr8 : 8 * A ≤ r := by
          have hsq : (8 * A) ^ 2 ≤ 2 * Sn := by
            have h32 : 32 * A ^ 2 ≤ Sn := by
              have hEq32 : 32 * A ^ 2 = Gd.c * L / 2000 := by rw [hA2]; ring
              dsimp [Sn]
              rw [hEq32]
              exact hSlow
            nlinarith [h32]
          have := Real.sqrt_le_sqrt hsq
          have hsq8 : Real.sqrt ((8 * A) ^ 2) = 8 * A := by
            rw [Real.sqrt_sq (by positivity : 0 ≤ 8 * A)]
          rwa [hsq8] at this
        have hr_sq : r ^ 2 = 2 * Sn := by
          dsimp [r]
          rw [Real.sq_sqrt (by linarith [hSpos])]
        have hmargin16 : 16 * A ^ 2 ≤ Sn - 2 * A * r := by
          have hfac : 0 ≤ (r - 8 * A) * (r + 4 * A) :=
            mul_nonneg (by linarith) (by positivity)
          have hEq : 2 * (Sn - 2 * A * r - 16 * A ^ 2) = (r - 8 * A) * (r + 4 * A) := by
            calc 2 * (Sn - 2 * A * r - 16 * A ^ 2)
                = 2 * Sn - 4 * A * r - 32 * A ^ 2 := by ring
              _ = r ^ 2 - 4 * A * r - 32 * A ^ 2 := by rw [hr_sq]
              _ = (r - 8 * A) * (r + 4 * A) := by ring
          nlinarith [hfac, hEq]
        have hmargin8 : 8 * A ^ 2 < Sn - 2 * A * r := by
          have hA2pos : 0 < A ^ 2 := by positivity
          nlinarith [hmargin16]
        have hgap : xp * r + 8 * A ^ 2 < Sn - ym * r := by
          have hxyr : (xp + ym) * r = 2 * A * r := by rw [hxym]
          have hsumr : xp * r + ym * r = 2 * A * r := by
            rw [← hxyr]; ring
          linarith
        have hPY_lower : Sn - ym * r < gaussPLQuadraticForm Bn yv := by
          have hEY' : (gaussPLQuadraticForm Bn yv - Sn) / Real.sqrt (2 * Sn) > -ym := by
            simpa [gaussLimEY, Bn, Sn, yv, r] using hEY
          have hmul := mul_lt_mul_of_pos_right hEY' hsqrtpos
          have hleft : ((gaussPLQuadraticForm Bn yv - Sn) / Real.sqrt (2 * Sn)) *
              Real.sqrt (2 * Sn) = gaussPLQuadraticForm Bn yv - Sn := by
            field_simp [hsqrtpos.ne']
          rw [hleft] at hmul
          have hr_eq : Real.sqrt (2 * Sn) = r := rfl
          rw [hr_eq] at hmul
          linarith
        have hPX_gt : gaussPLQuadraticForm Bn xv > xp * r := by
          have h1 := abs_lt.mp (lt_of_le_of_lt hquad_close hclose')
          have h2 : gaussPLQuadraticForm Bn xv >
              gaussPLQuadraticForm Bn yv - 8 * A ^ 2 := by linarith [h1.1]
          linarith [h2, hPY_lower, hgap]
        have hmemDX : S N (tSeq N) Z0 ∈ gaussLimDX D Gd tSeq xp N := by
          dsimp [gaussLimDX, gaussLimB, gaussLimS, Bn, Sn, r] at hPX_gt ⊢
          exact hPX_gt
        exact (hNotDX hmemDX).elim
    have hreal_le : μ0.real
        (gaussLimEY D Gd tSeq ym N ∩ gaussLimH (f := f) S tSeq N ∩
          {Z0 : Config N | S N (tSeq N) Z0 ∉ gaussLimDX D Gd tSeq xp N}) ≤
        μ0.real ({Z0 : Config N | ρf N < Gsum Z0} ∪ BadY) :=
      measureReal_mono hsubset
    have hunion_le := measureReal_union_le (μ := μ0)
      {Z0 : Config N | ρf N < Gsum Z0} BadY
    have hfin : μ0.real
        (gaussLimEY D Gd tSeq ym N ∩ gaussLimH (f := f) S tSeq N ∩
          {Z0 : Config N | S N (tSeq N) Z0 ∉ gaussLimDX D Gd tSeq xp N}) ≤
        bad N := by
      have hdef : bad N = badSumBound N + badYBound N := rfl
      linarith [hreal_le, hunion_le, hBadSumBound, hBadYBound]
    exact hfin
  exact hTransfer

end

end RieszChaos
