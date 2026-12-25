module

public import RieszChaos.ProofsB.ECFullEnvelope

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The exact-Coulomb right-hand side vanishes at `t = 0`. -/
lemma exactCoulombRHS_zero
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) :
    exactCoulombRHS D N 0 Z = 0 := by
  have h0mem : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, D.base.hT0.le⟩
  have hP : ∀ z z' : Phase, D.ops.Pkernel N 0 0 z z' = 0 :=
    ec_Pkernel_diagonal_zero D hN h0mem
  have hpair : pairKernelAverage (fun z z' : Phase => - D.ops.Pkernel N 0 0 z z') Z = 0 := by
    unfold pairKernelAverage
    simp [hP]
  have hA : A_t_R (D.ops.Ud N) 0 = 0 := by
    unfold A_t_R P_R
    rw [(D.ops.Ud_prop N).identity 0 h0mem]
    ext x
    simp
  have hI1 : exactCoulombFirstIntegral D N 0 = 0 := by
    unfold exactCoulombFirstIntegral
    simp
  have hI2 : exactCoulombSecondIntegral D 0 Z = 0 := by
    unfold exactCoulombSecondIntegral
    simp
  unfold exactCoulombRHS
  rw [hpair, hA, hI1, hI2]
  simp [RieszChaos.m_zero]

/-- **Uniform-in-terminal-time stopped remainder.** Conditional on the
horizon-`T` terminal-supremum `L¹` bounds (truncated, discarded, and both
quadratic pair averages), horizon compatibility, pathwise integrability and
measurability inputs, the residual is small uniformly over all terminal times
`t ∈ [0,T]`, up to the first passage at horizon `T`. -/
theorem exactCoulomb_stoppedRemainderSmall_of_inputs
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T γ : ℝ}
    (hTpos : 0 < T) (hTT0 : T ≤ T0)
    (hγ : 0 < γ) (hγδ : γ < min σ (1 / 6 - σ))
    (hTel : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombBackwardTelescopes D t N)
    (hTruncT : ExactCoulombTruncatedSupL1Bound D T)
    (hDiscT : ExactCoulombDiscardedSupL1Bound D T)
    (hQuadTruncSup : ExactCoulombTruncatedQuadraticSupBound D T)
    (hQuadDiscSup : ExactCoulombDiscardedQuadraticSupBound D T)
    (hInts : ∀ᶠ N : ℕ in atTop, EcGlobalPathIntegrable D T N)
    (hJointMeas : ∀ᶠ N : ℕ in atTop, Measurable (fun p : Config N × ℝ =>
      (if exactCoulombLambda (D.S N) f p.2 p.1 ≤ γ * Real.log (N : ℝ)
        then ecGlobalEnvelope D T N p.2 (D.S N p.2 p.1) else 0)))
    (hTermMeas : ∀ᶠ N : ℕ in atTop, EcGlobalTermMeasurable D T N)
    (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6) :
    ExactCoulombStoppedRemainderSmall D T γ := by
  intro ε hε
  obtain ⟨C1, hC10, hOneB⟩ := exactCoulomb_oneParticleL1Bound_proof D hTpos hTT0
  obtain ⟨Ctr, ktr, hCtr0, hTrB⟩ := hTruncT
  obtain ⟨Cdisc, kdisc, hCdisc0, hDiscB⟩ := hDiscT
  obtain ⟨Cqt, hCqt0, hQtB⟩ := hQuadTruncSup
  obtain ⟨Cqd, hCqd0, hQdB⟩ := hQuadDiscSup
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT00 : 0 < T0 := D.base.hT0
  let δ : ℝ := min σ (1 / 6 - σ)
  have hδ0 : 0 < δ := lt_min hσ0 (by linarith)
  obtain ⟨Cerr, CdiscF, CqtrF, CqdiscF, ConeF, kF, hCerr0, hCdiscF0,
      hCqtrF0, hCqdiscF0, hConeF0, hFac⟩ := exactCoulomb_factors_le_rpow hσ0 hσ6
  -- the original scalar bound sequence
  let RN : ℕ → ℝ := fun N =>
    C1 / Real.sqrt (N : ℝ) +
    Ctr * exactCoulombErrorFactorLog σ N ktr +
    Cdisc * exactCoulombDiscardFactorLog σ N kdisc +
    Cqd * exactTruncationScale N / softCutoffScale σ N +
    Cqt * softCutoffScale σ N * Real.sqrt (softLogScale σ N)
  -- a polynomial-logarithmic majorant with a single negative power
  let Rclip : ℕ → ℝ := fun N =>
    (C1 * ConeF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)) +
    (Ctr * Cerr) * ((1 + Real.log (N : ℝ)) ^ (ktr + kF) * (N : ℝ) ^ (-δ)) +
    (Cdisc * CdiscF) * ((1 + Real.log (N : ℝ)) ^ (kdisc + kF) * (N : ℝ) ^ (-δ)) +
    (Cqd * CqdiscF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)) +
    (Cqt * CqtrF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ))
  have hRN_le : ∀ᶠ N : ℕ in atTop, RN N ≤ Rclip N := by
    filter_upwards [hFac, eventually_ge_atTop 2] with N hNfac hN2
    obtain ⟨he, hd, hqt, hqd, hone⟩ := hNfac (by omega)
    have hlogN : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
    have hLpos : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
    dsimp [RN, Rclip]
    -- expand the logarithmic factors
    have hFtr : exactCoulombErrorFactorLog σ N ktr =
        (1 + Real.log (N : ℝ)) ^ ktr * exactCoulombErrorFactor σ N := rfl
    have hFdisc : exactCoulombDiscardFactorLog σ N kdisc =
        (1 + Real.log (N : ℝ)) ^ kdisc * exactCoulombDiscardFactor σ N := rfl
    rw [hFtr, hFdisc]
    have hpow_le : ∀ (a : ℕ), (1 + Real.log (N : ℝ)) ^ a ≤
        (1 + Real.log (N : ℝ)) ^ (a + kF) := by
      intro a
      have h1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
      exact pow_le_pow_right₀ h1 (Nat.le_add_right a kF)
    have hm1 : C1 / Real.sqrt (N : ℝ) ≤
        (C1 * ConeF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)) := by
      have := mul_le_mul_of_nonneg_left hone hC10
      calc C1 / Real.sqrt (N : ℝ) = C1 * (1 / Real.sqrt (N : ℝ)) := by ring
        _ ≤ C1 * (ConeF * (1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)) := this
        _ = (C1 * ConeF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)) := by ring
    have hm2 : Ctr * ((1 + Real.log (N : ℝ)) ^ ktr * exactCoulombErrorFactor σ N) ≤
        (Ctr * Cerr) * ((1 + Real.log (N : ℝ)) ^ (ktr + kF) * (N : ℝ) ^ (-δ)) := by
      have hfac1 : exactCoulombErrorFactor σ N ≤
          Cerr * (1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ) := he
      calc Ctr * exactCoulombErrorFactorLog σ N ktr
          = Ctr * ((1 + Real.log (N : ℝ)) ^ ktr * exactCoulombErrorFactor σ N) := by rw [hFtr]
        _ ≤ Ctr * ((1 + Real.log (N : ℝ)) ^ ktr *
              (Cerr * (1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hCtr0
            exact mul_le_mul_of_nonneg_left hfac1 (pow_nonneg hLpos ktr)
        _ = (Ctr * Cerr) * ((1 + Real.log (N : ℝ)) ^ (ktr + kF) * (N : ℝ) ^ (-δ)) := by
            rw [pow_add]; ring
    have hm3 : Cdisc * ((1 + Real.log (N : ℝ)) ^ kdisc * exactCoulombDiscardFactor σ N) ≤
        (Cdisc * CdiscF) * ((1 + Real.log (N : ℝ)) ^ (kdisc + kF) * (N : ℝ) ^ (-δ)) := by
      have hfac1 : exactCoulombDiscardFactor σ N ≤
          CdiscF * (1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ) := hd
      calc Cdisc * exactCoulombDiscardFactorLog σ N kdisc
          = Cdisc * ((1 + Real.log (N : ℝ)) ^ kdisc * exactCoulombDiscardFactor σ N) := by rw [hFdisc]
        _ ≤ Cdisc * ((1 + Real.log (N : ℝ)) ^ kdisc *
              (CdiscF * (1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hCdisc0
            exact mul_le_mul_of_nonneg_left hfac1 (pow_nonneg hLpos kdisc)
        _ = (Cdisc * CdiscF) * ((1 + Real.log (N : ℝ)) ^ (kdisc + kF) * (N : ℝ) ^ (-δ)) := by
            rw [pow_add]; ring
    have hm4 : Cqd * exactTruncationScale N / softCutoffScale σ N ≤
        (Cqd * CqdiscF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)) := by
      have hfac1 : exactTruncationScale N / softCutoffScale σ N ≤
          CqdiscF * (1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ) := hqd
      calc Cqd * exactTruncationScale N / softCutoffScale σ N
          = Cqd * (exactTruncationScale N / softCutoffScale σ N) := by ring
        _ ≤ Cqd * (CqdiscF * (1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)) :=
            mul_le_mul_of_nonneg_left hfac1 hCqd0
        _ = (Cqd * CqdiscF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)) := by ring
    have hm5 : Cqt * softCutoffScale σ N * Real.sqrt (softLogScale σ N) ≤
        (Cqt * CqtrF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)) := by
      have hfac1 : softCutoffScale σ N * Real.sqrt (softLogScale σ N) ≤
          CqtrF * (1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ) := hqt
      calc Cqt * softCutoffScale σ N * Real.sqrt (softLogScale σ N)
          = Cqt * (softCutoffScale σ N * Real.sqrt (softLogScale σ N)) := by ring
        _ ≤ Cqt * (CqtrF * (1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)) :=
            mul_le_mul_of_nonneg_left hfac1 hCqt0
        _ = (Cqt * CqtrF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)) := by ring
    linarith
  have hRNlim : Tendsto (fun N : ℕ => (N : ℝ) ^ γ * ((T + 1) / ε * Rclip N))
      atTop (𝓝 0) := by
    have hterm : ∀ (C : ℝ) (k : ℕ), 0 ≤ C →
        Tendsto (fun N : ℕ => (N : ℝ) ^ γ *
          (C * ((1 + Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-δ))))
          atTop (𝓝 0) := by
      intro C k hC
      have h := tendsto_rpow_mul_log_pow_mul_rpow_neg (γ := γ) (δ := δ) (C := C)
        (k := k) hC hγ.le hγδ
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
    have h1 := hterm (C1 * ConeF) kF (mul_nonneg hC10 hConeF0)
    have h2 := hterm (Ctr * Cerr) (ktr + kF) (mul_nonneg hCtr0 hCerr0)
    have h3 := hterm (Cdisc * CdiscF) (kdisc + kF) (mul_nonneg hCdisc0 hCdiscF0)
    have h4 := hterm (Cqd * CqdiscF) kF (mul_nonneg hCqd0 hCqdiscF0)
    have h5 := hterm (Cqt * CqtrF) kF (mul_nonneg hCqt0 hCqtrF0)
    have hsum := ((((h1.add h2).add h3).add h4).add h5).const_mul ((T + 1) / ε)
    have hfun : (fun N : ℕ => (N : ℝ) ^ γ * ((T + 1) / ε * Rclip N)) =
        fun N : ℕ => ((T + 1) / ε) *
          ((N : ℝ) ^ γ * ((C1 * ConeF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ))) +
           (N : ℝ) ^ γ * ((Ctr * Cerr) * ((1 + Real.log (N : ℝ)) ^ (ktr + kF) * (N : ℝ) ^ (-δ))) +
           (N : ℝ) ^ γ * ((Cdisc * CdiscF) * ((1 + Real.log (N : ℝ)) ^ (kdisc + kF) * (N : ℝ) ^ (-δ))) +
           (N : ℝ) ^ γ * ((Cqd * CqdiscF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ))) +
           (N : ℝ) ^ γ * ((Cqt * CqtrF) * ((1 + Real.log (N : ℝ)) ^ kF * (N : ℝ) ^ (-δ)))) := by
      funext N
      dsimp [Rclip]
      ring
    rw [hfun]
    simpa using hsum
  -- collect all eventual deterministic and analytic inputs
  have hev : ∀ᶠ N : ℕ in atTop,
      (2 ≤ N) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) T, ExactCoulombBackwardTelescopes D t N) ∧
      EcGlobalPathIntegrable D T N ∧
      Measurable (fun p : Config N × ℝ =>
        (if exactCoulombLambda (D.S N) f p.2 p.1 ≤ γ * Real.log (N : ℝ)
          then ecGlobalEnvelope D T N p.2 (D.S N p.2 p.1) else 0)) ∧
      EcGlobalTermMeasurable D T N ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        (∫⁻ Z : Config N,
            ENNReal.ofReal |exactCoulombOneParticleTerm D N s Z|
            ∂(productLaw f s N)) ≤ ENNReal.ofReal (C1 / Real.sqrt (N : ℝ))) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        (∫⁻ Z : Config N,
            exactCoulombBackwardErrorTruncatedInnerSup D T N s Z
            ∂(productLaw f s N)) ≤
          ENNReal.ofReal (Ctr * exactCoulombErrorFactorLog σ N ktr)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        exactCoulombBackwardErrorDiscL1 D T N s ≤
          ENNReal.ofReal (Cdisc * exactCoulombDiscardFactorLog σ N kdisc)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        (∫⁻ Z : Config N, ecQuadDiscSup D T N s Z ∂(productLaw f s N)) ≤
          ENNReal.ofReal (Cqd * exactTruncationScale N / softCutoffScale σ N)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        (∫⁻ Z : Config N, ecQuadTruncSup D T N s Z ∂(productLaw f s N)) ≤
          ENNReal.ofReal (Cqt * softCutoffScale σ N * Real.sqrt (softLogScale σ N))) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (G : Config N → ENNReal), Measurable G →
        (∫⁻ Z0 : Config N,
            (if exactCoulombLambda (D.S N) f s Z0 ≤ γ * Real.log (N : ℝ)
              then G (D.S N s Z0) else 0)
          ∂(initialProductLaw (f 0) N)) ≤
        ENNReal.ofReal ((N : ℝ) ^ γ) * (∫⁻ y : Config N, G y ∂(productLaw f s N))) := by
    filter_upwards [eventually_ge_atTop 2, hTel, hInts, hJointMeas,
      hTermMeas, hOneB, hTrB, hDiscB, hQdB, hQtB,
      exactCoulomb_levelChangeOfMeasure_ennreal (D := D) (T := T) (γ := γ) hTT0]
      with N hN2 hTelN hIntsN hJM hTM hOneN hTrN hDiscN hQdN hQtN hLevN
    exact ⟨hN2, hTelN, hIntsN, hJM, hTM, hOneN, hTrN, hDiscN, hQdN, hQtN, hLevN⟩
  -- the Markov bound
  have hboundN : ∀ᶠ N : ℕ in atTop,
      initialProductLaw (f 0) N
        {Z0 : Config N |
          ∃ t ∈ Set.Icc (0 : ℝ) T,
            t ≤ softFirstPassage
                (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
                (γ * Real.log (N : ℝ)) T ∧
            ε < |exactCoulombLambda (D.S N) f t Z0 - exactCoulombRHS D N t Z0|} ≤
        ENNReal.ofReal ((N : ℝ) ^ γ * ((T + 1) / ε * Rclip N)) := by
    filter_upwards [hev, hRN_le] with N hNdata hRNN
    obtain ⟨hN2, hTelN, hIntsN, hJM, hTM, hOneN, hTrN, hDiscN,
      hQdN, hQtN, hLevN⟩ := hNdata
    have hN1 : 1 ≤ N := by omega
    have hNpos : 0 < N := by omega
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hlogN0 : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
    have hlevel0 : 0 ≤ γ * Real.log (N : ℝ) := mul_nonneg hγ.le hlogN0
    haveI hprob0 : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
      smb_SoftProfileCoulomb_isProbabilityMeasure_initialProductLaw hf hT00 N
    let μ0 := initialProductLaw (f 0) N
    let level : ℝ := γ * Real.log (N : ℝ)
    let K0 : Config N × ℝ → ENNReal := fun p =>
      if exactCoulombLambda (D.S N) f p.2 p.1 ≤ level
        then ecGlobalEnvelope D T N p.2 (D.S N p.2 p.1) else 0
    let K : Config N × ℝ → ENNReal := fun p =>
      if p.2 ∈ Set.Ioc (0 : ℝ) T then K0 p else 0
    have hK0meas : Measurable K0 := by simpa [K0, level] using hJM
    have hKmeas : Measurable K := by
      refine Measurable.ite ?_ hK0meas measurable_const
      exact measurableSet_Ioc.preimage measurable_snd
    let H : Config N → ENNReal := fun Z0 =>
      ∫⁻ s : ℝ, K (Z0, s) ∂(volume : Measure ℝ)
    have hHmeas : Measurable H := by
      have h := hKmeas.lintegral_prod_right' (ν := (volume : Measure ℝ))
      simpa [H] using h
    -- Tonelli reduction
    have hTon : (∫⁻ Z0 : Config N, H Z0 ∂μ0) =
        ∫⁻ s : ℝ, (∫⁻ Z0 : Config N, K (Z0, s) ∂μ0)
          ∂(volume : Measure ℝ) := by
      calc (∫⁻ Z0 : Config N, H Z0 ∂μ0)
          = ∫⁻ Z0 : Config N, ∫⁻ s : ℝ, K (Z0, s) ∂(volume : Measure ℝ) ∂μ0 := rfl
        _ = ∫⁻ p : Config N × ℝ, K p ∂(μ0.prod (volume : Measure ℝ)) :=
              (lintegral_prod K hKmeas.aemeasurable).symm
        _ = ∫⁻ p : ℝ × Config N, K (p.2, p.1) ∂((volume : Measure ℝ).prod μ0) :=
              (lintegral_prod_swap (μ := μ0) (ν := (volume : Measure ℝ)) K).symm
        _ = ∫⁻ s : ℝ, ∫⁻ Z0 : Config N, K (Z0, s) ∂μ0 ∂(volume : Measure ℝ) := by
              rw [lintegral_prod (fun p : ℝ × Config N => K (p.2, p.1))
                (hKmeas.comp measurable_swap).aemeasurable]
    -- bound the inner integral for each `s`
    have hInnerBound : ∀ s : ℝ, (∫⁻ Z0 : Config N, K (Z0, s) ∂μ0) ≤
        if s ∈ Set.Ioc (0 : ℝ) T
          then ENNReal.ofReal ((N : ℝ) ^ γ * RN N) else 0 := by
      intro s
      by_cases hs : s ∈ Set.Ioc (0 : ℝ) T
      · rw [if_pos hs]
        have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
        have hKsec : (fun Z0 : Config N => K (Z0, s)) =
            fun Z0 => if exactCoulombLambda (D.S N) f s Z0 ≤ level
              then ecGlobalEnvelope D T N s (D.S N s Z0) else 0 := by
          funext Z0
          dsimp [K, K0]
          rw [if_pos hs]
        rw [hKsec]
        -- integral bound for the envelope under `G_s`
        have hterm1 : Measurable (fun y : Config N =>
            ENNReal.ofReal |exactCoulombOneParticleTerm D N s y|) := by
          exact ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp
              (measurable_exactCoulombOneParticleTerm D ⟨hsIcc.1, hsIcc.2.trans hTT0⟩))
        have hterm2 : Measurable (fun y : Config N =>
            exactCoulombBackwardErrorTruncatedInnerSup D T N s y) := (hTM s hsIcc).1
        have hterm3 : Measurable (fun y : Config N =>
            exactCoulombBackwardErrorDiscInnerSup D T N s y) := (hTM s hsIcc).2.1
        have hterm4 : Measurable (fun y : Config N => ecQuadDiscSup D T N s y) :=
          ecQuadDiscSup_measurable D hTT0 hN1 hsIcc
        have hterm5 : Measurable (fun y : Config N => ecQuadTruncSup D T N s y) :=
          (hTM s hsIcc).2.2
        have hEnvelope_meas : Measurable (fun y : Config N => ecGlobalEnvelope D T N s y) := by
          unfold ecGlobalEnvelope
          exact ((((hterm1.add hterm2).add hterm3).add hterm4).add hterm5)
        have hsplit_int : (∫⁻ y : Config N, ecGlobalEnvelope D T N s y
              ∂(productLaw f s N)) =
            (∫⁻ y : Config N, ENNReal.ofReal
                |exactCoulombOneParticleTerm D N s y| ∂(productLaw f s N)) +
            (∫⁻ y : Config N,
                exactCoulombBackwardErrorTruncatedInnerSup D T N s y
                ∂(productLaw f s N)) +
            (∫⁻ y : Config N,
                exactCoulombBackwardErrorDiscInnerSup D T N s y
                ∂(productLaw f s N)) +
            (∫⁻ y : Config N, ecQuadDiscSup D T N s y ∂(productLaw f s N)) +
            (∫⁻ y : Config N, ecQuadTruncSup D T N s y ∂(productLaw f s N)) := by
          dsimp [ecGlobalEnvelope]
          rw [lintegral_add_left
            (f := fun y : Config N =>
              ((ENNReal.ofReal |exactCoulombOneParticleTerm D N s y| +
                exactCoulombBackwardErrorTruncatedInnerSup D T N s y) +
                exactCoulombBackwardErrorDiscInnerSup D T N s y) +
                ecQuadDiscSup D T N s y)
            (g := fun y : Config N => ecQuadTruncSup D T N s y)
            (((hterm1.add hterm2).add hterm3).add hterm4)]
          rw [lintegral_add_left
            (f := fun y : Config N =>
              (ENNReal.ofReal |exactCoulombOneParticleTerm D N s y| +
                exactCoulombBackwardErrorTruncatedInnerSup D T N s y) +
                exactCoulombBackwardErrorDiscInnerSup D T N s y)
            (g := fun y : Config N => ecQuadDiscSup D T N s y)
            ((hterm1.add hterm2).add hterm3)]
          rw [lintegral_add_left
            (f := fun y : Config N =>
              ENNReal.ofReal |exactCoulombOneParticleTerm D N s y| +
                exactCoulombBackwardErrorTruncatedInnerSup D T N s y)
            (g := fun y : Config N =>
                exactCoulombBackwardErrorDiscInnerSup D T N s y)
            (hterm1.add hterm2)]
          rw [lintegral_add_left
            (f := fun y : Config N =>
              ENNReal.ofReal |exactCoulombOneParticleTerm D N s y|)
            (g := fun y : Config N =>
              exactCoulombBackwardErrorTruncatedInnerSup D T N s y)
            hterm1]
        have h1 := hOneN s hsIcc
        have h2 := hTrN s hsIcc
        have h3 := hDiscN s hsIcc
        have h4 := hQdN s hsIcc
        have h5 := hQtN s hsIcc
        have hsum_le : (∫⁻ y : Config N, ecGlobalEnvelope D T N s y
              ∂(productLaw f s N)) ≤ ENNReal.ofReal (RN N) := by
          rw [hsplit_int]
          have h0a0 : 0 ≤ C1 / Real.sqrt (N : ℝ) := by positivity
          have hFtr0 : 0 ≤ exactCoulombErrorFactorLog σ N ktr :=
            exactCoulombErrorFactorLog_nonneg (σ := σ) N ktr
          have hFdisc0 : 0 ≤ exactCoulombDiscardFactorLog σ N kdisc :=
            exactCoulombDiscardFactorLog_nonneg (σ := σ) N kdisc
          have hQd0 : 0 ≤ Cqd * exactTruncationScale N / softCutoffScale σ N := by
            have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
            exact div_nonneg (mul_nonneg hCqd0 (exactTruncationScale_nonneg N)) hdpos.le
          have hQt0 : 0 ≤ Cqt * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by
            have hsd : 0 ≤ softCutoffScale σ N := softCutoffScale_nonneg σ N
            exact mul_nonneg (mul_nonneg hCqt0 hsd) (Real.sqrt_nonneg _)
          -- build the sum in the same right-associated shape
          have hsum0 := ENNReal.ofReal_add h0a0
            (add_nonneg (mul_nonneg hCtr0 hFtr0)
              (add_nonneg (mul_nonneg hCdisc0 hFdisc0) (add_nonneg hQd0 hQt0)))
          have hsum1 := ENNReal.ofReal_add (mul_nonneg hCtr0 hFtr0)
            (add_nonneg (mul_nonneg hCdisc0 hFdisc0) (add_nonneg hQd0 hQt0))
          have hsum2 := ENNReal.ofReal_add (mul_nonneg hCdisc0 hFdisc0)
            (add_nonneg hQd0 hQt0)
          have hsum3 := ENNReal.ofReal_add hQd0 hQt0
          have hRNeq : RN N = C1 / Real.sqrt (N : ℝ) +
              (Ctr * exactCoulombErrorFactorLog σ N ktr +
                (Cdisc * exactCoulombDiscardFactorLog σ N kdisc +
                  (Cqd * exactTruncationScale N / softCutoffScale σ N +
                    Cqt * softCutoffScale σ N * Real.sqrt (softLogScale σ N)))) := by
            dsimp [RN]; ring
          rw [hRNeq, hsum0, hsum1, hsum2, hsum3]
          simp only [add_assoc]
          -- now compare term by term
          have hb1 : (∫⁻ y : Config N, ENNReal.ofReal
                |exactCoulombOneParticleTerm D N s y| ∂(productLaw f s N)) ≤
              ENNReal.ofReal (C1 / Real.sqrt (N : ℝ)) := h1
          have hb2 : (∫⁻ y : Config N,
                exactCoulombBackwardErrorTruncatedInnerSup D T N s y
                ∂(productLaw f s N)) ≤
              ENNReal.ofReal (Ctr * exactCoulombErrorFactorLog σ N ktr) := h2
          have hb3 : (∫⁻ y : Config N,
                exactCoulombBackwardErrorDiscInnerSup D T N s y
                ∂(productLaw f s N)) ≤
              ENNReal.ofReal (Cdisc * exactCoulombDiscardFactorLog σ N kdisc) := by
            simpa [exactCoulombBackwardErrorDiscL1] using h3
          have hb4 : (∫⁻ y : Config N, ecQuadDiscSup D T N s y
                ∂(productLaw f s N)) ≤
              ENNReal.ofReal (Cqd * exactTruncationScale N / softCutoffScale σ N) := h4
          have hb5 : (∫⁻ y : Config N, ecQuadTruncSup D T N s y
                ∂(productLaw f s N)) ≤
              ENNReal.ofReal (Cqt * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) := h5
          exact add_le_add hb1
            (add_le_add hb2 (add_le_add hb3 (add_le_add hb4 hb5)))
        calc (∫⁻ Z0 : Config N,
              (if exactCoulombLambda (D.S N) f s Z0 ≤ level
                then ecGlobalEnvelope D T N s (D.S N s Z0) else 0) ∂μ0)
            ≤ ENNReal.ofReal ((N : ℝ) ^ γ) *
                (∫⁻ y : Config N, ecGlobalEnvelope D T N s y
                  ∂(productLaw f s N)) := by
              simpa [level] using hLevN s hsIcc _ hEnvelope_meas
          _ ≤ ENNReal.ofReal ((N : ℝ) ^ γ) * ENNReal.ofReal (RN N) :=
              mul_le_mul_of_nonneg_left hsum_le zero_le
          _ = ENNReal.ofReal ((N : ℝ) ^ γ * RN N) := by
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hNposR.le γ)]
      · rw [if_neg hs]
        have hKzero : ∀ Z0 : Config N, K (Z0, s) = 0 := by
          intro Z0; dsimp [K]; rw [if_neg hs]
        simp [hKzero]
    -- integrate the s-bound
    have hHint : (∫⁻ Z0 : Config N, H Z0 ∂μ0) ≤
        ENNReal.ofReal (T * ((N : ℝ) ^ γ * RN N)) := by
      rw [hTon]
      let c : ENNReal := ENNReal.ofReal ((N : ℝ) ^ γ * RN N)
      have hstep1 : (∫⁻ s : ℝ, (∫⁻ Z0 : Config N, K (Z0, s) ∂μ0) ∂volume) ≤
          ∫⁻ s : ℝ, (if s ∈ Set.Ioc (0 : ℝ) T then c else 0) ∂volume :=
        lintegral_mono fun s => by simpa [c] using hInnerBound s
      have hind : (fun s : ℝ => (if s ∈ Set.Ioc (0 : ℝ) T then c else 0)) =
          Set.indicator (Set.Ioc (0 : ℝ) T) (fun _ => c) := by
        funext s
        by_cases hs : s ∈ Set.Ioc (0 : ℝ) T
        · simp [hs]
        · simp [hs]
      have hstep2 : (∫⁻ s : ℝ, (if s ∈ Set.Ioc (0 : ℝ) T then c else 0) ∂volume)
          = c * ENNReal.ofReal T := by
        rw [hind, lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc]
        simp [hTpos.le]
      have hstep3 : c * ENNReal.ofReal T = ENNReal.ofReal (T * ((N : ℝ) ^ γ * RN N)) := by
        dsimp [c]
        rw [mul_comm, ← ENNReal.ofReal_mul hTpos.le]
      exact hstep1.trans (le_of_eq (hstep2.trans hstep3))
    -- bad event is contained in the Markov set
    let Bad : Set (Config N) := {Z0 : Config N |
      ∃ t ∈ Set.Icc (0 : ℝ) T,
        t ≤ softFirstPassage
            (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0) level T ∧
        ε < |exactCoulombLambda (D.S N) f t Z0 - exactCoulombRHS D N t Z0|}
    have hBad_sub : Bad ⊆ collisionSet N ∪
        {Z0 : Config N | ENNReal.ofReal ε ≤ H Z0} := by
      intro Z0 hZbad
      by_cases hcoll : Z0 ∈ collisionSet N
      · exact Or.inl hcoll
      · right
        have hfree : IsCollisionFree Z0 :=
          (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hcoll
        obtain ⟨t, htIcc, hτ, herr⟩ := hZbad
        -- the terminal time `t = 0` contributes nothing since `RHS = Λ = 0`
        have ht0 : 0 < t := by
          rcases lt_or_eq_of_le htIcc.1 with h | h
          · exact h
          · exfalso
            have hLam0 := exactCoulombLambda_zero D N Z0
            have hR0 := exactCoulombRHS_zero D hN1 Z0
            rw [← h, hLam0, hR0, sub_zero, abs_zero] at herr
            linarith
        have htT : t ≤ T := htIcc.2
        have hpoint := ec_pointwise_global_envelope_bound D N hN1 hTpos hTT0
          (ecHorizonCompatible_proof D T N) ht0 htT (hTelN t ⟨ht0, htT⟩) hfree hτ
          (hIntsN t ⟨ht0, htT⟩)
        have hHge : (∫⁻ s in Set.Ioc (0 : ℝ) T,
              (if s ≤ softFirstPassage
                  (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0) level T
                then ecGlobalEnvelope D T N s (D.S N s Z0) else 0)
              ∂(volume : Measure ℝ)) ≤ H Z0 := by
          dsimp [H, K]
          rw [← lintegral_indicator measurableSet_Ioc
            (f := fun s : ℝ =>
              if s ≤ softFirstPassage
                  (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0) level T
                then ecGlobalEnvelope D T N s (D.S N s Z0) else 0)]
          apply lintegral_mono
          intro s
          by_cases hs : s ∈ Set.Ioc (0 : ℝ) T
          · rw [Set.indicator_of_mem hs]
            by_cases hτs : s ≤ softFirstPassage
                (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0) level T
            · rw [if_pos hτs]
              have hcont : ContinuousOn (fun r : ℝ =>
                  exactCoulombLambda (D.S N) f r Z0) (Set.Icc (0 : ℝ) T) :=
                (continuousOn_exactCoulombLambda D hfree).mono (fun r hr =>
                  ⟨hr.1, hr.2.trans hTT0⟩)
              have hΛ0 : exactCoulombLambda (D.S N) f 0 Z0 = 0 :=
                exactCoulombLambda_zero D N Z0
              have hBle : exactCoulombLambda (D.S N) f s Z0 ≤ level :=
                softFirstPassage_ge_imp_le (Λ := fun r : ℝ =>
                  exactCoulombLambda (D.S N) f r Z0) (level := level)
                  (T := T) (s := s) hcont (by rw [hΛ0]; exact hlevel0)
                  ⟨hs.1.le, hs.2⟩ hτs
              dsimp [K, K0]
              rw [if_pos hs, if_pos hBle]
            · rw [if_neg hτs]
              exact zero_le
          · rw [Set.indicator_of_notMem hs]
            dsimp [K]
            rw [if_neg hs]
        have hof : ENNReal.ofReal ε ≤ ENNReal.ofReal
            |exactCoulombLambda (D.S N) f t Z0 - exactCoulombRHS D N t Z0| :=
          ENNReal.ofReal_le_ofReal herr.le
        exact hof.trans (hpoint.trans hHge)
    have hcoll : μ0 (collisionSet N) = 0 :=
      soft_initialProductLaw_collisionSet_eq_zero hf hT00 N
    have hMarkov : μ0 Bad ≤
        (∫⁻ Z0 : Config N, H Z0 ∂μ0) / ENNReal.ofReal ε := by
      have hmeas_set : MeasurableSet {Z0 : Config N | ENNReal.ofReal ε ≤ H Z0} :=
        measurableSet_le measurable_const hHmeas
      calc μ0 Bad
          ≤ μ0 (collisionSet N ∪ {Z0 : Config N | ENNReal.ofReal ε ≤ H Z0}) :=
            measure_mono hBad_sub
        _ ≤ μ0 (collisionSet N) + μ0 {Z0 : Config N | ENNReal.ofReal ε ≤ H Z0} :=
            measure_union_le _ _
        _ = μ0 {Z0 : Config N | ENNReal.ofReal ε ≤ H Z0} := by rw [hcoll, zero_add]
        _ ≤ (∫⁻ Z0 : Config N, H Z0 ∂μ0) / ENNReal.ofReal ε := by
            exact meas_ge_le_lintegral_div hHmeas.aemeasurable
              (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top
    have hεne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
    calc μ0 Bad
        ≤ (∫⁻ Z0 : Config N, H Z0 ∂μ0) / ENNReal.ofReal ε := hMarkov
      _ ≤ ENNReal.ofReal (T * ((N : ℝ) ^ γ * RN N)) / ENNReal.ofReal ε := by
          exact ENNReal.div_le_div_right hHint _
      _ ≤ ENNReal.ofReal (T * ((N : ℝ) ^ γ * Rclip N)) / ENNReal.ofReal ε := by
          apply ENNReal.div_le_div_right
          apply ENNReal.ofReal_le_ofReal
          have hRsup : (N : ℝ) ^ γ * RN N ≤ (N : ℝ) ^ γ * Rclip N :=
            mul_le_mul_of_nonneg_left hRNN (Real.rpow_nonneg hNposR.le γ)
          exact mul_le_mul_of_nonneg_left hRsup hTpos.le
      _ ≤ ENNReal.ofReal ((N : ℝ) ^ γ * ((T + 1) / ε * Rclip N)) := by
          rw [← ENNReal.ofReal_div_of_pos hε]
          apply ENNReal.ofReal_le_ofReal
          have hA0 : 0 ≤ (N : ℝ) ^ γ * Rclip N := by
            have hR0 : 0 ≤ Rclip N := by
              dsimp [Rclip]
              have hL0 : 0 ≤ 1 + Real.log (N : ℝ) := by
                have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
                linarith
              positivity
            positivity
          have hcoef : T / ε ≤ (T + 1) / ε :=
            div_le_div_of_nonneg_right (by linarith) hε.le
          calc T * ((N : ℝ) ^ γ * Rclip N) / ε
              = (T / ε) * ((N : ℝ) ^ γ * Rclip N) := by ring
            _ ≤ ((T + 1) / ε) * ((N : ℝ) ^ γ * Rclip N) :=
                mul_le_mul_of_nonneg_right hcoef hA0
            _ = (N : ℝ) ^ γ * ((T + 1) / ε * Rclip N) := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ hboundN
  · simpa using ENNReal.tendsto_ofReal hRNlim
  · exact Filter.Eventually.of_forall fun N => zero_le

end RieszChaos.ProofsB
