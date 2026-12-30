module

public import RieszChaos.ProofsB.ECFullEnvelope

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB


/-- The sum of all five exact-Coulomb error rates still vanishes after
the stopping loss and Markov's inequality. This isolates the scalar
estimate from the proof in ECGlobalStopped. -/
theorem varSup_ec_rate {σ γ ε T C1 Ctr Cdisc Cqt Cqd : ℝ}
    (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6) (hγ : 0 < γ)
    (hγδ : γ < min σ (1 / 6 - σ)) (hT : 0 < T) (hε : 0 < ε)
    (hC10 : 0 ≤ C1) (hCtr0 : 0 ≤ Ctr) (hCdisc0 : 0 ≤ Cdisc)
    (hCqt0 : 0 ≤ Cqt) (hCqd0 : 0 ≤ Cqd) (ktr kdisc : ℕ) :
  let RN : ℕ → ℝ := fun N =>
    C1 / Real.sqrt (N : ℝ) +
    Ctr * exactCoulombErrorFactorLog σ N ktr +
    Cdisc * exactCoulombDiscardFactorLog σ N kdisc +
    Cqd * exactTruncationScale N / softCutoffScale σ N +
    Cqt * softCutoffScale σ N * Real.sqrt (softLogScale σ N)
  Tendsto (fun N : ℕ => ENNReal.ofReal (T * ((N : ℝ) ^ γ * RN N)) / ENNReal.ofReal ε)
    atTop (𝓝 0) := by
  intro RN
  let δ : ℝ := min σ (1 / 6 - σ)
  have hδ0 : 0 < δ := lt_min hσ0 (by linarith)
  obtain ⟨Cerr, CdiscF, CqtrF, CqdiscF, ConeF, kF, hCerr0, hCdiscF0,
      hCqtrF0, hCqdiscF0, hConeF0, hFac⟩ := exactCoulomb_factors_le_rpow hσ0 hσ6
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
  have hRNlim : Tendsto (fun N : ℕ => (N : ℝ) ^ γ * (T / ε * Rclip N))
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
    have hsum := ((((h1.add h2).add h3).add h4).add h5).const_mul (T / ε)
    have hfun : (fun N : ℕ => (N : ℝ) ^ γ * (T / ε * Rclip N)) =
        fun N : ℕ => (T / ε) *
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
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ) ^ γ * (T / ε * Rclip N)))
      atTop (𝓝 0) by simpa using ENNReal.tendsto_ofReal hRNlim)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hRN_le] with N hn
  rw [← ENNReal.ofReal_div_of_pos hε]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (N : ℝ) ^ γ * (T / ε * RN N) := by ring
    _ ≤ _ := by gcongr

end RieszChaos.ProofsB
