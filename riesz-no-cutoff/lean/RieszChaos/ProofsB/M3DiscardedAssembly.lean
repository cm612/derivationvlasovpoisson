module

public import RieszChaos.ProofsB.M3DiscardedQuadratic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option maxHeartbeats 790000

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Terminal supremum of the transport-difference term. -/
noncomputable def exactCoulombDiscTransportInnerSup {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) (Z : Config N) : ℝ≥0∞ :=
  sSup (Set.range fun t : Set.Icc s T =>
    ENNReal.ofReal |exactCoulombDiscTransportTerm D T N s t.1 Z|)

/-- Terminal supremum of the pairing-difference term. -/
noncomputable def exactCoulombDiscPairingInnerSup {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) (Z : Config N) : ℝ≥0∞ :=
  sSup (Set.range fun t : Set.Icc s T =>
    ENNReal.ofReal |exactCoulombDiscPairingTerm D N s t.1|)

/-- Terminal supremum of the discarded-quadratic term. -/
noncomputable def exactCoulombDiscQuadraticInnerSup {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) (Z : Config N) : ℝ≥0∞ :=
  sSup (Set.range fun t : Set.Icc s T =>
    ENNReal.ofReal |exactCoulombDiscQuadraticTerm D N s t.1 Z|)

/-- **Open residual estimate (transport).** Eventual uniform `L¹(G_s)` bound
for the terminal supremum of the transport-difference part of the discarded
error. -/
def ExactCoulombDiscTransportBound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∫⁻ Z : Config N, exactCoulombDiscTransportInnerSup D T N s Z
        ∂(productLaw f s N) ≤
        ENNReal.ofReal (C * exactCoulombDiscardFactorLog σ N k)

/-- **Open residual estimate (discarded quadratic term).** Eventual uniform
`L¹(G_s)` bound for the terminal supremum of the discarded quadratic part. -/
def ExactCoulombDiscQuadraticBound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∫⁻ Z : Config N, exactCoulombDiscQuadraticInnerSup D T N s Z
        ∂(productLaw f s N) ≤
        ENNReal.ofReal (C * exactCoulombDiscardFactorLog σ N k)

/-- Combined residual estimate for the two non-pairing pieces (transport and
discarded quadratic).  This is the exact form consumed by the closing
theorem; it is implied by `ExactCoulombDiscTransportBound` plus
`ExactCoulombDiscQuadraticBound` whenever the two terminal suprema are
measurable (additivity of the `ℝ≥0∞` integral). -/
def ExactCoulombDiscNonPairingBound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∫⁻ Z : Config N,
          (exactCoulombDiscTransportInnerSup D T N s Z +
            exactCoulombDiscQuadraticInnerSup D T N s Z)
        ∂(productLaw f s N) ≤
        ENNReal.ofReal (C * exactCoulombDiscardFactorLog σ N k)

lemma one_le_one_add_log_nat {N : ℕ} (hN : 1 ≤ N) :
    (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN'
  linarith

lemma discardFactorLog_mono {σ : ℝ} {N k K : ℕ} (hN : 1 ≤ N) (hk : k ≤ K) :
    exactCoulombDiscardFactorLog σ N k ≤ exactCoulombDiscardFactorLog σ N K := by
  unfold exactCoulombDiscardFactorLog
  have hbase : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := one_le_one_add_log_nat hN
  have hpow : (1 + Real.log (N : ℝ)) ^ k ≤ (1 + Real.log (N : ℝ)) ^ K :=
    pow_le_pow_right₀ hbase hk
  exact mul_le_mul_of_nonneg_right hpow (exactCoulombDiscardFactor_nonneg σ N)

lemma pairingInnerSup_le {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT0T : T ≤ T0)
    {N : ℕ} (hN : 1 ≤ N) {Cpair : ℝ} (hCpair0 : 0 ≤ Cpair)
    (hpair : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      |exactCoulombDiscPairingTerm D N s t| ≤
        Cpair * exactTruncationScale N / softCutoffScale σ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    exactCoulombDiscPairingInnerSup D T N s Z ≤
      ENNReal.ofReal (Cpair * exactTruncationScale N / softCutoffScale σ N) := by
  have hNpos : 0 < N := by omega
  have ha0 : 0 ≤ exactTruncationScale N := exactTruncationScale_nonneg N
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hconst0 : 0 ≤ Cpair * exactTruncationScale N / softCutoffScale σ N := by positivity
  refine sSup_le ?_
  rintro y ⟨t, rfl⟩
  have hss : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT0T⟩
  have hts : t.1 ∈ softTimeInterval T0 :=
    ⟨le_trans hs.1 t.2.1, le_trans t.2.2 hT0T⟩
  have hb := hpair s hss t.1 hts
  exact ENNReal.ofReal_le_ofReal hb

lemma innerSup_le_three {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT0T : T ≤ T0) (Z : Config N) :
    exactCoulombBackwardErrorDiscInnerSup D T N s Z ≤
      exactCoulombDiscTransportInnerSup D T N s Z +
        exactCoulombDiscPairingInnerSup D T N s Z +
        exactCoulombDiscQuadraticInnerSup D T N s Z := by
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT0T⟩
  refine sSup_le ?_
  rintro y ⟨t, rfl⟩
  have htI : t.1 ∈ Set.Icc (0 : ℝ) T := ⟨le_trans hs.1 t.2.1, t.2.2⟩
  have htT0 : t.1 ∈ softTimeInterval T0 := ⟨htI.1, htI.2.trans hT0T⟩
  have hdecomp := exactCoulombBackwardErrorDisc_eq_parts D T hN hsT0 htT0 Z
  have habs : |exactCoulombBackwardErrorDisc D T N s t.1 Z| ≤
      |exactCoulombDiscTransportTerm D T N s t.1 Z| +
        |exactCoulombDiscPairingTerm D N s t.1| +
        |exactCoulombDiscQuadraticTerm D N s t.1 Z| := by
    rw [hdecomp]
    have h1 := abs_add_le
      (exactCoulombDiscTransportTerm D T N s t.1 Z +
        exactCoulombDiscPairingTerm D N s t.1)
      (exactCoulombDiscQuadraticTerm D N s t.1 Z)
    have h2 := abs_add_le
      (exactCoulombDiscTransportTerm D T N s t.1 Z)
      (exactCoulombDiscPairingTerm D N s t.1)
    linarith
  have hof := ENNReal.ofReal_le_ofReal habs
  have htri : ENNReal.ofReal
        (|exactCoulombDiscTransportTerm D T N s t.1 Z| +
          |exactCoulombDiscPairingTerm D N s t.1| +
          |exactCoulombDiscQuadraticTerm D N s t.1 Z|) =
      ENNReal.ofReal |exactCoulombDiscTransportTerm D T N s t.1 Z| +
        ENNReal.ofReal |exactCoulombDiscPairingTerm D N s t.1| +
        ENNReal.ofReal |exactCoulombDiscQuadraticTerm D N s t.1 Z| := by
    rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  have hTle : ENNReal.ofReal |exactCoulombDiscTransportTerm D T N s t.1 Z| ≤
      exactCoulombDiscTransportInnerSup D T N s Z := by
    refine le_sSup ?_
    exact ⟨t, rfl⟩
  have hPle : ENNReal.ofReal |exactCoulombDiscPairingTerm D N s t.1| ≤
      exactCoulombDiscPairingInnerSup D T N s Z := by
    refine le_sSup ?_
    exact ⟨t, rfl⟩
  have hQle : ENNReal.ofReal |exactCoulombDiscQuadraticTerm D N s t.1 Z| ≤
      exactCoulombDiscQuadraticInnerSup D T N s Z := by
    refine le_sSup ?_
    exact ⟨t, rfl⟩
  calc ENNReal.ofReal |exactCoulombBackwardErrorDisc D T N s t.1 Z|
      ≤ ENNReal.ofReal |exactCoulombDiscTransportTerm D T N s t.1 Z| +
        ENNReal.ofReal |exactCoulombDiscPairingTerm D N s t.1| +
        ENNReal.ofReal |exactCoulombDiscQuadraticTerm D N s t.1 Z| := by
          rw [← htri]; exact hof
    _ ≤ exactCoulombDiscTransportInnerSup D T N s Z +
        exactCoulombDiscPairingInnerSup D T N s Z +
        exactCoulombDiscQuadraticInnerSup D T N s Z := by
          gcongr

lemma pairingConst_le_discardFactorLog {σ : ℝ} (hσ0 : 0 < σ) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    exactTruncationScale N / softCutoffScale σ N ≤
      exactCoulombDiscardFactorLog σ N k := by
  have hNpos : 0 < N := by omega
  have ha0 : 0 ≤ exactTruncationScale N := exactTruncationScale_nonneg N
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hd1 : softCutoffScale σ N ≤ 1 := softCutoffScale_le_one hσ0 hN
  have hpow1 : (softCutoffScale σ N) ^ (-1 : ℝ) ≤ (softCutoffScale σ N) ^ (-3 : ℝ) := by
    exact Real.rpow_le_rpow_of_exponent_ge hdpos hd1 (by norm_num : (-3 : ℝ) ≤ -1)
  have hdiv : exactTruncationScale N / softCutoffScale σ N =
      exactTruncationScale N * (softCutoffScale σ N) ^ (-1 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
  have hterm : exactTruncationScale N / softCutoffScale σ N ≤
      exactCoulombDiscardFactor σ N := by
    rw [hdiv]
    unfold exactCoulombDiscardFactor
    have hmul := mul_le_mul_of_nonneg_left hpow1 ha0
    have hsqrt : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have hsecond : 0 ≤ Real.sqrt (N : ℝ) * exactTruncationScale N *
        (softCutoffScale σ N) ^ (-1 : ℝ) := by positivity
    linarith
  have hbase : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := one_le_one_add_log_nat hN
  have hpow : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ k := one_le_pow₀ hbase
  calc exactTruncationScale N / softCutoffScale σ N
      ≤ exactCoulombDiscardFactor σ N := hterm
    _ ≤ (1 + Real.log (N : ℝ)) ^ k * exactCoulombDiscardFactor σ N := by
        have hf0 := exactCoulombDiscardFactor_nonneg σ N
        nlinarith
    _ = exactCoulombDiscardFactorLog σ N k := rfl

/-- **Conditional closing of `exactCoulomb_softerror_bound_discarded`.**
The pairing term is bounded unconditionally; the only input is the explicit
combined eventual uniform `L¹`-supremum estimate for the transport and
discarded-quadratic parts. -/
theorem exactCoulomb_softerror_bound_discarded_of_nonpairing
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hRes : ExactCoulombDiscNonPairingBound D T) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        exactCoulombBackwardErrorDiscL1 D T N s ≤
          ENNReal.ofReal (C * exactCoulombDiscardFactorLog σ N k) := by
  have hσ0 : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  obtain ⟨Cres, kres, hCres0, hResB⟩ := hRes
  obtain ⟨Cpair, hCpair0, hPairB⟩ := exactCoulomb_discPairing_bound D
  let C : ℝ := Cres + Cpair
  refine ⟨C, kres, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hResB] with N hN2 hresN
  intro s hs
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  haveI hprobOne : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hsT0
  haveI hprob : IsProbabilityMeasure (productLaw f s N) := by
    have h' : IsProbabilityMeasure (oneParticleMeasure (f s)) := by
      change IsProbabilityMeasure (vlasovMeasure f s)
      exact hprobOne
    exact isProbabilityMeasure_productLaw h'
  have ha0 : 0 ≤ exactTruncationScale N := exactTruncationScale_nonneg N
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  let cp : ℝ := Cpair * exactTruncationScale N / softCutoffScale σ N
  have hcp0 : 0 ≤ cp := by
    dsimp [cp]
    positivity
  have hpairSup : ∀ Z : Config N,
      exactCoulombDiscPairingInnerSup D T N s Z ≤ ENNReal.ofReal cp := by
    intro Z
    exact pairingInnerSup_le D hT hN1 hCpair0 (fun s' hs' t' ht' =>
      hPairB N hN1 s' hs' t' ht') hs Z
  have hinner : ∀ Z : Config N,
      exactCoulombBackwardErrorDiscInnerSup D T N s Z ≤
        ENNReal.ofReal cp +
          (exactCoulombDiscTransportInnerSup D T N s Z +
            exactCoulombDiscQuadraticInnerSup D T N s Z) := by
    intro Z
    have h := innerSup_le_three D T hN1 hs hT Z
    have hp := hpairSup Z
    calc exactCoulombBackwardErrorDiscInnerSup D T N s Z
        ≤ exactCoulombDiscTransportInnerSup D T N s Z +
            exactCoulombDiscPairingInnerSup D T N s Z +
            exactCoulombDiscQuadraticInnerSup D T N s Z := h
      _ ≤ exactCoulombDiscTransportInnerSup D T N s Z +
            ENNReal.ofReal cp +
            exactCoulombDiscQuadraticInnerSup D T N s Z := by gcongr
      _ = ENNReal.ofReal cp +
            (exactCoulombDiscTransportInnerSup D T N s Z +
              exactCoulombDiscQuadraticInnerSup D T N s Z) := by
          ac_rfl
  have hint : (∫⁻ Z : Config N,
        (ENNReal.ofReal cp +
          (exactCoulombDiscTransportInnerSup D T N s Z +
            exactCoulombDiscQuadraticInnerSup D T N s Z))
        ∂(productLaw f s N)) =
      ENNReal.ofReal cp +
        (∫⁻ Z : Config N,
          (exactCoulombDiscTransportInnerSup D T N s Z +
            exactCoulombDiscQuadraticInnerSup D T N s Z)
          ∂(productLaw f s N)) := by
    rw [lintegral_add_left measurable_const]
    rw [lintegral_const, measure_univ, mul_one]
  have hcp_le : ENNReal.ofReal cp ≤
      ENNReal.ofReal (Cpair * exactCoulombDiscardFactorLog σ N kres) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hcp_eq : cp = Cpair * (exactTruncationScale N / softCutoffScale σ N) := by
      dsimp [cp]
      ring
    rw [hcp_eq]
    exact mul_le_mul_of_nonneg_left
      (pairingConst_le_discardFactorLog hσ0 hN1 kres) hCpair0
  calc exactCoulombBackwardErrorDiscL1 D T N s
      = ∫⁻ Z : Config N, exactCoulombBackwardErrorDiscInnerSup D T N s Z
          ∂(productLaw f s N) := rfl
    _ ≤ ∫⁻ Z : Config N,
          (ENNReal.ofReal cp +
            (exactCoulombDiscTransportInnerSup D T N s Z +
              exactCoulombDiscQuadraticInnerSup D T N s Z))
          ∂(productLaw f s N) := lintegral_mono hinner
    _ = ENNReal.ofReal cp +
        (∫⁻ Z : Config N,
          (exactCoulombDiscTransportInnerSup D T N s Z +
            exactCoulombDiscQuadraticInnerSup D T N s Z)
          ∂(productLaw f s N)) := hint
    _ ≤ ENNReal.ofReal (Cpair * exactCoulombDiscardFactorLog σ N kres) +
        ENNReal.ofReal (Cres * exactCoulombDiscardFactorLog σ N kres) := by
        gcongr
        exact hresN s hs
    _ = ENNReal.ofReal (C * exactCoulombDiscardFactorLog σ N kres) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hCpair0
            (exactCoulombDiscardFactorLog_nonneg (σ := σ) N kres))
          (mul_nonneg hCres0 (exactCoulombDiscardFactorLog_nonneg (σ := σ) N kres))]
        congr 1
        dsimp [C]
        ring

end RieszChaos.ProofsB
