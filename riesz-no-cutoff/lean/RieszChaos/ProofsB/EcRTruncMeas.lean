module

public import RieszChaos.ProofsB.ECClosingFinal
public import RieszChaos.ProofsB.ECTruncMeas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

/-! ## Task (1): measurability only on the terminal-time window `t ∈ [s, T]`

The frozen predicate `ExactCoulombTruncatedMeasurable D T` quantifies over all
`t : ℝ`.  The record's `Pkernel` is only constrained on the soft time interval,
so the unrestricted statement is not available.  The predicate below asks for
measurability only for `s ≤ t ≤ T`, which is all the chaining argument uses. -/

/-- Measurability of the truncated exact-Coulomb error on the window `[s, T]`. -/
def ecr_TruncatedMeasurable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
    AEMeasurable (fun Z : Config N => exactCoulombBackwardErrorTruncated D T N s t Z)
      (productLaw f s N)

/-- (1a) The windowed measurability holds, as a consequence of the soft-interval
measurability `exactCoulombTruncatedMeasurable_soft`. -/
theorem ecr_truncatedMeasurable_proof
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ecr_TruncatedMeasurable D T := by
  filter_upwards [exactCoulombTruncatedMeasurable_soft D hTpos hT] with N hN
  intro s hs t ht
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, ht.2.trans hT⟩
  exact hN s hs t ht0

/-- (1b) Chaining reduction with the windowed measurability predicate.  The error
is replaced by its clamp `t ↦ E (projIcc s T _ t)`, which agrees with `E` on
`[s, T]`, is measurable at every real time, and is continuous on `[s, T]`. -/
theorem ecr_truncatedL2_reduction
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hzero : ExactCoulombTruncatedSelfZero D T)
    (hcont : ExactCoulombTruncatedContinuity D T)
    (hmeas : ecr_TruncatedMeasurable D T)
    (hinc : ExactCoulombTruncatedIncrementBound D T) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        exactCoulombBackwardErrorTruncatedL2 D T N s ≤
          ENNReal.ofReal (C * exactCoulombErrorFactorLog σ N k) := by
  obtain ⟨C₁, k₁, hC1, hinc⟩ := hinc
  obtain ⟨Cσ, hCσ0, hCσ⟩ := sqrtL_log_ratio_bound hTpos D.base.hσ0
  refine ⟨10 * Cσ * C₁, k₁ + 1, ?_, ?_⟩
  · positivity
  · filter_upwards [hzero, hcont, hmeas, hinc, eventually_ge_atTop 2] with
      N hzeroN hcontN hmeasN hincN hN2
    intro s hs
    have hNpos : 0 < N := by omega
    have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    set d : ℝ := softCutoffScale σ N with hddef
    set F : ℝ := exactCoulombErrorFactor σ N with hFdef
    set A : ℝ := C₁ * (1 + Real.log (N : ℝ)) ^ k₁ * F with hAdef
    have hF0 : 0 ≤ F := exactCoulombErrorFactor_nonneg σ N
    have hpow0 : 0 ≤ (1 + Real.log (N : ℝ)) ^ k₁ :=
      pow_nonneg (one_add_log_nat_nonneg N) k₁
    have hA0 : 0 ≤ A := by rw [hAdef]; positivity
    have hL0 : 0 ≤ T - s := by linarith [hs.2]
    set L : ℝ := T - s with hLdef
    have hsT : s ≤ T := hs.2
    have hp : Continuous (fun t : ℝ => (Set.projIcc s T hsT t : ℝ)) :=
      continuous_subtypeVal.comp continuous_projIcc
    have hmaps : Set.MapsTo (fun t : ℝ => (Set.projIcc s T hsT t : ℝ))
        (Set.Icc s T) (Set.Icc s T) := fun t _ => (Set.projIcc s T hsT t).2
    have hz' : ∀ Z : Config N,
        exactCoulombBackwardErrorTruncated D T N s (Set.projIcc s T hsT s : ℝ) Z = 0 := by
      intro Z
      rw [Set.projIcc_left]
      exact hzeroN s hs Z
    have hc' : ∀ Z : Config N, ContinuousOn
        (fun t : ℝ => exactCoulombBackwardErrorTruncated D T N s
          (Set.projIcc s T hsT t : ℝ) Z) (Set.Icc s T) :=
      fun Z => (hcontN s hs Z).comp hp.continuousOn hmaps
    have hm' : ∀ t : ℝ, AEMeasurable (fun Z : Config N =>
        exactCoulombBackwardErrorTruncated D T N s (Set.projIcc s T hsT t : ℝ) Z)
        (productLaw f s N) :=
      fun t => hmeasN s hs _ (Set.projIcc s T hsT t).2
    have hinc' : ∀ t t' : ℝ, s ≤ t → t ≤ t' → t' ≤ T →
        ∫⁻ Z : Config N, ENNReal.ofReal ((exactCoulombBackwardErrorTruncated D T N s
            (Set.projIcc s T hsT t' : ℝ) Z -
          exactCoulombBackwardErrorTruncated D T N s
            (Set.projIcc s T hsT t : ℝ) Z) ^ 2) ∂(productLaw f s N) ≤
        ENNReal.ofReal ((A * min (Real.sqrt (t' - t))
          ((t' - t) / Real.sqrt d)) ^ 2) := by
      intro t t' ht1 ht2 ht3
      have ht : t ∈ Set.Icc s T := ⟨ht1, ht2.trans ht3⟩
      have ht' : t' ∈ Set.Icc s T := ⟨ht1.trans ht2, ht3⟩
      have p1 : (Set.projIcc s T hsT t : ℝ) = t := by
        rw [Set.projIcc_of_mem hsT ht]
      have p2 : (Set.projIcc s T hsT t' : ℝ) = t' := by
        rw [Set.projIcc_of_mem hsT ht']
      rw [p1, p2]
      have h := hincN s hs t ht t' ⟨ht2, ht3⟩
      simpa [A, F, d, hAdef, hFdef, hddef] using h
    have hD : ∀ K : ℕ,
        (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k) *
          min (Real.sqrt (dyadLen (T - s) k))
            (dyadLen (T - s) k / Real.sqrt d)) ≤
          10 * Real.sqrt L * (1 + |Real.log (L / d)|) := by
      intro K
      have := dyadic_weighted_sum_le_nonneg hL0 hdpos K
      simpa [L, d] using this
    have hmain := dyadic_terminalSup_l2_le
      (fun Z : Config N => fun t : ℝ =>
        exactCoulombBackwardErrorTruncated D T N s (Set.projIcc s T hsT t : ℝ) Z)
      hsT hdpos hA0 hz' hc' hm' hinc' hD
    have hsup : ∀ Z : Config N,
        sSup (Set.range fun t : Set.Icc s T =>
          ENNReal.ofReal |exactCoulombBackwardErrorTruncated D T N s
            (Set.projIcc s T hsT (t : ℝ) : ℝ) Z|) =
        sSup (Set.range fun t : Set.Icc s T =>
          ENNReal.ofReal |exactCoulombBackwardErrorTruncated D T N s (t : ℝ) Z|) := by
      intro Z
      congr 1
      apply congrArg Set.range
      funext t
      rw [Set.projIcc_of_mem hsT t.2]
    have hmain' := hmain
    simp only [hsup] at hmain'
    -- translate to the `L²` norm and the frozen error factor
    have hF_L2 : exactCoulombBackwardErrorTruncatedL2 D T N s ≤
        ENNReal.ofReal (A * (10 * Real.sqrt L * (1 + |Real.log (L / d)|))) := by
      unfold exactCoulombBackwardErrorTruncatedL2
        exactCoulombBackwardErrorTruncatedSquaredL2
        exactCoulombBackwardErrorTruncatedInnerSup
      have hnn : 0 ≤ A * (10 * Real.sqrt L * (1 + |Real.log (L / d)|)) := by
        have : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
        have : 0 ≤ 1 + |Real.log (L / d)| := by
          have := abs_nonneg (Real.log (L / d)); linarith
        positivity
      calc (∫⁻ Z : Config N, (sSup (Set.range fun r : Set.Icc s T =>
              ENNReal.ofReal |exactCoulombBackwardErrorTruncated D T N s r.1 Z|)) ^ 2
              ∂(productLaw f s N)) ^ ((1 : ℝ) / 2)
          ≤ (ENNReal.ofReal ((A * (10 * Real.sqrt L * (1 + |Real.log (L / d)|))) ^ 2)) ^
              ((1 : ℝ) / 2) := by
            apply ENNReal.rpow_le_rpow
            · simpa [mul_assoc] using hmain'
            · norm_num
        _ = ENNReal.ofReal (A * (10 * Real.sqrt L * (1 + |Real.log (L / d)|))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hnn 2) (by norm_num)]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
            norm_num
    refine hF_L2.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hratio := hCσ N hN2 L hL0 (by rw [hLdef]; linarith [hs.1])
    have hlog1 : 1 ≤ 1 + Real.log (N : ℝ) := by
      have hlogN0 : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      linarith
    calc A * (10 * Real.sqrt L * (1 + |Real.log (L / d)|))
        = 10 * (C₁ * (1 + Real.log (N : ℝ)) ^ k₁ * F) *
            (Real.sqrt L * (1 + |Real.log (L / d)|)) := by
          rw [hAdef]; ring
      _ ≤ 10 * (C₁ * (1 + Real.log (N : ℝ)) ^ k₁ * F) *
            (Cσ * (1 + Real.log (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_left hratio
          have : 0 ≤ C₁ * (1 + Real.log (N : ℝ)) ^ k₁ * F := by positivity
          positivity
      _ = (10 * Cσ * C₁) * (1 + Real.log (N : ℝ)) ^ (k₁ + 1) * F := by
          rw [pow_succ]
          ring
      _ = (10 * Cσ * C₁) * exactCoulombErrorFactorLog σ N (k₁ + 1) := by
          rw [exactCoulombErrorFactorLog]
          simp [hFdef]
          ring

/-- (1c) Closing theorem with the windowed measurability proved by (1a); the
input `hTMeas` of `exactCoulomb_identity_of_explicit_inputs` is removed. -/
theorem ecr_identity_of_explicit_inputs
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hFTC : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPkernelPathFTC D t N)
    (hSplit : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPairingSplit D t N)
    (hQint : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombQuadraticPathIntegrable D t N)
    (hZero : ExactCoulombTruncatedSelfZero D T)
    (hCont : ExactCoulombTruncatedContinuity D T)
    (hInc : ExactCoulombTruncatedIncrementBound D T)
    (hRes : ExactCoulombDiscNonPairingBound D T)
    (hQuadTruncSup : ExactCoulombTruncatedQuadraticSupBound D T)
    (hQuadDiscSup : ExactCoulombDiscardedQuadraticSupBound D T)
    (hInts : ∀ᶠ N : ℕ in atTop, EcGlobalPathIntegrable D T N)
    (hJointMeas : ∀ᶠ N : ℕ in atTop, Measurable (fun p : Config N × ℝ =>
      (if exactCoulombLambda (D.S N) f p.2 p.1 ≤
          ecGammaStar σ * Real.log (N : ℝ)
        then ecGlobalEnvelope D T N p.2 (D.S N p.2 p.1) else 0)))
    (hTermMeas : ∀ᶠ N : ℕ in atTop, EcGlobalTermMeasurable D T N) :
    ∃ γ : ℝ, 0 < γ ∧ ExactCoulombStoppedRemainderSmall D T γ := by
  have hL2 := ecr_truncatedL2_reduction D hTpos hT hZero hCont
    (ecr_truncatedMeasurable_proof D hTpos hT) hInc
  exact exactCoulomb_identity_of_L2_and_nonPairing D hTpos hT hFTC hSplit hQint hL2 hRes
    hQuadTruncSup hQuadDiscSup hInts hJointMeas hTermMeas

/-- (1c') Closing theorem with the pairing split and self-zero inputs also
discharged, as in `exactCoulomb_identity_of_explicit_inputs'`. -/
theorem ecr_identity_of_inputs
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hFTC : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPkernelPathFTC D t N)
    (hQint : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombQuadraticPathIntegrable D t N)
    (hCont : ExactCoulombTruncatedContinuity D T)
    (hInc : ExactCoulombTruncatedIncrementBound D T)
    (hRes : ExactCoulombDiscNonPairingBound D T)
    (hQuadTruncSup : ExactCoulombTruncatedQuadraticSupBound D T)
    (hQuadDiscSup : ExactCoulombDiscardedQuadraticSupBound D T)
    (hInts : ∀ᶠ N : ℕ in atTop, EcGlobalPathIntegrable D T N)
    (hJointMeas : ∀ᶠ N : ℕ in atTop, Measurable (fun p : Config N × ℝ =>
      (if exactCoulombLambda (D.S N) f p.2 p.1 ≤
          ecGammaStar σ * Real.log (N : ℝ)
        then ecGlobalEnvelope D T N p.2 (D.S N p.2 p.1) else 0)))
    (hTermMeas : ∀ᶠ N : ℕ in atTop, EcGlobalTermMeasurable D T N) :
    ∃ γ : ℝ, 0 < γ ∧ ExactCoulombStoppedRemainderSmall D T γ := by
  have hSplit : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombPairingSplit D t N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro t ht
    exact exactCoulombPairingSplit_proof D hN ht.1 (ht.2.trans hT)
  have hZero : ExactCoulombTruncatedSelfZero D T :=
    exactCoulombTruncatedSelfZero_proof D hTpos hT
  exact ecr_identity_of_explicit_inputs D hTpos hT hFTC hSplit hQint hZero hCont
    hInc hRes hQuadTruncSup hQuadDiscSup hInts hJointMeas hTermMeas

end RieszChaos.ProofsB
