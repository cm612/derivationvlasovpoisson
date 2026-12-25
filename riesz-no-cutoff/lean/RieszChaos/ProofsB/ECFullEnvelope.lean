module

public import RieszChaos.ProofsB.ECAssembly

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Terminal-supremum `L¹` bound for the truncated quadratic pair average. -/
def ExactCoulombTruncatedQuadraticSupBound
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
    (∫⁻ Z : Config N,
        sSup (Set.range fun t : Set.Icc s T =>
          ENNReal.ofReal
            |pairKernelAverage
              (exactCoulombBackwardTruncatedQuadraticKernel D N s t.1) Z|)
        ∂(productLaw f s N)) ≤
      ENNReal.ofReal (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N))

/-- Terminal-supremum `L¹` bound for the discarded quadratic pair average. -/
def ExactCoulombDiscardedQuadraticSupBound
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
    (∫⁻ Z : Config N,
        sSup (Set.range fun t : Set.Icc s T =>
          ENNReal.ofReal
            |pairKernelAverage
              (exactCoulombBackwardDiscardedQuadraticKernel D N s t.1) Z|)
        ∂(productLaw f s N)) ≤
      ENNReal.ofReal (C * exactTruncationScale N / softCutoffScale σ N)

/-- Terminal supremum of the discarded quadratic pair average. -/
noncomputable def ecQuadDiscSup
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) (s : ℝ) (Z : Config N) :
    ENNReal :=
  sSup (Set.range fun t : Set.Icc s T =>
    ENNReal.ofReal
      |pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t.1) Z|)

/-- Terminal supremum of the truncated quadratic pair average. -/
noncomputable def ecQuadTruncSup
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) (s : ℝ) (Z : Config N) :
    ENNReal :=
  sSup (Set.range fun t : Set.Icc s T =>
    ENNReal.ofReal
      |pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t.1) Z|)

/-- Uniform-in-terminal-time envelope for the stopped exact-Coulomb remainder. -/
noncomputable def ecGlobalEnvelope
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) (s : ℝ) (Z : Config N) :
    ENNReal :=
  (((ENNReal.ofReal |exactCoulombOneParticleTerm D N s Z| +
      exactCoulombBackwardErrorTruncatedInnerSup D T N s Z) +
      exactCoulombBackwardErrorDiscInnerSup D T N s Z) +
    ecQuadDiscSup D T N s Z) + ecQuadTruncSup D T N s Z

/-- Horizon-independence of the exact backward errors at interior times. -/
def EcHorizonCompatible
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioo (0 : ℝ) t, ∀ u ∈ Set.Icc s t,
    ∀ Z : Config N,
      exactCoulombBackwardErrorTruncated D t N s u Z =
        exactCoulombBackwardErrorTruncated D T N s u Z ∧
      exactCoulombBackwardErrorDisc D t N s u Z =
        exactCoulombBackwardErrorDisc D T N s u Z

/-- Pathwise interval integrability at all horizons `t ∈ (0,T]`. -/
def EcGlobalPathIntegrable
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) T, EcFixedPathIntegrable D t N

/-- Measurability of the three non-automatic pieces of the global envelope at
fixed `s`.  (The one-particle term and the discarded quadratic terminal
supremum are measurable by `measurable_exactCoulombOneParticleTerm` and
`ecQuadDiscSup_measurable`, so they are not listed.) -/
def EcGlobalTermMeasurable
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) T,
    Measurable (fun y : Config N =>
      exactCoulombBackwardErrorTruncatedInnerSup D T N s y) ∧
    Measurable (fun y : Config N =>
      exactCoulombBackwardErrorDiscInnerSup D T N s y) ∧
    Measurable (fun y : Config N => ecQuadTruncSup D T N s y)

/-- **Global pathwise envelope bound.** Up to the first passage at horizon `T`,
the residual at any terminal time `t ∈ (0,T]` is bounded by the time integral
of the global envelope along the exact flow. -/
lemma ec_pointwise_global_envelope_bound
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (hN : 1 ≤ N)
    {T : ℝ} (hTpos : 0 < T) (hTT0 : T ≤ T0) {γ : ℝ}
    (hHorizon : EcHorizonCompatible D T N)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T)
    (hTel : ExactCoulombBackwardTelescopes D t N)
    {Z0 : Config N} (hZ : IsCollisionFree Z0)
    (hτ : t ≤ softFirstPassage
        (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
        (γ * Real.log (N : ℝ)) T)
    (hInts : EcFixedPathIntegrable D t N) :
    ENNReal.ofReal
        |exactCoulombLambda (D.S N) f t Z0 - exactCoulombRHS D N t Z0| ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) T,
        (if s ≤ softFirstPassage
            (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
            (γ * Real.log (N : ℝ)) T
          then ecGlobalEnvelope D T N s (D.S N s Z0) else 0)
        ∂(volume : Measure ℝ) := by
  have htT0 : t ≤ T0 := htT.trans hTT0
  have hpoints := ec_pointwise_envelope_bound D N hN ht0 htT0 hTel hZ
    (hInts Z0 hZ).1 (hInts Z0 hZ).2.1 (hInts Z0 hZ).2.2.1 (hInts Z0 hZ).2.2.2
  refine hpoints.trans ?_
  -- compare the fixed-terminal envelope on `(0,t]` with the global envelope
  have h1 : (∫⁻ s in Set.Ioc (0 : ℝ) t,
        ecFixedEnvelope D t N s (D.S N s Z0) ∂(volume : Measure ℝ)) ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) t,
        ecGlobalEnvelope D T N s (D.S N s Z0) ∂(volume : Measure ℝ) := by
    refine lintegral_mono_ae ?_
    have hnull : (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t)
        {s : ℝ | ¬ s ≠ t} = 0 := by
      have h0 : (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t) ({t} : Set ℝ) = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton t)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton t)
      simpa using h0
    filter_upwards [ae_iff.mpr hnull, ae_restrict_mem measurableSet_Ioc] with s hne hs
    have hst : s < t := lt_of_le_of_ne hs.2 hne
    have hmemt : t ∈ Set.Icc s T := ⟨hst.le, htT⟩
    have hstInner : s ∈ Set.Ioc (0 : ℝ) t := hs
    have hEq1 := (hHorizon t ⟨ht0, htT⟩ s ⟨hs.1, hst⟩ t
      ⟨hst.le, le_rfl⟩ (D.S N s Z0)).1
    have hEq2 := (hHorizon t ⟨ht0, htT⟩ s ⟨hs.1, hst⟩ t
      ⟨hst.le, le_rfl⟩ (D.S N s Z0)).2
    have hEtr_le : exactCoulombBackwardErrorTruncatedInnerSup D t N s (D.S N s Z0) ≤
        exactCoulombBackwardErrorTruncatedInnerSup D T N s (D.S N s Z0) := by
      refine sSup_le ?_
      rintro y ⟨u, rfl⟩
      have hu_s : s ≤ u.1 := u.2.1
      have hu_t : u.1 ≤ t := u.2.2
      have huI : u.1 ∈ Set.Icc s T := ⟨hu_s, hu_t.trans htT⟩
      have hEq := (hHorizon t ⟨ht0, htT⟩ s ⟨hs.1, hst⟩ u.1 ⟨hu_s, hu_t⟩
        (D.S N s Z0)).1
      have hle := le_sSup (s := Set.range fun v : Set.Icc s T =>
        ENNReal.ofReal |exactCoulombBackwardErrorTruncated D T N s v.1 (D.S N s Z0)|)
        ⟨⟨u.1, huI⟩, rfl⟩
      simpa [exactCoulombBackwardErrorTruncatedInnerSup, hEq] using hle
    have hEdisc_le : exactCoulombBackwardErrorDiscInnerSup D t N s (D.S N s Z0) ≤
        exactCoulombBackwardErrorDiscInnerSup D T N s (D.S N s Z0) := by
      refine sSup_le ?_
      rintro y ⟨u, rfl⟩
      have hu_s : s ≤ u.1 := u.2.1
      have hu_t : u.1 ≤ t := u.2.2
      have huI : u.1 ∈ Set.Icc s T := ⟨hu_s, hu_t.trans htT⟩
      have hEq := (hHorizon t ⟨ht0, htT⟩ s ⟨hs.1, hst⟩ u.1 ⟨hu_s, hu_t⟩
        (D.S N s Z0)).2
      have hle := le_sSup (s := Set.range fun v : Set.Icc s T =>
        ENNReal.ofReal |exactCoulombBackwardErrorDisc D T N s v.1 (D.S N s Z0)|)
        ⟨⟨u.1, huI⟩, rfl⟩
      simpa [exactCoulombBackwardErrorDiscInnerSup, hEq] using hle
    have hQd_le : ENNReal.ofReal |pairKernelAverage
          (exactCoulombBackwardDiscardedQuadraticKernel D N s t) (D.S N s Z0)| ≤
        ecQuadDiscSup D T N s (D.S N s Z0) := by
      unfold ecQuadDiscSup
      exact le_sSup ⟨⟨t, hmemt⟩, rfl⟩
    have hQt_le : ENNReal.ofReal |pairKernelAverage
          (exactCoulombBackwardTruncatedQuadraticKernel D N s t) (D.S N s Z0)| ≤
        ecQuadTruncSup D T N s (D.S N s Z0) := by
      unfold ecQuadTruncSup
      exact le_sSup ⟨⟨t, hmemt⟩, rfl⟩
    dsimp [ecFixedEnvelope, ecGlobalEnvelope]
    exact add_le_add
      (add_le_add (add_le_add (add_le_add le_rfl hEtr_le) hEdisc_le) hQd_le) hQt_le
  have h2 : (∫⁻ s in Set.Ioc (0 : ℝ) t,
        ecGlobalEnvelope D T N s (D.S N s Z0) ∂(volume : Measure ℝ)) ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) T,
        (if s ≤ softFirstPassage
            (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
            (γ * Real.log (N : ℝ)) T
          then ecGlobalEnvelope D T N s (D.S N s Z0) else 0)
        ∂(volume : Measure ℝ) := by
    have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc (0 : ℝ) T :=
      Set.Ioc_subset_Ioc_right htT
    have hτsub : Set.Ioc (0 : ℝ) t ⊆
        Set.Ioc (0 : ℝ) T ∩ {s : ℝ | s ≤ softFirstPassage
            (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
            (γ * Real.log (N : ℝ)) T} := by
      intro s hs
      refine ⟨hsub hs, ?_⟩
      exact le_trans hs.2 hτ
    have hmono1 : (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ecGlobalEnvelope D T N s (D.S N s Z0) ∂(volume : Measure ℝ)) ≤
        ∫⁻ s in Set.Ioc (0 : ℝ) T ∩ {s : ℝ | s ≤ softFirstPassage
            (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
            (γ * Real.log (N : ℝ)) T},
          ecGlobalEnvelope D T N s (D.S N s Z0) ∂(volume : Measure ℝ) :=
      lintegral_mono_set hτsub
    have hind : (∫⁻ s in Set.Ioc (0 : ℝ) T ∩ {s : ℝ | s ≤ softFirstPassage
            (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
            (γ * Real.log (N : ℝ)) T},
          ecGlobalEnvelope D T N s (D.S N s Z0) ∂(volume : Measure ℝ)) =
        ∫⁻ s in Set.Ioc (0 : ℝ) T,
          (if s ≤ softFirstPassage
              (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
              (γ * Real.log (N : ℝ)) T
            then ecGlobalEnvelope D T N s (D.S N s Z0) else 0)
          ∂(volume : Measure ℝ) := by
      set c : ℝ := softFirstPassage
        (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
        (γ * Real.log (N : ℝ)) T
      have hmeasB : MeasurableSet {s : ℝ | s ≤ c} := measurableSet_Iic
      rw [inter_comm, ← setLIntegral_indicator (t := Set.Ioc (0 : ℝ) T) hmeasB
        (fun s : ℝ => ecGlobalEnvelope D T N s (D.S N s Z0))]
      exact lintegral_congr fun s => by
        by_cases hs : s ≤ c <;> simp [Set.indicator, hs]
    exact hmono1.trans (le_of_eq hind)
  exact h1.trans h2

/-- At an interior point, `derivWithin` over the soft time interval does not
depend on the horizon. -/
private lemma derivWithin_softTimeInterval_eq {t T s : ℝ}
    (hs0 : 0 < s) (hst : s < t) (htT : t ≤ T) (g : ℝ → ℝ) :
    derivWithin g (softTimeInterval t) s = derivWithin g (softTimeInterval T) s := by
  have h1 : softTimeInterval t ∈ 𝓝 s :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hs0, hst⟩)
      (fun x hx => ⟨hx.1.le, hx.2.le⟩)
  have h2 : softTimeInterval T ∈ 𝓝 s :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hs0, hst.trans_le htT⟩)
      (fun x hx => ⟨hx.1.le, hx.2.le⟩)
  rw [derivWithin_of_mem_nhds h1, derivWithin_of_mem_nhds h2]

private lemma ec_freeTransportTerm_horizon_eq
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t T s u : ℝ}
    (hs0 : 0 < s) (hst : s < t) (htT : t ≤ T) (Z : Config N) :
    exactCoulombFreeTransportTerm D t N s u Z =
      exactCoulombFreeTransportTerm D T N s u Z := by
  unfold exactCoulombFreeTransportTerm
  simp only [derivWithin_softTimeInterval_eq hs0 hst htT]

private lemma ec_backwardError_horizon_eq
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t T s u : ℝ}
    (hs0 : 0 < s) (hst : s < t) (htT : t ≤ T) (Z : Config N) :
    exactCoulombBackwardError D t N s u Z =
      exactCoulombBackwardError D T N s u Z := by
  unfold exactCoulombBackwardError softTransportDerivative
  simp only [derivWithin_softTimeInterval_eq hs0 hst htT]

private lemma ec_backwardErrorTruncated_horizon_eq
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t T s u : ℝ}
    (hs0 : 0 < s) (hst : s < t) (htT : t ≤ T) (Z : Config N) :
    exactCoulombBackwardErrorTruncated D t N s u Z =
      exactCoulombBackwardErrorTruncated D T N s u Z := by
  unfold exactCoulombBackwardErrorTruncated exactCoulombTruncatedTransportOperator
  rw [ec_freeTransportTerm_horizon_eq D N hs0 hst htT Z]

/-- **Horizon compatibility is automatic**: for interior times `0 < s < t ≤ T`,
the truncated and discarded backward errors do not depend on the horizon. -/
theorem ecHorizonCompatible_proof
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) :
    EcHorizonCompatible D T N := by
  intro t ht s hs u hu Z
  have htT : t ≤ T := ht.2
  have hs0 : 0 < s := hs.1
  have hst : s < t := hs.2
  refine ⟨?_, ?_⟩
  · rw [ec_backwardErrorTruncated_horizon_eq D N hs0 hst htT Z]
  · unfold exactCoulombBackwardErrorDisc
    rw [ec_backwardError_horizon_eq D N hs0 hst htT Z,
      ec_backwardErrorTruncated_horizon_eq D N hs0 hst htT Z]

/-- Measurability in the configuration of the discarded quadratic terminal
supremum (re-exported from `exactCoulombDiscQuadraticInnerSup_measurable`). -/
lemma ecQuadDiscSup_measurable
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Measurable (fun y : Config N => ecQuadDiscSup D T N s y) :=
  exactCoulombDiscQuadraticInnerSup_measurable D hT hN hs

/-- Measurability of the empirical one-particle score-field term in the
configuration. -/
lemma measurable_exactCoulombOneParticleTerm
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N => exactCoulombOneParticleTerm D N s Z) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hψ : Continuous (fun z : Phase => velocityScore f s z) :=
    continuous_velocityScore_of_softBoundedLipschitz hf.score_boundedLipschitz hs
  have hE : Continuous (fun x : Pos => rieszField 2 f s x) :=
    continuous_rieszField_fixed_soft hf hs
  have hpos : Continuous (fun z : Phase => position z) := continuous_fst
  have hinner : Continuous (fun z : Phase =>
      inner ℝ (velocityScore f s z) (rieszField 2 f s (position z))) :=
    hψ.inner (hE.comp hpos)
  unfold exactCoulombOneParticleTerm
  have hsum : Measurable (fun Z : Config N =>
      ∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
        (rieszField 2 f s (position (Z i)))) := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact hinner.measurable.comp (measurable_pi_apply i)
  exact measurable_const.mul hsum

end RieszChaos.ProofsB
