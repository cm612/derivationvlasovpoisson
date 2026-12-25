module

public import RieszChaos.ProofsB.ECTelescoping
public import RieszChaos.ProofsB.ECStoppedMeasure
public import RieszChaos.ProofsB.ECOneParticle
public import RieszChaos.ProofsB.ECDiscardedQuadratic
public import RieszChaos.ProofsB.ECRate
public import RieszChaos.ProofsB.M2TruncatedL2Reduction

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Fixed-terminal envelope for the residual at terminal time `t`. -/
noncomputable def ecFixedEnvelope
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (t : ℝ) (N : ℕ) (s : ℝ) (Z : Config N) :
    ENNReal :=
  ((ENNReal.ofReal |exactCoulombOneParticleTerm D N s Z| +
      exactCoulombBackwardErrorTruncatedInnerSup D t N s Z) +
      exactCoulombBackwardErrorDiscInnerSup D t N s Z) +
    ENNReal.ofReal
      |pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t) Z| +
    ENNReal.ofReal
      |pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z|

/-- For a nonnegative real function, the Bochner integral is bounded by the
corresponding Lebesgue lintegral (including the nonintegrable junk case). -/
lemma ofReal_integral_le_lintegral_ofReal_nonneg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases h : Integrable g μ
  · rw [ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall hg0)]
  · rw [integral_undef h, ENNReal.ofReal_zero]
    exact zero_le

/-- **Pathwise envelope bound.** For a collision-free initial configuration,
the residual at terminal time `t` is bounded by the space-time lintegral of
the fixed-terminal envelope along the exact particle flow. -/
lemma ec_pointwise_envelope_bound
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (hN : 1 ≤ N)
    {t : ℝ} (ht0 : 0 < t) (htT0 : t ≤ T0)
    (hTel : ExactCoulombBackwardTelescopes D t N)
    {Z0 : Config N} (hZ : IsCollisionFree Z0)
    (hEtrInt : IntervalIntegrable (fun s : ℝ =>
      exactCoulombBackwardErrorTruncated D t N s t (D.S N s Z0)) volume 0 t)
    (hEdiscInt : IntervalIntegrable (fun s : ℝ =>
      exactCoulombBackwardErrorDisc D t N s t (D.S N s Z0)) volume 0 t)
    (hQdiscInt : IntervalIntegrable (fun s : ℝ =>
      pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t)
        (D.S N s Z0)) volume 0 t)
    (hQtruncInt : IntervalIntegrable (fun s : ℝ =>
      pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t)
        (D.S N s Z0)) volume 0 t) :
    ENNReal.ofReal
        |exactCoulombLambda (D.S N) f t Z0 - exactCoulombRHS D N t Z0| ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) t,
        ecFixedEnvelope D t N s (D.S N s Z0) ∂(volume : Measure ℝ) := by
  have hres := exactCoulomb_residual_formula_of_telescopes D hN ht0 htT0 hTel hZ
  have hEsplit : ∀ s : ℝ,
      exactCoulombBackwardError D t N s t (D.S N s Z0) =
        exactCoulombBackwardErrorTruncated D t N s t (D.S N s Z0) +
          exactCoulombBackwardErrorDisc D t N s t (D.S N s Z0) := fun s =>
    exactCoulombBackwardError_eq_truncated_add_disc D t N s t (D.S N s Z0)
  have htT0mem : t ∈ softTimeInterval T0 := ⟨ht0.le, htT0⟩
  have hQsplit : ∀ s ∈ Set.Icc (0 : ℝ) t,
      pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s t)
          (D.S N s Z0) =
        - (pairKernelAverage
              (exactCoulombBackwardDiscardedQuadraticKernel D N s t)
              (D.S N s Z0) +
            pairKernelAverage
              (exactCoulombBackwardTruncatedQuadraticKernel D N s t)
              (D.S N s Z0)) := by
    intro s hs
    have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans htT0⟩
    refine pairKernelAverage_quadratic_split D N s t (D.S N s Z0) ?_
    intro i j hij
    exact ⟨exactCoulomb_quadraticIntegrableOn_discarded D hN hsT0 htT0mem
        (D.S N s Z0 i) (D.S N s Z0 j),
      exactCoulomb_quadraticIntegrableOn_truncated D hN hsT0 htT0mem
        (D.S N s Z0 i) (D.S N s Z0 j)⟩
  have hIcc_uIcc : Set.uIcc (0 : ℝ) t = Set.Icc (0 : ℝ) t :=
    Set.uIcc_of_le ht0.le
  have hEint : (∫ s in (0 : ℝ)..t,
        exactCoulombBackwardError D t N s t (D.S N s Z0)) =
      (∫ s in (0 : ℝ)..t,
        exactCoulombBackwardErrorTruncated D t N s t (D.S N s Z0)) +
      (∫ s in (0 : ℝ)..t,
        exactCoulombBackwardErrorDisc D t N s t (D.S N s Z0)) := by
    have hfun : (fun s : ℝ => exactCoulombBackwardError D t N s t (D.S N s Z0)) =
        fun s => exactCoulombBackwardErrorTruncated D t N s t (D.S N s Z0) +
          exactCoulombBackwardErrorDisc D t N s t (D.S N s Z0) := by
      funext s; exact hEsplit s
    rw [hfun]
    exact intervalIntegral.integral_add hEtrInt hEdiscInt
  have hQint : (∫ s in (0 : ℝ)..t,
        pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s t)
          (D.S N s Z0)) =
      - ((∫ s in (0 : ℝ)..t,
          pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t)
            (D.S N s Z0)) +
        ∫ s in (0 : ℝ)..t,
          pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t)
            (D.S N s Z0)) := by
    have hcongr : (∫ s in (0 : ℝ)..t,
          pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s t)
            (D.S N s Z0)) =
        ∫ s in (0 : ℝ)..t, - (pairKernelAverage
              (exactCoulombBackwardDiscardedQuadraticKernel D N s t)
              (D.S N s Z0) +
            pairKernelAverage
              (exactCoulombBackwardTruncatedQuadraticKernel D N s t)
              (D.S N s Z0)) := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [hIcc_uIcc] at hs
      exact hQsplit s hs
    rw [hcongr, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_add hQdiscInt hQtruncInt]
  -- Now assemble the real absolute-value estimate.
  let op : ℝ → ℝ := fun s => (N : ℝ)⁻¹ * ∑ i : Fin N,
    inner ℝ (velocityScore f s ((D.S N s Z0) i))
      (rieszField 2 f s (position ((D.S N s Z0) i)))
  let eTr : ℝ → ℝ := fun s =>
    exactCoulombBackwardErrorTruncated D t N s t (D.S N s Z0)
  let eDisc : ℝ → ℝ := fun s =>
    exactCoulombBackwardErrorDisc D t N s t (D.S N s Z0)
  let qDisc : ℝ → ℝ := fun s =>
    pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t)
      (D.S N s Z0)
  let qTrunc : ℝ → ℝ := fun s =>
    pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t)
      (D.S N s Z0)
  let g : ℝ → ℝ := fun s => |op s| + |eTr s| + |eDisc s| + |qDisc s| + |qTrunc s|
  have hop_cont : ContinuousOn (fun s : ℝ => op s) (Set.Icc (0 : ℝ) t) :=
    (continuousOn_oneParticleTerm_along (T := t) D htT0 hZ).mono (fun s hs => ⟨hs.1, hs.2⟩)
  have hop_int : IntervalIntegrable op volume 0 t :=
    hop_cont.intervalIntegrable_of_Icc ht0.le
  have hE_abs : |∫ s in (0 : ℝ)..t,
        exactCoulombBackwardError D t N s t (D.S N s Z0)| ≤
      ∫ s in (0 : ℝ)..t, |eTr s| + |eDisc s| := by
    rw [hEint]
    calc |(∫ s in (0 : ℝ)..t, eTr s) + (∫ s in (0 : ℝ)..t, eDisc s)|
        ≤ |∫ s in (0 : ℝ)..t, eTr s| + |∫ s in (0 : ℝ)..t, eDisc s| := abs_add_le _ _
      _ ≤ (∫ s in (0 : ℝ)..t, |eTr s|) + (∫ s in (0 : ℝ)..t, |eDisc s|) :=
          add_le_add (intervalIntegral.abs_integral_le_integral_abs ht0.le)
            (intervalIntegral.abs_integral_le_integral_abs ht0.le)
      _ = ∫ s in (0 : ℝ)..t, (|eTr s| + |eDisc s|) := by
          rw [intervalIntegral.integral_add hEtrInt.abs hEdiscInt.abs]
  have hQ_abs : |∫ s in (0 : ℝ)..t,
        pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s t)
          (D.S N s Z0)| ≤
      ∫ s in (0 : ℝ)..t, |qDisc s| + |qTrunc s| := by
    rw [hQint]
    have hnegabs : abs (-((∫ s in (0 : ℝ)..t, qDisc s) + (∫ s in (0 : ℝ)..t, qTrunc s))) =
        abs ((∫ s in (0 : ℝ)..t, qDisc s) + (∫ s in (0 : ℝ)..t, qTrunc s)) := abs_neg _
    calc abs (-((∫ s in (0 : ℝ)..t, qDisc s) + (∫ s in (0 : ℝ)..t, qTrunc s)))
        = abs ((∫ s in (0 : ℝ)..t, qDisc s) + (∫ s in (0 : ℝ)..t, qTrunc s)) := hnegabs
      _ ≤ |∫ s in (0 : ℝ)..t, qDisc s| + |∫ s in (0 : ℝ)..t, qTrunc s| := abs_add_le _ _
      _ ≤ (∫ s in (0 : ℝ)..t, |qDisc s|) + (∫ s in (0 : ℝ)..t, |qTrunc s|) :=
          add_le_add (intervalIntegral.abs_integral_le_integral_abs ht0.le)
            (intervalIntegral.abs_integral_le_integral_abs ht0.le)
      _ = ∫ s in (0 : ℝ)..t, (|qDisc s| + |qTrunc s|) := by
          rw [intervalIntegral.integral_add hQdiscInt.abs hQtruncInt.abs]
  have hres_abs : |exactCoulombLambda (D.S N) f t Z0 - exactCoulombRHS D N t Z0| ≤
      ∫ s in (0 : ℝ)..t, g s := by
    rw [hres]
    have h1 : |(∫ s in (0 : ℝ)..t, op s) - (∫ s in (0 : ℝ)..t,
          exactCoulombBackwardError D t N s t (D.S N s Z0)) -
        (∫ s in (0 : ℝ)..t,
          pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s t)
            (D.S N s Z0))| ≤
        |∫ s in (0 : ℝ)..t, op s| +
          |∫ s in (0 : ℝ)..t, exactCoulombBackwardError D t N s t (D.S N s Z0)| +
          |∫ s in (0 : ℝ)..t,
            pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s t)
              (D.S N s Z0)| := by
      have ha := abs_sub (∫ s in (0 : ℝ)..t, op s)
        (∫ s in (0 : ℝ)..t, exactCoulombBackwardError D t N s t (D.S N s Z0))
      have hb := abs_sub
        ((∫ s in (0 : ℝ)..t, op s) - (∫ s in (0 : ℝ)..t,
          exactCoulombBackwardError D t N s t (D.S N s Z0)))
        (∫ s in (0 : ℝ)..t,
          pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s t)
            (D.S N s Z0))
      linarith
    have hop_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := (0 : ℝ))
      (b := t) (f := op) ht0.le
    have htot : (∫ s in (0 : ℝ)..t, |op s|) +
        (∫ s in (0 : ℝ)..t, |eTr s| + |eDisc s|) +
        (∫ s in (0 : ℝ)..t, |qDisc s| + |qTrunc s|) =
        ∫ s in (0 : ℝ)..t, g s := by
      have hi1 : IntervalIntegrable (fun s : ℝ => |eTr s| + |eDisc s|) volume 0 t :=
        hEtrInt.abs.add hEdiscInt.abs
      have hi2 : IntervalIntegrable (fun s : ℝ => |qDisc s| + |qTrunc s|) volume 0 t :=
        hQdiscInt.abs.add hQtruncInt.abs
      have hi3 : IntervalIntegrable (fun s : ℝ => |op s|) volume 0 t := hop_int.abs
      rw [← intervalIntegral.integral_add hi3 hi1,
        ← intervalIntegral.integral_add (hi3.add hi1) hi2]
      congr 1
      funext s
      dsimp [g, op, eTr, eDisc, qDisc, qTrunc]
      ring
    linarith
  -- convert to lintegral and dominate by the envelope
  have hIoc : (∫ s in (0 : ℝ)..t, g s) =
      ∫ s in Set.Ioc (0 : ℝ) t, g s ∂(volume : Measure ℝ) :=
    intervalIntegral.integral_of_le ht0.le
  have hof := ofReal_integral_le_lintegral_ofReal_nonneg
    (μ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))
    (g := g) (fun s => by dsimp [g]; positivity)
  -- `hof` is now for the set integral; combine with `hres_abs`
  have hstep : ENNReal.ofReal
      (abs (exactCoulombLambda (D.S N) f t Z0 - exactCoulombRHS D N t Z0)) ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (g s) ∂(volume : Measure ℝ) := by
    have h1 : ENNReal.ofReal
        (abs (exactCoulombLambda (D.S N) f t Z0 - exactCoulombRHS D N t Z0)) ≤
        ENNReal.ofReal (∫ s, g s ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← hIoc]
      exact hres_abs
    have h2 : ENNReal.ofReal
        (∫ s, g s ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))) ≤
        ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (g s) ∂(volume : Measure ℝ) := by
      simpa using hof
    exact h1.trans h2
  refine hstep.trans ?_
  apply setLIntegral_mono' measurableSet_Ioc
  intro s hs
  have hst : s ≤ t := hs.2
  have hsIcc : s ∈ Set.Icc (0 : ℝ) t := ⟨hs.1.le, hst⟩
  have hmemt : t ∈ Set.Icc s t := ⟨hst, le_rfl⟩
  -- each summand is bounded by its envelope term
  have hEtr_le : ENNReal.ofReal |eTr s| ≤
      exactCoulombBackwardErrorTruncatedInnerSup D t N s (D.S N s Z0) := by
    dsimp [eTr]
    refine le_sSup ?_
    exact ⟨⟨t, hmemt⟩, rfl⟩
  have hEdisc_le : ENNReal.ofReal |eDisc s| ≤
      exactCoulombBackwardErrorDiscInnerSup D t N s (D.S N s Z0) := by
    dsimp [eDisc]
    refine le_sSup ?_
    exact ⟨⟨t, hmemt⟩, rfl⟩
  dsimp [g, ecFixedEnvelope]
  have h0 := ENNReal.ofReal_add (abs_nonneg (op s))
    (add_nonneg (abs_nonneg (eTr s))
      (add_nonneg (abs_nonneg (eDisc s))
        (add_nonneg (abs_nonneg (qDisc s)) (abs_nonneg (qTrunc s)))))
  have h1 := ENNReal.ofReal_add (abs_nonneg (eTr s))
    (add_nonneg (abs_nonneg (eDisc s))
      (add_nonneg (abs_nonneg (qDisc s)) (abs_nonneg (qTrunc s))))
  have h2 := ENNReal.ofReal_add (abs_nonneg (eDisc s))
    (add_nonneg (abs_nonneg (qDisc s)) (abs_nonneg (qTrunc s)))
  have h3 := ENNReal.ofReal_add (abs_nonneg (qDisc s)) (abs_nonneg (qTrunc s))
  rw [show |op s| + |eTr s| + |eDisc s| + |qDisc s| + |qTrunc s| =
      |op s| + (|eTr s| + (|eDisc s| + (|qDisc s| + |qTrunc s|))) by ring]
  rw [h0, h1, h2, h3]
  have hop_le : ENNReal.ofReal |op s| = ENNReal.ofReal
      |exactCoulombOneParticleTerm D N s (D.S N s Z0)| := by
    dsimp [op, exactCoulombOneParticleTerm]
  simp only [add_assoc]
  rw [hop_le]
  exact add_le_add le_rfl (add_le_add hEtr_le (add_le_add hEdisc_le (add_le_add le_rfl le_rfl)))

/-- Measurability of the five pieces of the fixed-terminal envelope. -/
def EcFixedEnvelopeMeasurable
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (t : ℝ) (N : ℕ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) t,
    Measurable (fun y : Config N => exactCoulombOneParticleTerm D N s y) ∧
    Measurable (fun y : Config N =>
      exactCoulombBackwardErrorTruncatedInnerSup D t N s y) ∧
    Measurable (fun y : Config N =>
      exactCoulombBackwardErrorDiscInnerSup D t N s y) ∧
    Measurable (fun y : Config N =>
      ENNReal.ofReal |pairKernelAverage
        (exactCoulombBackwardDiscardedQuadraticKernel D N s t) y|) ∧
    Measurable (fun y : Config N =>
      ENNReal.ofReal |pairKernelAverage
        (exactCoulombBackwardTruncatedQuadraticKernel D N s t) y|)

/-- Pathwise interval integrability requirements at a fixed terminal time. -/
def EcFixedPathIntegrable
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (t : ℝ) (N : ℕ) : Prop :=
  ∀ Z0 : Config N, IsCollisionFree Z0 →
    IntervalIntegrable (fun s : ℝ =>
        exactCoulombBackwardErrorTruncated D t N s t (D.S N s Z0)) volume 0 t ∧
    IntervalIntegrable (fun s : ℝ =>
        exactCoulombBackwardErrorDisc D t N s t (D.S N s Z0)) volume 0 t ∧
    IntervalIntegrable (fun s : ℝ =>
        pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t)
          (D.S N s Z0)) volume 0 t ∧
    IntervalIntegrable (fun s : ℝ =>
        pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t)
          (D.S N s Z0)) volume 0 t

/-- **Fixed-terminal stopped remainder.** Conditional on the truncated and
discarded terminal-supremum `L¹` bounds at horizon `t`, the residual at a
fixed terminal time `t ≤ T` is small up to the first passage at horizon `T`. -/
theorem exactCoulomb_fixedTimeSmall_of_inputs
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T t γ : ℝ}
    (ht0 : 0 < t) (htT : t ≤ T) (hTT0 : T ≤ T0)
    (hγ : 0 < γ) (hγδ : γ < min σ (1 / 6 - σ))
    (hTel : ∀ᶠ N : ℕ in atTop, ExactCoulombBackwardTelescopes D t N)
    (hTruncT : ExactCoulombTruncatedSupL1Bound D t)
    (hDiscT : ExactCoulombDiscardedSupL1Bound D t)
    (hInts : ∀ᶠ N : ℕ in atTop, EcFixedPathIntegrable D t N)
    (hJointMeas : ∀ᶠ N : ℕ in atTop, Measurable (fun p : Config N × ℝ =>
      (if exactCoulombLambda (D.S N) f p.2 p.1 ≤ γ * Real.log (N : ℝ)
        then ecFixedEnvelope D t N p.2 (D.S N p.2 p.1) else 0)))
    (hEnvYMeas : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) t,
      Measurable (fun y : Config N => ecFixedEnvelope D t N s y))
    (hTermMeas : ∀ᶠ N : ℕ in atTop, EcFixedEnvelopeMeasurable D t N)
    (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ =>
      initialProductLaw (f 0) N
        {Z0 : Config N |
          t ≤ softFirstPassage
              (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
              (γ * Real.log (N : ℝ)) T ∧
            ε < |exactCoulombLambda (D.S N) f t Z0 - exactCoulombRHS D N t Z0|})
      atTop (𝓝 0) := by
  intro ε hε
  have htT0 : t ≤ T0 := htT.trans hTT0
  obtain ⟨C1, hC10, hOneB⟩ := exactCoulomb_oneParticleL1Bound_proof D ht0 htT0
  obtain ⟨Ctr, ktr, hCtr0, hTrB⟩ := hTruncT
  obtain ⟨Cdisc, kdisc, hCdisc0, hDiscB⟩ := hDiscT
  obtain ⟨Cqt, hCqt0, hQtB⟩ :=
    exactCoulomb_truncatedQuadraticAvgBound_proof D ht0 htT0
  obtain ⟨Cqd, hCqd0, hQdB⟩ :=
    exactCoulomb_discardedQuadraticAvgBound_proof D ht0 htT0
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
    have hLpos : 0 ≤ 1 + Real.log (N : ℝ) := by
      have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
      linarith
    have hpow : ∀ (k : ℕ), (1 + Real.log (N : ℝ)) ^ k ≤
        (1 + Real.log (N : ℝ)) ^ k * 1 := by intro k; ring_nf; simp
    have hlogN : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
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
      (2 ≤ N) ∧ ExactCoulombBackwardTelescopes D t N ∧
      EcFixedPathIntegrable D t N ∧
      Measurable (fun p : Config N × ℝ =>
        (if exactCoulombLambda (D.S N) f p.2 p.1 ≤ γ * Real.log (N : ℝ)
          then ecFixedEnvelope D t N p.2 (D.S N p.2 p.1) else 0)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t,
        Measurable (fun y : Config N => ecFixedEnvelope D t N s y)) ∧
      EcFixedEnvelopeMeasurable D t N ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t,
        (∫⁻ Z : Config N,
            ENNReal.ofReal |exactCoulombOneParticleTerm D N s Z|
            ∂(productLaw f s N)) ≤ ENNReal.ofReal (C1 / Real.sqrt (N : ℝ))) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t,
        (∫⁻ Z : Config N,
            exactCoulombBackwardErrorTruncatedInnerSup D t N s Z
            ∂(productLaw f s N)) ≤
          ENNReal.ofReal (Ctr * exactCoulombErrorFactorLog σ N ktr)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t,
        exactCoulombBackwardErrorDiscL1 D t N s ≤
          ENNReal.ofReal (Cdisc * exactCoulombDiscardFactorLog σ N kdisc)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ u ∈ Set.Icc (0 : ℝ) t,
        (∫⁻ Z : Config N,
            ENNReal.ofReal
              |pairKernelAverage
                (exactCoulombBackwardDiscardedQuadraticKernel D N s u) Z|
            ∂(productLaw f s N)) ≤
          ENNReal.ofReal (Cqd * exactTruncationScale N / softCutoffScale σ N)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ u ∈ Set.Icc (0 : ℝ) t,
        (∫⁻ Z : Config N,
            ENNReal.ofReal
              |pairKernelAverage
                (exactCoulombBackwardTruncatedQuadraticKernel D N s u) Z|
            ∂(productLaw f s N)) ≤
          ENNReal.ofReal (Cqt * softCutoffScale σ N * Real.sqrt (softLogScale σ N))) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t, ∀ (G : Config N → ENNReal), Measurable G →
        (∫⁻ Z0 : Config N,
            (if exactCoulombLambda (D.S N) f s Z0 ≤ γ * Real.log (N : ℝ)
              then G (D.S N s Z0) else 0)
          ∂(initialProductLaw (f 0) N)) ≤
        ENNReal.ofReal ((N : ℝ) ^ γ) * (∫⁻ y : Config N, G y ∂(productLaw f s N))) := by
    filter_upwards [eventually_ge_atTop 2, hTel, hInts, hJointMeas, hEnvYMeas,
      hTermMeas, hOneB, hTrB, hDiscB, hQdB, hQtB,
      exactCoulomb_levelChangeOfMeasure_ennreal (D := D) (T := t) (γ := γ) htT0]
      with N hN2 hTelN hIntsN hJM hEM hTM hOneN hTrN hDiscN hQdN hQtN hLevN
    exact ⟨hN2, hTelN, hIntsN, hJM, hEM, hTM, hOneN, hTrN, hDiscN, hQdN, hQtN, hLevN⟩
  -- the Markov bound
  have hboundN : ∀ᶠ N : ℕ in atTop,
      initialProductLaw (f 0) N
        {Z0 : Config N |
          t ≤ softFirstPassage
              (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
              (γ * Real.log (N : ℝ)) T ∧
            ε < |exactCoulombLambda (D.S N) f t Z0 - exactCoulombRHS D N t Z0|} ≤
        ENNReal.ofReal ((N : ℝ) ^ γ * ((T + 1) / ε * Rclip N)) := by
    filter_upwards [hev, hRN_le] with N hNdata hRNN
    obtain ⟨hN2, hTelN, hIntsN, hJM, hEM, hTM, hOneN, hTrN, hDiscN, hQdN, hQtN, hLevN⟩ := hNdata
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
        then ecFixedEnvelope D t N p.2 (D.S N p.2 p.1) else 0
    let K : Config N × ℝ → ENNReal := fun p =>
      if p.2 ∈ Set.Ioc (0 : ℝ) t then K0 p else 0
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
        if s ∈ Set.Ioc (0 : ℝ) t
          then ENNReal.ofReal ((N : ℝ) ^ γ * RN N) else 0 := by
      intro s
      by_cases hs : s ∈ Set.Ioc (0 : ℝ) t
      · rw [if_pos hs]
        have hsIcc : s ∈ Set.Icc (0 : ℝ) t := ⟨hs.1.le, hs.2⟩
        have hKsec : (fun Z0 : Config N => K (Z0, s)) =
            fun Z0 => if exactCoulombLambda (D.S N) f s Z0 ≤ level
              then ecFixedEnvelope D t N s (D.S N s Z0) else 0 := by
          funext Z0
          dsimp [K, K0]
          rw [if_pos hs]
        rw [hKsec]
        -- integral bound for the envelope under `G_s`
        have hEnvelope_meas : Measurable (fun y : Config N => ecFixedEnvelope D t N s y) :=
          hEM s hsIcc
        have hterm1 : Measurable (fun y : Config N =>
            ENNReal.ofReal |exactCoulombOneParticleTerm D N s y|) := by
          exact ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp (hTM s hsIcc).1)
        have hterm2 : Measurable (fun y : Config N =>
            exactCoulombBackwardErrorTruncatedInnerSup D t N s y) := (hTM s hsIcc).2.1
        have hterm3 : Measurable (fun y : Config N =>
            exactCoulombBackwardErrorDiscInnerSup D t N s y) := (hTM s hsIcc).2.2.1
        have hterm4 : Measurable (fun y : Config N =>
            ENNReal.ofReal |pairKernelAverage
              (exactCoulombBackwardDiscardedQuadraticKernel D N s t) y|) :=
          (hTM s hsIcc).2.2.2.1
        have hterm5 : Measurable (fun y : Config N =>
            ENNReal.ofReal |pairKernelAverage
              (exactCoulombBackwardTruncatedQuadraticKernel D N s t) y|) :=
          (hTM s hsIcc).2.2.2.2
        have hsplit_int : (∫⁻ y : Config N, ecFixedEnvelope D t N s y
              ∂(productLaw f s N)) =
            (∫⁻ y : Config N, ENNReal.ofReal
                |exactCoulombOneParticleTerm D N s y| ∂(productLaw f s N)) +
            (∫⁻ y : Config N,
                exactCoulombBackwardErrorTruncatedInnerSup D t N s y
                ∂(productLaw f s N)) +
            (∫⁻ y : Config N,
                exactCoulombBackwardErrorDiscInnerSup D t N s y
                ∂(productLaw f s N)) +
            (∫⁻ y : Config N, ENNReal.ofReal
                |pairKernelAverage
                  (exactCoulombBackwardDiscardedQuadraticKernel D N s t) y|
                ∂(productLaw f s N)) +
            (∫⁻ y : Config N, ENNReal.ofReal
                |pairKernelAverage
                  (exactCoulombBackwardTruncatedQuadraticKernel D N s t) y|
                ∂(productLaw f s N)) := by
          dsimp [ecFixedEnvelope]
          rw [lintegral_add_left
            (f := fun y : Config N =>
              ((ENNReal.ofReal |exactCoulombOneParticleTerm D N s y| +
                exactCoulombBackwardErrorTruncatedInnerSup D t N s y) +
                exactCoulombBackwardErrorDiscInnerSup D t N s y) +
                ENNReal.ofReal |pairKernelAverage
                  (exactCoulombBackwardDiscardedQuadraticKernel D N s t) y|)
            (g := fun y : Config N => ENNReal.ofReal |pairKernelAverage
              (exactCoulombBackwardTruncatedQuadraticKernel D N s t) y|)
            (((hterm1.add hterm2).add hterm3).add hterm4)]
          rw [lintegral_add_left
            (f := fun y : Config N =>
              (ENNReal.ofReal |exactCoulombOneParticleTerm D N s y| +
                exactCoulombBackwardErrorTruncatedInnerSup D t N s y) +
                exactCoulombBackwardErrorDiscInnerSup D t N s y)
            (g := fun y : Config N => ENNReal.ofReal |pairKernelAverage
              (exactCoulombBackwardDiscardedQuadraticKernel D N s t) y|)
            ((hterm1.add hterm2).add hterm3)]
          rw [lintegral_add_left
            (f := fun y : Config N =>
              ENNReal.ofReal |exactCoulombOneParticleTerm D N s y| +
                exactCoulombBackwardErrorTruncatedInnerSup D t N s y)
            (g := fun y : Config N =>
              exactCoulombBackwardErrorDiscInnerSup D t N s y)
            (hterm1.add hterm2)]
          rw [lintegral_add_left
            (f := fun y : Config N =>
              ENNReal.ofReal |exactCoulombOneParticleTerm D N s y|)
            (g := fun y : Config N =>
              exactCoulombBackwardErrorTruncatedInnerSup D t N s y)
            hterm1]
        have h1 := hOneN s hsIcc
        have h2 := hTrN s hsIcc
        have h3 := hDiscN s hsIcc
        have h4 := hQdN s hsIcc t ⟨ht0.le, le_rfl⟩
        have h5 := hQtN s hsIcc t ⟨ht0.le, le_rfl⟩
        have hsum_le : (∫⁻ y : Config N, ecFixedEnvelope D t N s y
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
                exactCoulombBackwardErrorTruncatedInnerSup D t N s y
                ∂(productLaw f s N)) ≤
              ENNReal.ofReal (Ctr * exactCoulombErrorFactorLog σ N ktr) := h2
          have hb3 : (∫⁻ y : Config N,
                exactCoulombBackwardErrorDiscInnerSup D t N s y
                ∂(productLaw f s N)) ≤
              ENNReal.ofReal (Cdisc * exactCoulombDiscardFactorLog σ N kdisc) := by
            simpa [exactCoulombBackwardErrorDiscL1] using h3
          have hb4 : (∫⁻ y : Config N, ENNReal.ofReal
                |pairKernelAverage
                  (exactCoulombBackwardDiscardedQuadraticKernel D N s t) y|
                ∂(productLaw f s N)) ≤
              ENNReal.ofReal (Cqd * exactTruncationScale N / softCutoffScale σ N) := h4
          have hb5 : (∫⁻ y : Config N, ENNReal.ofReal
                |pairKernelAverage
                  (exactCoulombBackwardTruncatedQuadraticKernel D N s t) y|
                ∂(productLaw f s N)) ≤
              ENNReal.ofReal (Cqt * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) := h5
          exact add_le_add hb1
            (add_le_add hb2 (add_le_add hb3 (add_le_add hb4 hb5)))
        calc (∫⁻ Z0 : Config N,
              (if exactCoulombLambda (D.S N) f s Z0 ≤ level
                then ecFixedEnvelope D t N s (D.S N s Z0) else 0) ∂μ0)
            ≤ ENNReal.ofReal ((N : ℝ) ^ γ) *
                (∫⁻ y : Config N, ecFixedEnvelope D t N s y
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
        ENNReal.ofReal (t * ((N : ℝ) ^ γ * RN N)) := by
      rw [hTon]
      let c : ENNReal := ENNReal.ofReal ((N : ℝ) ^ γ * RN N)
      have hstep1 : (∫⁻ s : ℝ, (∫⁻ Z0 : Config N, K (Z0, s) ∂μ0) ∂volume) ≤
          ∫⁻ s : ℝ, (if s ∈ Set.Ioc (0 : ℝ) t then c else 0) ∂volume :=
        lintegral_mono fun s => by simpa [c] using hInnerBound s
      have hind : (fun s : ℝ => (if s ∈ Set.Ioc (0 : ℝ) t then c else 0)) =
          Set.indicator (Set.Ioc (0 : ℝ) t) (fun _ => c) := by
        funext s
        by_cases hs : s ∈ Set.Ioc (0 : ℝ) t
        · simp [hs]
        · simp [hs]
      have hstep2 : (∫⁻ s : ℝ, (if s ∈ Set.Ioc (0 : ℝ) t then c else 0) ∂volume)
          = c * ENNReal.ofReal t := by
        rw [hind, lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc]
        simp [ht0.le]
      have hstep3 : c * ENNReal.ofReal t = ENNReal.ofReal (t * ((N : ℝ) ^ γ * RN N)) := by
        dsimp [c]
        rw [mul_comm, ← ENNReal.ofReal_mul ht0.le]
      exact hstep1.trans (le_of_eq (hstep2.trans hstep3))
    -- bad event is contained in the Markov set
    let Bad : Set (Config N) := {Z0 : Config N |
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
        obtain ⟨hτ, herr⟩ := hZbad
        have hpoint := ec_pointwise_envelope_bound D N hN1 ht0 htT0 hTelN hfree
          (hIntsN Z0 hfree).1 (hIntsN Z0 hfree).2.1
          (hIntsN Z0 hfree).2.2.1 (hIntsN Z0 hfree).2.2.2
        have hHge : (∫⁻ s in Set.Ioc (0 : ℝ) t,
              ecFixedEnvelope D t N s (D.S N s Z0) ∂volume) ≤ H Z0 := by
          dsimp [H, K]
          rw [← lintegral_indicator measurableSet_Ioc
            (f := fun s : ℝ => ecFixedEnvelope D t N s (D.S N s Z0))]
          apply lintegral_mono
          intro s
          by_cases hs : s ∈ Set.Ioc (0 : ℝ) t
          · rw [Set.indicator_of_mem hs]
            have hs_le_t : s ≤ t := hs.2
            have hs_le_τ : s ≤ softFirstPassage
                (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0) level T :=
              le_trans hs_le_t hτ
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
                ⟨hs.1.le, hs_le_t.trans htT⟩ hs_le_τ
            have hKval : K (Z0, s) = ecFixedEnvelope D t N s (D.S N s Z0) := by
              dsimp [K, K0]
              rw [if_pos hs]
              rw [if_pos hBle]
            change ecFixedEnvelope D t N s (D.S N s Z0) ≤ K (Z0, s)
            rw [hKval]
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
      _ ≤ ENNReal.ofReal (t * ((N : ℝ) ^ γ * RN N)) / ENNReal.ofReal ε := by
          exact ENNReal.div_le_div_right hHint _
      _ ≤ ENNReal.ofReal (t * ((N : ℝ) ^ γ * Rclip N)) / ENNReal.ofReal ε := by
          apply ENNReal.div_le_div_right
          apply ENNReal.ofReal_le_ofReal
          have hRsup : (N : ℝ) ^ γ * RN N ≤ (N : ℝ) ^ γ * Rclip N :=
            mul_le_mul_of_nonneg_left hRNN (Real.rpow_nonneg hNposR.le γ)
          exact mul_le_mul_of_nonneg_left hRsup ht0.le
      _ ≤ ENNReal.ofReal ((N : ℝ) ^ γ * ((T + 1) / ε * Rclip N)) := by
          rw [← ENNReal.ofReal_div_of_pos hε]
          have htpos : 0 ≤ t := ht0.le
          have hle : t ≤ T + 1 := by linarith
          -- compare `t * A / ε` with `((T+1)/ε) * A`
          apply ENNReal.ofReal_le_ofReal
          have hA0 : 0 ≤ (N : ℝ) ^ γ * Rclip N := by
            have hR0 : 0 ≤ Rclip N := by
              dsimp [Rclip]
              have hL0 : 0 ≤ 1 + Real.log (N : ℝ) := by
                have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
                linarith
              positivity
            positivity
          have hcoef : t / ε ≤ (T + 1) / ε := by
            exact div_le_div_of_nonneg_right hle hε.le
          calc t * ((N : ℝ) ^ γ * Rclip N) / ε
              = (t / ε) * ((N : ℝ) ^ γ * Rclip N) := by ring
            _ ≤ ((T + 1) / ε) * ((N : ℝ) ^ γ * Rclip N) :=
                mul_le_mul_of_nonneg_right hcoef hA0
            _ = (N : ℝ) ^ γ * ((T + 1) / ε * Rclip N) := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ hboundN
  · simpa using ENNReal.tendsto_ofReal hRNlim
  · exact Filter.Eventually.of_forall fun N => zero_le

end RieszChaos.ProofsB
