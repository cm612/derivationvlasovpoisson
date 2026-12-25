module

public import RieszChaos.ProofsB.M2MixProductLaw
public import RieszChaos.ProofsB.M2WeightedReplace
public import RieszChaos.ProofsB.QuadraticReplacementTransfer

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB.Mixture

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- One-particle `X` law under the mixture reference law: the convex
combination of the Gaussian one-particle `X` law and the `W`-pushforward. -/
lemma gaussPLVectorX_law_succ_mixture
    (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    {W : Phase → ℝ} {Mbound : ℝ} (hW : IsReferenceMixtureDensity W Mbound)
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    let s : ℝ := (Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹
    let μX : Measure (Euc l) := gaussPLXLaw f φ
    let μW : Measure (Euc l) :=
      (oneParticleMeasure W).map (fun z : Phase => testVec φ (D.Φ 0 τ z))
    Measure.map (fun Z : Config (n + 1) =>
        WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z))
        (referenceLaw f W (n + 1) .mixture τ) =
      Measure.map (sumNorm_v3 n s) (Measure.pi (fun _ : Fin (n + 1) =>
        ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • μX +
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • μW)) := by
  classical
  letI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    RieszChaos.ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  intro s μX μW
  let Nn : ℕ := n + 1
  let L : Phase → Euc l := fun z => testVec φ (D.Φ 0 τ z)
  have hΦmeas : Measurable (D.Φ 0 τ) :=
    (D.frame.pushes_measure_backward τ hτ).measurable
  have hL_meas : Measurable L :=
    (measurable_testVec φ hφ).comp hΦmeas
  have hprob_f0 : IsProbabilityMeasure (vlasovMeasure f 0) := inferInstance
  have hprob_τ : IsProbabilityMeasure (vlasovMeasure f τ) := by
    constructor
    have hpres := D.frame.pushes_measure_backward τ hτ
    have hmap := hpres.map_eq
    have hval : (Measure.map (D.Φ 0 τ) (vlasovMeasure f τ)) Set.univ = 1 := by
      rw [hmap]; exact measure_univ
    rwa [Measure.map_apply hpres.measurable MeasurableSet.univ,
      Set.preimage_univ] at hval
  have hprobX : IsProbabilityMeasure μX := by
    dsimp [μX, gaussPLXLaw]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_testVec φ hφ).aemeasurable).2 inferInstance
  have hprobW : IsProbabilityMeasure μW := by
    dsimp [μW]
    exact (Measure.isProbabilityMeasure_map_iff hL_meas.aemeasurable).2 hW.probability
  -- one-particle law identity
  have hL_law :
      Measure.map L (referenceOneParticleMeasure f W (n + 1) .mixture τ) =
        ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • μX +
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • μW := by
    unfold referenceOneParticleMeasure
    change Measure.map L (oneParticleMeasure (mixDensity f W (n + 1) τ)) =
      ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • μX +
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • μW
    rw [oneParticleMeasure_mixDensity_eq (f := f) (W := W) hW (s := τ)
      (hbase.measurable_of_mem hτ) (fun z => le_of_lt (hbase.positive τ hτ z))]
    rw [Measure.map_add _ _ hL_meas]
    simp only [Measure.map_smul _ hL_meas.aemeasurable]
    have hmap_gauss : Measure.map L (oneParticleMeasure (f τ)) = μX := by
      have hτprob : oneParticleMeasure (f τ) = vlasovMeasure f τ := rfl
      rw [hτprob]
      have hpres := D.frame.pushes_measure_backward τ hτ
      calc Measure.map L (vlasovMeasure f τ)
          = Measure.map (testVec φ ∘ D.Φ 0 τ) (vlasovMeasure f τ) := rfl
        _ = Measure.map (testVec φ) (Measure.map (D.Φ 0 τ) (vlasovMeasure f τ)) := by
              rw [Measure.map_map (measurable_testVec φ hφ) hpres.measurable]
        _ = Measure.map (testVec φ) (vlasovMeasure f 0) := by rw [hpres.map_eq]
        _ = μX := rfl
    have hmap_W : Measure.map L (oneParticleMeasure W) = μW := rfl
    rw [hmap_gauss, hmap_W]
  -- rewrite the map of X as sumNorm of the coordinatewise vector
  let G2 : Config (n + 1) → (Fin (n + 1) → Euc l) :=
    fun Z i => L (Z i)
  have hG2_meas : Measurable G2 := by
    rw [measurable_pi_iff]
    intro i
    exact hL_meas.comp (measurable_pi_apply i)
  have hsum_meas : Measurable (sumNorm_v3 (l := l) n s) := measurable_sumNorm s
  have hmap_fun : (fun Z : Config (n + 1) =>
        WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)) =
      fun Z => sumNorm_v3 n s (G2 Z) := by
    funext Z
    simpa [G2, L, s] using toLp_gaussPLVectorX_eq_sumNorm (D := D) (τ := τ) n φ Z
  rw [hmap_fun]
  have href : referenceLaw f W (n + 1) .mixture τ =
      Measure.pi (fun _ : Fin (n + 1) =>
        referenceOneParticleMeasure f W (n + 1) .mixture τ) := rfl
  rw [href]
  have hG2_map : Measure.map G2
      (Measure.pi (fun _ : Fin (n + 1) =>
        referenceOneParticleMeasure f W (n + 1) .mixture τ)) =
      Measure.pi (fun _ : Fin (n + 1) =>
        ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • μX +
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • μW) := by
    have hprob_mix : IsProbabilityMeasure
        (referenceOneParticleMeasure f W (n + 1) .mixture τ) :=
      isProbabilityMeasure_referenceOneParticleMeasure_mixture
        (f := f) (W := W) (N := n + 1) (s := τ)
        hprob_τ (hbase.measurable_of_mem hτ)
        (fun z => le_of_lt (hbase.positive τ hτ z)) hW
    haveI hprob_map : IsProbabilityMeasure
        (Measure.map L (referenceOneParticleMeasure f W (n + 1) .mixture τ)) :=
      (Measure.isProbabilityMeasure_map_iff hL_meas.aemeasurable).2 hprob_mix
    have h := Measure.pi_map_pi
      (μ := fun _ : Fin (n + 1) =>
        referenceOneParticleMeasure f W (n + 1) .mixture τ)
      (f := fun _ : Fin (n + 1) => L)
      (fun _ => hL_meas.aemeasurable)
    have hpi_eq : Measure.pi (fun _ : Fin (n + 1) =>
          Measure.map L (referenceOneParticleMeasure f W (n + 1) .mixture τ)) =
        Measure.pi (fun _ : Fin (n + 1) =>
          ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • μX +
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • μW) := by
      congr 1
      funext _
      exact hL_law
    simpa [G2, Function.comp_def] using h.trans hpi_eq
  calc Measure.map (fun Z : Config (n + 1) => sumNorm_v3 n s (G2 Z))
        (Measure.pi (fun _ : Fin (n + 1) =>
          referenceOneParticleMeasure f W (n + 1) .mixture τ))
      = Measure.map (sumNorm_v3 n s) (Measure.map G2
          (Measure.pi (fun _ : Fin (n + 1) =>
            referenceOneParticleMeasure f W (n + 1) .mixture τ))) := by
          rw [Measure.map_map hsum_meas hG2_meas]; rfl
    _ = Measure.map (sumNorm_v3 n s) (Measure.pi (fun _ : Fin (n + 1) =>
        ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • μX +
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • μW)) := by
          rw [hG2_map]

/-- Measurable-event pushforward for the `X` vector under the mixture
reference law. -/
lemma measureReal_X_event_eq_mixture
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {W : Phase → ℝ} {Mbound : ℝ} (hW : IsReferenceMixtureDensity W Mbound)
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    {s : Set (Euc l)} (hs : MeasurableSet s) :
    (referenceLaw f W (n + 1) .mixture τ).real
        ((fun Z : Config (n + 1) =>
          WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)) ⁻¹' s) =
      (Measure.map (sumNorm_v3 n (empiricalScale n))
        (Measure.pi (fun _ : Fin (n + 1) =>
          ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • gaussPLXLaw f φ +
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ •
              (oneParticleMeasure W).map (fun z : Phase => testVec φ (D.Φ 0 τ z))))).real s := by
  classical
  letI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    RieszChaos.ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  let X : Config (n + 1) → Euc l :=
    fun Z => WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)
  have hXmeas : Measurable X :=
    (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).measurable.comp
      (measurable_gaussPLVectorX_gauss D hτ n φ hφ)
  change (referenceLaw f W (n + 1) .mixture τ).real (X ⁻¹' s) = _
  rw [← map_measureReal_apply hXmeas hs]
  have hlaw : Measure.map X (referenceLaw f W (n + 1) .mixture τ) =
      Measure.map (sumNorm_v3 n (empiricalScale n))
        (Measure.pi (fun _ : Fin (n + 1) =>
          ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • gaussPLXLaw f φ +
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ •
              (oneParticleMeasure W).map (fun z : Phase => testVec φ (D.Φ 0 τ z)))) := by
    simpa [X, empiricalScale] using
      gaussPLVectorX_law_succ_mixture hbase D hW hτ n φ hφ
  rw [hlaw, map_measureReal_apply (measurable_sumNorm (empiricalScale n)) hs]

/-- The upper quadratic event for `X` under the mixture reference law, pushed
forward to the mixture product of one-particle laws. -/
lemma measureReal_X_upper_event_mixture
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {W : Phase → ℝ} {Mbound : ℝ} (hW : IsReferenceMixtureDensity W Mbound)
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (B : Matrix (Fin l) (Fin l) ℝ) :
    let s : ℝ := (Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹
    (referenceLaw f W (n + 1) .mixture τ).real
        {Z : Config (n + 1) |
          gaussPLMatrixEnergy B / 3 <
            gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)} =
      (Measure.pi (fun _ : Fin (n + 1) =>
        ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • gaussPLXLaw f φ +
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ •
            (oneParticleMeasure W).map (fun z : Phase => testVec φ (D.Φ 0 τ z)))).real
        {x : Fin (n + 1) → Euc l |
          gaussPLMatrixEnergy B / 3 <
            ProofsB.euclidQuad B (sumNorm_v3 n s x)} := by
  classical
  intro s
  letI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    RieszChaos.ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  let t : Set (Euc l) := {y | gaussPLMatrixEnergy B / 3 < ProofsB.euclidQuad B y}
  have ht : MeasurableSet t :=
    measurableSet_lt measurable_const (ProofsB.measurable_euclidQuad B)
  have hpre : (fun Z : Config (n + 1) =>
        WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)) ⁻¹' t =
      {Z : Config (n + 1) |
        gaussPLMatrixEnergy B / 3 <
          gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)} := by
    ext Z
    simp only [t, Set.mem_preimage, Set.mem_setOf_eq]
    rw [gaussPLQuadraticForm_eq_euclidQuad B (gaussPLVectorX D.Φ τ φ Z)]
  rw [← hpre, measureReal_X_event_eq_mixture hbase D hW hτ n φ hφ ht]
  rw [map_measureReal_apply (measurable_sumNorm (empiricalScale n)) ht]
  rfl

/-- The `X` quadratic CDF under the mixture reference law equals the CDF of
the normalised sum under the mixture one-particle product law. -/
lemma measureReal_X_quadCDF_eq_mixture
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {W : Phase → ℝ} {Mbound : ℝ} (hW : IsReferenceMixtureDensity W Mbound)
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (B : Matrix (Fin l) (Fin l) ℝ) (d x : ℝ) :
    (referenceLaw f W (n + 1) .mixture τ).real
        {Z : Config (n + 1) |
          gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) / d ≤ x} =
      ((Measure.pi (fun _ : Fin (n + 1) =>
          ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • gaussPLXLaw f φ +
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ •
              (oneParticleMeasure W).map (fun z : Phase => testVec φ (D.Φ 0 τ z)))).map
        (fun X : Fin (n + 1) → Euc l =>
          quadU B B.trace d (sumNorm_v3 n (empiricalScale n) X))).real (Set.Iic x) := by
  classical
  letI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    RieszChaos.ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  let s : Set (Euc l) := {y | ProofsB.euclidQuad B y / d ≤ x}
  have hmeas : Measurable (fun y : Euc l => ProofsB.euclidQuad B y / d) :=
    (ProofsB.measurable_euclidQuad B).div_const d
  have hs : MeasurableSet s := measurableSet_le hmeas measurable_const
  have hpre : (fun Z : Config (n + 1) =>
        WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)) ⁻¹' s =
      {Z : Config (n + 1) |
        gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) / d ≤ x} := by
    ext Z
    simp only [s, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [gaussPLQuadraticForm_eq_euclidQuad B (gaussPLVectorX D.Φ τ φ Z)]
  rw [← hpre, measureReal_X_event_eq_mixture hbase D hW hτ n φ hφ hs]
  rw [map_measureReal_apply (measurable_sumNorm (empiricalScale n)) hs]
  have hmapmeas : Measurable (fun X : Fin (n + 1) → Euc l =>
      quadU B B.trace d (sumNorm_v3 n (empiricalScale n) X)) := by
    have hc : Continuous (fun X : Fin (n + 1) → Euc l =>
        quadU B B.trace d (sumNorm_v3 n (empiricalScale n) X)) := by
      unfold quadU matQuad sumNorm_v3
      fun_prop
    exact hc.measurable
  rw [map_measureReal_apply hmapmeas measurableSet_Iic]
  rfl

end

end RieszChaos.ProofsB.Mixture
