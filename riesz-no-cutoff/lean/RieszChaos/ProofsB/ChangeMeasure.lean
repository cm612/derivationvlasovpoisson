module

public import RieszChaos.ProofsB.AssemblyAux
public import RieszChaos.Loss.PathLossGaussianSupport

/-!
# Change of measure between the particle law and a reference product law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

noncomputable section

lemma measurable_densityRatio_path {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {f0 : Phase → ℝ} {qt : ℝ → Phase → ℝ} {τ : ℝ}
    (hf0 : Measurable f0) (hqt : Measurable (qt τ)) :
    Measurable (fun Z : Config N => densityRatio S qt f0 τ Z) := by
  unfold densityRatio jointDensity productDensity
  have hnum : Measurable (fun Z : Config N =>
      ∏ i : Fin N, f0 ((S (-τ) Z) i)) :=
    Finset.measurable_prod _ fun i _ =>
      hf0.comp ((measurable_pi_apply i).comp (hS.measurable (-τ)))
  have hden : Measurable (fun Z : Config N => ∏ i : Fin N, qt τ (Z i)) :=
    Finset.measurable_prod _ fun i _ => hqt.comp (measurable_pi_apply i)
  exact hnum.div hden

/-- Density-ratio bound for the particle law against a product reference law. -/
lemma particleLaw_inter_densityRatio_le {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S)
    {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {ref : PathLossReference} {τ : ℝ}
    (hf0m : Measurable (f 0)) (hf0nn : ∀ z : Phase, 0 ≤ f 0 z)
    (hqm : Measurable (referenceOneParticleDensity f W N ref τ))
    (hqnn : ∀ z : Phase, 0 ≤ referenceOneParticleDensity f W N ref τ z)
    (hqpos : ∀ z : Phase, 0 < referenceOneParticleDensity f W N ref τ z)
    {A : Set (Config N)} (hA : MeasurableSet A) {M : ℝ} (hM : 0 ≤ M) :
    particleLaw S (f 0) τ
      (A ∩ {Z : Config N |
        densityRatio S (fun t => referenceOneParticleDensity f W N ref t) (f 0) τ Z ≤ M})
      ≤ ENNReal.ofReal M * referenceLaw f W N ref τ A := by
  classical
  let qt : ℝ → Phase → ℝ := fun t => referenceOneParticleDensity f W N ref t
  let J : Config N → ℝ := jointDensity S (f 0) τ
  let QD : Config N → ℝ := referenceProductDensity f W N ref τ
  let R : Config N → ℝ := densityRatio S qt (f 0) τ
  have hRt : Measurable (fun Z : Config N => R Z) := by
    dsimp [R, qt]
    exact measurable_densityRatio_path hS hf0m hqm
  have hQDmeas : Measurable QD := by
    dsimp [QD, referenceProductDensity]
    exact Finset.measurable_prod _ fun i _ => hqm.comp (measurable_pi_apply i)
  have hQDnonneg : ∀ Z : Config N, 0 ≤ QD Z := by
    intro Z
    dsimp [QD, referenceProductDensity]
    exact Finset.prod_nonneg fun i _ => hqnn (Z i)
  have hQDpos : ∀ Z : Config N, 0 < QD Z := by
    intro Z
    dsimp [QD, referenceProductDensity]
    exact Finset.prod_pos fun i _ => hqpos (Z i)
  have hset : MeasurableSet (A ∩ {Z : Config N | R Z ≤ M}) :=
    hA.inter (measurableSet_le hRt measurable_const)
  have hJeq : ∀ Z : Config N, J Z = QD Z * R Z := by
    intro Z
    have hne : productDensity (qt τ) Z ≠ 0 := by
      have h := (hQDpos Z).ne'
      dsimp [QD, referenceProductDensity, productDensity] at h ⊢
      exact h
    change jointDensity S (f 0) τ Z =
      productDensity (qt τ) Z *
        (jointDensity S (f 0) τ Z / productDensity (qt τ) Z)
    exact (mul_div_cancel₀ _ hne).symm
  have hflow := particleLaw_eq_withDensity_jointDensity_of_flow hS hf0m hf0nn τ
  have href := referenceLaw_eq_withDensity_productDensity
    (f := f) (W := W) (N := N) (ref := ref) (s := τ) hqm hqnn
  rw [hflow, href, withDensity_apply _ hset, withDensity_apply _ hA]
  have hcongr : (∫⁻ Z in A ∩ {Z : Config N | R Z ≤ M},
      ENNReal.ofReal (J Z) ∂(volume : Measure (Config N)))
      = ∫⁻ Z in A ∩ {Z : Config N | R Z ≤ M},
          ENNReal.ofReal (QD Z) * ENNReal.ofReal (R Z)
            ∂(volume : Measure (Config N)) := by
    refine setLIntegral_congr_fun hset fun Z _ => ?_
    rw [hJeq Z, ENNReal.ofReal_mul (hQDnonneg Z)]
  rw [hcongr]
  have hpoint : ∀ Z ∈ A ∩ {Z : Config N | R Z ≤ M},
      ENNReal.ofReal (QD Z) * ENNReal.ofReal (R Z)
        ≤ ENNReal.ofReal M * ENNReal.ofReal (QD Z) := by
    intro Z hZ
    have hRle : R Z ≤ M := hZ.2
    calc ENNReal.ofReal (QD Z) * ENNReal.ofReal (R Z)
        ≤ ENNReal.ofReal (QD Z) * ENNReal.ofReal M := by
          gcongr
      _ = ENNReal.ofReal M * ENNReal.ofReal (QD Z) := mul_comm _ _
  have hRHSmeas : Measurable (fun Z : Config N =>
      ENNReal.ofReal M * ENNReal.ofReal (QD Z)) :=
    Measurable.mul measurable_const (ENNReal.measurable_ofReal.comp hQDmeas)
  calc
    (∫⁻ Z in A ∩ {Z : Config N | R Z ≤ M},
        ENNReal.ofReal (QD Z) * ENNReal.ofReal (R Z)
          ∂(volume : Measure (Config N)))
        ≤ ∫⁻ Z in A ∩ {Z : Config N | R Z ≤ M},
            ENNReal.ofReal M * ENNReal.ofReal (QD Z)
              ∂(volume : Measure (Config N)) :=
          setLIntegral_mono hRHSmeas hpoint
    _ ≤ ∫⁻ Z in A, ENNReal.ofReal M * ENNReal.ofReal (QD Z)
          ∂(volume : Measure (Config N)) := by
          rw [← lintegral_indicator hset, ← lintegral_indicator hA]
          refine lintegral_mono fun Z => ?_
          by_cases hZ : Z ∈ A ∩ {Z : Config N | R Z ≤ M}
          · have hZA : Z ∈ A := hZ.1
            simp [Set.indicator_of_mem hZ, Set.indicator_of_mem hZA]
          · simp [Set.indicator_of_notMem hZ]
    _ = ENNReal.ofReal M * ∫⁻ Z in A, ENNReal.ofReal (QD Z)
          ∂(volume : Measure (Config N)) := by
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hQDmeas)

/-- Real-valued form of the density-ratio bound, stated for sets on the
initial configuration driven through `S τ`. -/
lemma initial_trace_densityRatio_le {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} {ref : PathLossReference} {τ : ℝ}
    (hqm : Measurable (referenceOneParticleDensity f W N ref τ))
    (hqnn : ∀ z : Phase, 0 ≤ referenceOneParticleDensity f W N ref τ z)
    (hqpos : ∀ z : Phase, 0 < referenceOneParticleDensity f W N ref τ z)
    [IsProbabilityMeasure (referenceLaw f W N ref τ)]
    {A : Set (Config N)} (hA : MeasurableSet A) {M : ℝ} (hM : 0 ≤ M) :
    (initialProductLaw (f 0) N).real
      {Z0 : Config N | S τ Z0 ∈ A ∧
        pathReferenceRatio S f W ref τ Z0 ≤ M}
      ≤ M * (referenceLaw f W N ref τ).real A := by
  classical
  let qt : ℝ → Phase → ℝ := fun t => referenceOneParticleDensity f W N ref t
  let A' : Set (Config N) := A ∩ {Z : Config N |
    densityRatio S qt (f 0) τ Z ≤ M}
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩
    linarith [hbase.hT]
  have hf0m : Measurable (f 0) := hbase.measurable_of_mem h0mem
  have hf0nn : ∀ z : Phase, 0 ≤ f 0 z := fun z => (hbase.positive 0 h0mem z).le
  have hA' : MeasurableSet A' := by
    have hRt : Measurable (fun Z : Config N => densityRatio S qt (f 0) τ Z) := by
      dsimp [qt]
      exact measurable_densityRatio_path hS hf0m hqm
    exact hA.inter (measurableSet_le hRt measurable_const)
  have hpart := particleLaw_inter_densityRatio_le hS hf0m hf0nn
    hqm hqnn hqpos hA hM
  have hpush : particleLaw S (f 0) τ A' =
      initialProductLaw (f 0) N (S τ ⁻¹' A') := by
    unfold particleLaw
    exact pushforwardLaw_apply (S τ) (initialProductLaw (f 0) N) (hS.measurable τ) hA'
  have hnull : initialProductLaw (f 0) N (collisionSet N) = 0 :=
    initialProductLaw_collisionSet_eq_zero_of_profile hbase N
  have hcomp : ∀ Z0 : Config N, Z0 ∉ collisionSet N →
      (Z0 ∈ S τ ⁻¹' A' ↔
        (S τ Z0 ∈ A ∧ pathReferenceRatio S f W ref τ Z0 ≤ M)) := by
    intro Z0 hZ0
    have hfree : IsCollisionFree Z0 :=
      (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
    have hinv := hS.flow_neg_apply τ hfree
    have hratio := pathReferenceRatio_eq_densityRatio S f W ref τ Z0 hinv
    have hd : densityRatio S qt (f 0) τ (S τ Z0) =
        pathReferenceRatio S f W ref τ Z0 := by
      rw [← hratio]
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      have hh := h.2
      change densityRatio S qt (f 0) τ (S τ Z0) ≤ M at hh
      rw [hd] at hh
      exact hh
    · intro h
      refine ⟨h.1, ?_⟩
      change densityRatio S qt (f 0) τ (S τ Z0) ≤ M
      rw [hd]
      exact h.2
  have hmeas_pre : initialProductLaw (f 0) N (S τ ⁻¹' A') =
      initialProductLaw (f 0) N
        {Z0 : Config N | S τ Z0 ∈ A ∧ pathReferenceRatio S f W ref τ Z0 ≤ M} := by
    apply le_antisymm
    · have hsub : S τ ⁻¹' A' ⊆
          {Z0 : Config N | S τ Z0 ∈ A ∧ pathReferenceRatio S f W ref τ Z0 ≤ M} ∪ collisionSet N := by
        intro Z0 hZ0
        by_cases hc : Z0 ∈ collisionSet N
        · exact Or.inr hc
        · exact Or.inl ((hcomp Z0 hc).mp hZ0)
      calc initialProductLaw (f 0) N (S τ ⁻¹' A')
          ≤ initialProductLaw (f 0) N
              ({Z0 : Config N | S τ Z0 ∈ A ∧ pathReferenceRatio S f W ref τ Z0 ≤ M} ∪ collisionSet N) :=
            measure_mono hsub
        _ ≤ initialProductLaw (f 0) N
              {Z0 : Config N | S τ Z0 ∈ A ∧ pathReferenceRatio S f W ref τ Z0 ≤ M} +
            initialProductLaw (f 0) N (collisionSet N) := measure_union_le _ _
        _ = initialProductLaw (f 0) N
              {Z0 : Config N | S τ Z0 ∈ A ∧ pathReferenceRatio S f W ref τ Z0 ≤ M} := by
            rw [hnull, add_zero]
    · have hsub : {Z0 : Config N | S τ Z0 ∈ A ∧ pathReferenceRatio S f W ref τ Z0 ≤ M} ⊆
          S τ ⁻¹' A' ∪ collisionSet N := by
        intro Z0 hZ0
        by_cases hc : Z0 ∈ collisionSet N
        · exact Or.inr hc
        · exact Or.inl ((hcomp Z0 hc).mpr hZ0)
      calc initialProductLaw (f 0) N
            {Z0 : Config N | S τ Z0 ∈ A ∧ pathReferenceRatio S f W ref τ Z0 ≤ M}
          ≤ initialProductLaw (f 0) N (S τ ⁻¹' A' ∪ collisionSet N) := measure_mono hsub
        _ ≤ initialProductLaw (f 0) N (S τ ⁻¹' A') +
              initialProductLaw (f 0) N (collisionSet N) := measure_union_le _ _
        _ = initialProductLaw (f 0) N (S τ ⁻¹' A') := by rw [hnull, add_zero]
  haveI hprob0 : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  haveI hfinP : IsFiniteMeasure (particleLaw S (f 0) τ) := by
    unfold particleLaw pushforwardLaw
    infer_instance
  have hinitReal : (initialProductLaw (f 0) N).real
      {Z0 : Config N | S τ Z0 ∈ A ∧ pathReferenceRatio S f W ref τ Z0 ≤ M}
      = (particleLaw S (f 0) τ).real A' := by
    rw [Measure.real_def, Measure.real_def]
    congr 1
    rw [hpush, hmeas_pre]
  rw [hinitReal]
  have hne_top : ENNReal.ofReal M * referenceLaw f W N ref τ A ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hto := ENNReal.toReal_mono hne_top hpart
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hto
  simpa [Measure.real_def] using hto

end

end RieszChaos
