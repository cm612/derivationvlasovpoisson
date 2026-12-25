module

public import RieszChaos.ProofsB.ECPairing
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-! ## Countable Hilbert bases -/

lemma countable_of_separatedOn {E : Type*} [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E]
    {s : Set E} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) : s.Countable := by
  obtain ⟨u, hu, hd⟩ := TopologicalSpace.exists_countable_dense E
  have hsub : s ⊆ ⋃ x ∈ u, Metric.ball x (r / 2) := by
    intro y hy
    have hmem : y ∈ closure u := hd y
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨x, hxu, hxy⟩ := hmem (r / 2) (by linarith)
    exact Set.mem_biUnion hxu (by simpa [Metric.mem_ball, dist_comm] using hxy)
  have hsingle : ∀ x ∈ u, (Metric.ball x (r / 2) ∩ s).Subsingleton := by
    intro x hx a ha b hb
    by_contra hne
    have h1 : dist a b ≤ dist a x + dist x b := dist_triangle a x b
    have h2 : dist a x < r / 2 := by simpa [Metric.mem_ball, dist_comm] using ha.1
    have h3 : dist x b < r / 2 := by simpa [Metric.mem_ball, dist_comm] using hb.1
    have h4 := hsep a ha.2 b hb.2 hne
    linarith
  have hcnt : (⋃ x ∈ u, (Metric.ball x (r / 2) ∩ s)).Countable := by
    refine hu.biUnion fun x hx => ?_
    exact (hsingle x hx).countable
  exact hcnt.mono (fun y hy => by
    obtain ⟨x, hxu, hxb⟩ := Set.mem_iUnion₂.1 (hsub hy)
    exact Set.mem_biUnion hxu ⟨hxb, hy⟩)

lemma countable_hilbertBasis_index {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E]
    {κ : Type*} (b : HilbertBasis κ ℝ E) : Countable κ := by
  have _ : TopologicalSpace.SeparableSpace E :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  have hinj : Function.Injective b := by
    intro i j h
    by_contra hij
    have h0 : ⟪b i, b j⟫_ℝ = 0 := b.orthonormal.2 hij
    rw [h, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j] at h0
    norm_num at h0
  have hsep : ∀ x ∈ Set.range b, ∀ y ∈ Set.range b, x ≠ y → (1 : ℝ) ≤ dist x y := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    have hinner : ⟪b i, b j⟫_ℝ = 0 := b.orthonormal.2 hij
    have hsq : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hinner, b.orthonormal.1 i, b.orthonormal.1 j]
      norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  have hrange : (Set.range b).Countable := countable_of_separatedOn one_pos hsep
  haveI : Countable (Set.range b) := hrange
  have hrf : Function.Injective (Set.rangeFactorization b) := by
    intro i j h
    exact hinj (congrArg Subtype.val h)
  exact hrf.countable

/-! ## Integrability helper from a double lintegral bound -/

lemma integrable_uncurry_of_lintegral_abs_le {μ : Measure Phase} [SFinite μ]
    {Q : Phase → Phase → ℝ} (hQm : Measurable (Function.uncurry Q)) {B : ℝ}
    (hQ : (∫⁻ z : Phase, ∫⁻ z' : Phase, ENNReal.ofReal |Q z z'| ∂μ ∂μ)
      ≤ ENNReal.ofReal B) :
    Integrable (Function.uncurry Q) (μ.prod μ) := by
  have hQmeas : Measurable (fun p : Phase × Phase => ENNReal.ofReal |Q p.1 p.2|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hQm)
  have hQprod : (∫⁻ p : Phase × Phase, ENNReal.ofReal |Q p.1 p.2| ∂(μ.prod μ))
      ≤ ENNReal.ofReal B := by
    rw [lintegral_prod _ hQmeas.aemeasurable]
    exact hQ
  have hQabs_meas : Measurable (fun p : Phase × Phase => |Q p.1 p.2|) :=
    continuous_abs.measurable.comp hQm
  have hQint : Integrable (fun p : Phase × Phase => |Q p.1 p.2|) (μ.prod μ) := by
    refine ⟨hQabs_meas.aestronglyMeasurable, ?_⟩
    show (∫⁻ p : Phase × Phase, ‖|Q p.1 p.2|‖ₑ ∂(μ.prod μ)) < ⊤
    have heq : (∫⁻ p : Phase × Phase, ‖|Q p.1 p.2|‖ₑ ∂(μ.prod μ)) =
        ∫⁻ p : Phase × Phase, ENNReal.ofReal |Q p.1 p.2| ∂(μ.prod μ) := by
      refine lintegral_congr fun p => ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_abs]
    rw [heq]
    exact lt_of_le_of_lt hQprod ENNReal.ofReal_lt_top
  exact hQint.mono' hQm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      rfl)

/-! ## Interval integrability of the exact-minus-regularised pairing -/

lemma intervalIntegrable_pairing_diff
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {T : ℝ}
    (hTpos : 0 < T) (hT : T ≤ T0) :
    IntervalIntegrable (fun s : ℝ =>
      kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s T)
        (fun z z' : Phase => pulledBackKernel 2 f D.Φ s z z' -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'))
      volume 0 T := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hTmem : T ∈ softTimeInterval T0 := ⟨hTpos.le, hT⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ec_isProbabilityMeasure_vlasovMeasure_zero D
  let μ0 := vlasovMeasure f 0
  let Qdiff : ℝ → Phase → Phase → ℝ := fun s z z' =>
    pulledBackKernel 2 f D.Φ s z z' -
      regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'
  let F : ℝ × (Phase × Phase) → ℝ := fun q =>
    D.ops.Pkernel N q.1 T q.2.1 q.2.2 * Qdiff q.1 q.2.1 q.2.2
  let ν : Measure (ℝ × (Phase × Phase)) :=
    (volume.restrict (Set.Ioc (0 : ℝ) T)).prod (μ0.prod μ0)
  have hν_eq : ν = (volume.prod (μ0.prod μ0)).restrict
      ((Set.Ioc (0 : ℝ) T) ×ˢ (univ : Set (Phase × Phase))) := by
    simpa only [ν] using (Measure.restrict_prod_eq_prod_univ
      (μ := volume) (ν := μ0.prod μ0) (Set.Ioc (0 : ℝ) T))
  have hS3meas : MeasurableSet
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hIocsub : ((Set.Ioc (0 : ℝ) T) ×ˢ (univ : Set (Phase × Phase))) ⊆
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
    rintro q ⟨hq1, -⟩
    exact ⟨⟨hq1.1.le, hq1.2.trans hT⟩, mem_univ _⟩
  -- joint a.e. strong measurability of the difference kernel
  have hQae : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => Qdiff q.1 q.2.1 q.2.2) ν := by
    have hpull := aeStronglyMeasurable_pulledBackKernel_soft_joint hf hT0 D.frame
      (a := 0) (b := T) ⟨le_rfl, hT0.le⟩ hTmem
    rw [Set.uIoc_of_le hTpos.le] at hpull
    have hregAe : AEMeasurable (fun q : ℝ × (Phase × Phase) =>
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ q.1 q.2.1 q.2.2) ν := by
      rw [hν_eq]
      have hcont := continuousOn_regularisedPulledBackKernel_soft_joint hf hT0 hχ hd D.frame
      have h1 := hcont.aemeasurable (μ := volume.prod (μ0.prod μ0)) hS3meas
      exact h1.mono_measure (Measure.restrict_mono_set (volume.prod (μ0.prod μ0)) hIocsub)
    exact (hpull.aemeasurable.sub hregAe).aestronglyMeasurable
  -- finiteness of the lintegral of the difference kernel
  obtain ⟨C1, hC10, hC1⟩ := exactCoulomb_cutoff_l1_bound hχ hf hT0 D.base.hσ0 D.frame
  have hQfin : HasFiniteIntegral (fun q : ℝ × (Phase × Phase) => Qdiff q.1 q.2.1 q.2.2) ν := by
    rw [hasFiniteIntegral_iff_eNorm]
    have hmeasQ : AEMeasurable (fun q : ℝ × (Phase × Phase) =>
        ENNReal.ofReal |Qdiff q.1 q.2.1 q.2.2|) ν :=
      (ENNReal.measurable_ofReal.comp continuous_abs.measurable).comp_aemeasurable
        hQae.aemeasurable
    have hstep1 : (∫⁻ q : ℝ × (Phase × Phase), ‖Qdiff q.1 q.2.1 q.2.2‖ₑ ∂ν) =
        ∫⁻ q : ℝ × (Phase × Phase), ENNReal.ofReal |Qdiff q.1 q.2.1 q.2.2| ∂ν := by
      refine lintegral_congr fun q => ?_
      rw [Real.eNorm_eq_ofReal_abs]
    rw [hstep1]
    have hstep2 : (∫⁻ q : ℝ × (Phase × Phase),
          ENNReal.ofReal |Qdiff q.1 q.2.1 q.2.2| ∂ν) =
        ∫⁻ s : ℝ, ∫⁻ p : Phase × Phase,
            ENNReal.ofReal |Qdiff s p.1 p.2| ∂(μ0.prod μ0)
          ∂(volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      rw [lintegral_prod _ hmeasQ]
    rw [hstep2]
    have hstep3 : (∫⁻ s : ℝ, ∫⁻ p : Phase × Phase,
            ENNReal.ofReal |Qdiff s p.1 p.2| ∂(μ0.prod μ0)
          ∂(volume.restrict (Set.Ioc (0 : ℝ) T))) =
        ∫⁻ s : ℝ, ∫⁻ z : Phase, ∫⁻ z' : Phase,
            ENNReal.ofReal |Qdiff s z z'| ∂μ0 ∂μ0
          ∂(volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ softTimeInterval T0 := ⟨hs.1.le, hs.2.trans hT⟩
      have hQm := measurable_pulledBackKernel_diff_soft hχ hf D.frame hsT hd.le
      have hmeas : AEMeasurable (fun p : Phase × Phase =>
          ENNReal.ofReal |Qdiff s p.1 p.2|) (μ0.prod μ0) :=
        ((ENNReal.measurable_ofReal.comp continuous_abs.measurable).comp hQm).aemeasurable
      rw [lintegral_prod _ hmeas]
    rw [hstep3]
    have hstep4a : (∫⁻ s : ℝ, ∫⁻ z : Phase, ∫⁻ z' : Phase,
            ENNReal.ofReal |Qdiff s z z'| ∂μ0 ∂μ0
          ∂(volume.restrict (Set.Ioc (0 : ℝ) T))) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal (C1 * softCutoffScale σ N)
          ∂(volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hC1 N hN s ⟨hs.1.le, hs.2.trans hT⟩
    have hstep4b : (∫⁻ s : ℝ, ENNReal.ofReal (C1 * softCutoffScale σ N)
          ∂(volume.restrict (Set.Ioc (0 : ℝ) T))) =
        ENNReal.ofReal (C1 * softCutoffScale σ N) *
          (volume.restrict (Set.Ioc (0 : ℝ) T)) Set.univ := by
      rw [lintegral_const]
    refine lt_of_le_of_lt (hstep4a.trans_eq hstep4b) ?_
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    simp only [sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hQint : Integrable (fun q : ℝ × (Phase × Phase) => Qdiff q.1 q.2.1 q.2.2) ν :=
    ⟨hQae, hQfin⟩
  -- joint measurability of the Pkernel factor
  have hPae : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => D.ops.Pkernel N q.1 T q.2.1 q.2.2) ν := by
    have hPcont : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
        D.ops.Pkernel N q.1 T q.2.1 q.2.2)
        (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
      have hmap : ContinuousOn
          (fun q : ℝ × (Phase × Phase) => (((q.1, T), q.2) : (ℝ × ℝ) × (Phase × Phase)))
          (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
        (((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn)
      refine (D.ops.Pkernel_joint_continuous N).comp hmap ?_
      intro q hq
      exact ⟨⟨hq.1, hTmem⟩, mem_univ _⟩
    have h1 : AEMeasurable (fun q : ℝ × (Phase × Phase) =>
        D.ops.Pkernel N q.1 T q.2.1 q.2.2)
        ((volume.prod (μ0.prod μ0)).restrict
          (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))) :=
      hPcont.aemeasurable (μ := volume.prod (μ0.prod μ0)) hS3meas
    have h2 := h1.mono_measure (Measure.restrict_mono_set (volume.prod (μ0.prod μ0)) hIocsub)
    rw [hν_eq]
    exact h2.aestronglyMeasurable
  -- F integrable
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  have hae_s : ∀ᵐ q ∂ν, q.1 ∈ Set.Ioc (0 : ℝ) T := by
    change ∀ᵐ q ∂((volume.restrict (Set.Ioc (0 : ℝ) T)).prod (μ0.prod μ0)),
      q.1 ∈ Set.Ioc (0 : ℝ) T
    have hmeasSet : MeasurableSet {q : ℝ × (Phase × Phase) | q.1 ∈ Set.Ioc (0 : ℝ) T} :=
      measurableSet_Ioc.preimage measurable_fst
    rw [Measure.ae_prod_iff_ae_ae hmeasSet]
    have hx : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), x ∈ Set.Ioc (0 : ℝ) T :=
      ae_restrict_mem measurableSet_Ioc
    exact hx.mono fun x hx => Eventually.of_forall fun y => hx
  have hFae : AEStronglyMeasurable F ν := hPae.mul hQae
  have hFint : Integrable F ν := by
    refine Integrable.mono' (hQint.abs.const_mul (Cp / softCutoffScale σ N)) hFae ?_
    filter_upwards [hae_s] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by
        have := hCp N hN q.1 ⟨hq.1.le, hq.2.trans hT⟩ T hTmem q.2.1 q.2.2
        simpa [div_eq_mul_inv] using this)
      (abs_nonneg _)
  -- Fubini: a.e. measurability of the double integral
  have hInt_left : Integrable (fun s : ℝ =>
      ∫ p : Phase × Phase, F (s, p) ∂(μ0.prod μ0))
      (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    hFint.integral_prod_left
  have hEq_ae : (fun s : ℝ => kernelPairing μ0 (D.ops.Pkernel N s T) (Qdiff s))
      =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) T)]
      (fun s : ℝ => ∫ p : Phase × Phase, F (s, p) ∂(μ0.prod μ0)) := by
    filter_upwards [hFint.prod_right_ae] with s hs
    unfold kernelPairing
    rw [integral_prod (fun p : Phase × Phase => F (s, p)) hs]
  have hmeas_g : AEStronglyMeasurable
      (fun s : ℝ => kernelPairing μ0 (D.ops.Pkernel N s T) (Qdiff s))
      (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    hInt_left.aestronglyMeasurable.congr hEq_ae.symm
  -- uniform bound
  obtain ⟨C0, hC00, hC0⟩ := exactCoulomb_kernelPairing_diff_bound D
  have hbound_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      ‖kernelPairing μ0 (D.ops.Pkernel N s T) (Qdiff s)‖ ≤ C0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact hC0 N hN s ⟨hs.1.le, hs.2.trans hT⟩ T hTmem
  have hgint : Integrable
      (fun s : ℝ => kernelPairing μ0 (D.ops.Pkernel N s T) (Qdiff s))
      (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    Integrable.of_bound hmeas_g C0 hbound_ae
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hTpos.le).2 hgint

/-- **Pairing splitting predicate** for the exact Coulomb kernels, proved
unconditionally: the pairing with the exact pulled-back kernel splits into the
regularised pairing (computed by `ec_pairing_integral_eq_m`) plus the first
integral of the exact-Coulomb identity. -/
theorem exactCoulombPairingSplit_proof
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {T : ℝ}
    (hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombPairingSplit D T N := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hTmem : T ∈ softTimeInterval T0 := ⟨hTpos.le, hT⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ec_isProbabilityMeasure_vlasovMeasure_zero D
  let μ0 := vlasovMeasure f 0
  let P : ℝ → Phase → Phase → ℝ := fun s => D.ops.Pkernel N s T
  let Qdiff : ℝ → Phase → Phase → ℝ := fun s z z' =>
    pulledBackKernel 2 f D.Φ s z z' -
      regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'
  let Qreg : ℝ → Phase → Phase → ℝ := fun s z z' =>
    regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'
  obtain ⟨κ, e, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 (vlasovMeasure f 0))
  haveI : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : Countable κ := countable_hilbertBasis_index e
  have hreg := ec_pairing_integral_eq_m D hN (t := T) hTmem hTpos.le e
  have hdiff := intervalIntegrable_pairing_diff D hN hTpos hT
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  obtain ⟨M, hM0, hM⟩ := ec_regPulled_bound D hNpos
  obtain ⟨C1, hC10, hC1⟩ := exactCoulomb_cutoff_l1_bound hχ hf hT0 D.base.hσ0 D.frame
  have hQdiff_int : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (Function.uncurry (Qdiff s)) (μ0.prod μ0) := by
    intro s hs
    have hsT : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
    exact integrable_uncurry_of_lintegral_abs_le
      (measurable_pulledBackKernel_diff_soft hχ hf D.frame hsT hd.le)
      (hC1 N hN s hsT)
  have hP_Qdiff : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun p : Phase × Phase => P s p.1 p.2 * Qdiff s p.1 p.2)
        (μ0.prod μ0) := by
    intro s hs
    have hsT : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
    have hPm := measurable_Pkernel_operator D.ops N hsT hTmem
    have hQm := measurable_pulledBackKernel_diff_soft hχ hf D.frame hsT hd.le
    refine ((hQdiff_int s hs).abs.const_mul (Cp / softCutoffScale σ N)).mono'
      (hPm.mul hQm).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (by
        have := hCp N hN s hsT T hTmem p.1 p.2
        simpa [div_eq_mul_inv] using this)
      (abs_nonneg _)
  have hP_reg : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun p : Phase × Phase => P s p.1 p.2 * Qreg s p.1 p.2)
        (μ0.prod μ0) := by
    intro s hs
    have hsT : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
    have hPm := measurable_Pkernel_operator D.ops N hsT hTmem
    have hRm : Measurable (Function.uncurry (Qreg s)) := by
      simpa [Qreg] using
        m14_reg_pulled_measurable hf (ec_frameFields D) hT0 hχ hd hsT
    refine Integrable.of_bound (hPm.mul hRm).aestronglyMeasurable
      ((Cp / softCutoffScale σ N) * M) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) ?_
    · have := hCp N hN s hsT T hTmem p.1 p.2
      simpa [div_eq_mul_inv] using this
    · exact hM s hsT p.1 p.2
    · have : 0 ≤ Cp / softCutoffScale σ N := div_nonneg hCp0 hd.le
      positivity
  have hP_pull : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun p : Phase × Phase =>
        P s p.1 p.2 * pulledBackKernel 2 f D.Φ s p.1 p.2) (μ0.prod μ0) := by
    intro s hs
    have hsum := (hP_reg s hs).add (hP_Qdiff s hs)
    refine hsum.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp [Qdiff, Qreg, P]
    ring
  have hsplit_s : ∀ s ∈ Set.Icc (0 : ℝ) T,
      kernelPairing μ0 (P s) (Qdiff s) =
        kernelPairing μ0 (P s) (fun z z' => pulledBackKernel 2 f D.Φ s z z') -
        kernelPairing μ0 (P s) (Qreg s) := by
    intro s hs
    exact kernelPairing_sub_right (hP_pull s hs) (hP_reg s hs)
  constructor
  · have hsum_int : IntervalIntegrable (fun s : ℝ =>
        kernelPairing μ0 (P s) (Qdiff s) + kernelPairing μ0 (P s) (Qreg s))
        volume 0 T := hdiff.add hreg.1
    have heq : Set.EqOn
        (fun s : ℝ => kernelPairing μ0 (P s)
          (fun z z' => pulledBackKernel 2 f D.Φ s z z'))
        (fun s : ℝ => kernelPairing μ0 (P s) (Qdiff s) +
          kernelPairing μ0 (P s) (Qreg s)) (Set.uIoc 0 T) := by
      intro s hs
      rw [Set.uIoc_of_le hTpos.le] at hs
      have := hsplit_s s ⟨hs.1.le, hs.2⟩
      simp only [Qreg]
      linarith
    exact (intervalIntegrable_congr heq).2 hsum_int
  · have hcongr : Set.EqOn
        (fun s : ℝ => kernelPairing μ0 (P s)
          (fun z z' => pulledBackKernel 2 f D.Φ s z z'))
        (fun s : ℝ => kernelPairing μ0 (P s) (Qdiff s) +
          kernelPairing μ0 (P s) (Qreg s)) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hTpos.le]
      intro s hs
      have := hsplit_s s ⟨hs.1, hs.2⟩
      simp only [Qreg]
      linarith
    have h1 : (∫ s in (0 : ℝ)..T, kernelPairing μ0 (P s)
          (fun z z' => pulledBackKernel 2 f D.Φ s z z')) =
        (∫ s in (0 : ℝ)..T, kernelPairing μ0 (P s) (Qdiff s)) +
        (∫ s in (0 : ℝ)..T, kernelPairing μ0 (P s) (Qreg s)) := by
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add hdiff hreg.1]
    rw [h1, hreg.2]
    have hfirst : exactCoulombFirstIntegral D N T =
        ∫ s in (0 : ℝ)..T, kernelPairing μ0 (P s) (Qdiff s) := rfl
    rw [hfirst, add_comm]

end RieszChaos.ProofsB
