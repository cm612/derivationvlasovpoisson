module

public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupSupport
public import RieszChaos.ProofsB.M3QuadMeasurable
public import RieszChaos.ProofsB.ECDiscardedQuadratic
public import RieszChaos.ProofsB.E4Free.E4FreeCompIdentityA
public import RieszChaos.ProofsB.E3.RowPkernel
public import RieszChaos.ProofsB.M2TruncatedQuadraticPiece

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

set_option maxHeartbeats 790000 in
/-- Row `L¹` bound for the fixed-frame discarded difference kernel. -/
lemma discardedDifferenceKernel_row_le {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {Cρ Bψ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (z : Phase) :
    (∫⁻ z' : Phase, ENNReal.ofReal
        |discardedDifferenceKernel D N s z z'|
        ∂(vlasovMeasure f 0)) ≤
      ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))) := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  let Q : Phase → Phase → ℝ := exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := by
    have h1 := measurable_linearisedKernel_soft hf hs
    have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hs
      (exactTruncationScale_nonneg N)
    exact h1.sub h2
  have hf0 : Measurable (fun v : Phase => ENNReal.ofReal |Q (D.Φ s 0 z) v|) :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_slice_right hQm (D.Φ s 0 z)))
  have hcomp := (D.frame.pushes_measure s hs).lintegral_comp
    (f := fun v : Phase => ENNReal.ofReal |Q (D.Φ s 0 z) v|) hf0
  have hfun : (fun z' : Phase => ENNReal.ofReal
        |discardedDifferenceKernel D N s z z'|) =
      fun z' : Phase => ENNReal.ofReal |Q (D.Φ s 0 z) (D.Φ s 0 z')| := by
    funext z'
    dsimp only [Q]
    rw [discardedDifferenceKernel_eq_phys]
  calc (∫⁻ z' : Phase, ENNReal.ofReal
        |discardedDifferenceKernel D N s z z'|
        ∂(vlasovMeasure f 0))
      = ∫⁻ z' : Phase, ENNReal.ofReal |Q (D.Φ s 0 z) (D.Φ s 0 z')|
          ∂(vlasovMeasure f 0) := by rw [hfun]
    _ = ∫⁻ v : Phase, ENNReal.ofReal |Q (D.Φ s 0 z) v|
          ∂(vlasovMeasure f s) := hcomp
    _ = (∫⁻ v : Phase, ENNReal.ofReal
          |linearisedKernel 2 f s (D.Φ s 0 z) v -
            regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s (D.Φ s 0 z) v|
          ∂(vlasovMeasure f s)) := by
        apply lintegral_congr
        intro v
        dsimp only [Q]
        rfl
    _ ≤ ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))) :=
        lintegral_exactCoulomb_Qdisc_row_le D hN hs hCρ0 hρb hBψ0 hψb hρint
          (D.Φ s 0 z)

set_option maxHeartbeats 790000 in
/-- Uniform row and column `L¹` bounds (as ENNReal integrals) for the
fixed-frame discarded difference kernel. -/
lemma discardedDifferenceKernel_l1_bounds {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    ∃ Cdisc : ℝ, 0 ≤ Cdisc ∧
      (∀ z' : Phase,
        (∫⁻ z : Phase, ENNReal.ofReal
            |discardedDifferenceKernel D N s z z'|
            ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cdisc) ∧
      (∀ z : Phase,
        (∫⁻ z' : Phase, ENNReal.ofReal
            |discardedDifferenceKernel D N s z z'|
            ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cdisc) := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  let Cdisc : ℝ := 2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))
  have hCdisc0 : 0 ≤ Cdisc := by
    dsimp [Cdisc]
    exact mul_nonneg (by norm_num)
      (mul_nonneg hBψ0 (mul_nonneg hCρ0 (tailBallR_nonneg _)))
  refine ⟨Cdisc, hCdisc0, ?_, ?_⟩
  · intro z'
    exact discardedDifferenceKernel_col_le D hN hs hCρ0 hρs hBψ0 hψs hρint z'
  · intro z
    exact discardedDifferenceKernel_row_le D hN hs hCρ0 hρs hBψ0 hψs hρint z

set_option maxHeartbeats 790000 in
/-- Fixed-frame discarded quadratic kernel. -/
noncomputable def discardedQuadraticKernelFrame {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t : ℝ) :
    Phase → Phase → ℝ :=
  fun z z' =>
    kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
        (discardedDifferenceKernel D N s) z z' +
      kernelComposition (vlasovMeasure f 0)
        (transposedKernel (discardedDifferenceKernel D N s))
        (D.ops.Pkernel N s t) z z'

set_option maxHeartbeats 790000 in
/-- The physical discarded quadratic kernel is the pullback of the fixed-frame
kernel along `Φ 0 s`. -/
lemma exactCoulombBackwardDiscardedQuadraticKernel_eq_pullback
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (z z' : Phase) :
    exactCoulombBackwardDiscardedQuadraticKernel D N s t z z' =
      discardedQuadraticKernelFrame D N s t (D.Φ 0 s z) (D.Φ 0 s z') := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have hQphys : exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s =
      fun w w' => discardedDifferenceKernel D N s (D.Φ 0 s w) (D.Φ 0 s w') := by
    funext w w'
    exact exactCoulombBackwardQDiscarded_eq_pullback D hsT0 N w w'
  have htrans : transposedKernel (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s) =
      fun w w' => transposedKernel (discardedDifferenceKernel D N s)
        (D.Φ 0 s w) (D.Φ 0 s w') := by
    funext w w'
    show exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w' w =
      discardedDifferenceKernel D N s (D.Φ 0 s w') (D.Φ 0 s w)
    exact exactCoulombBackwardQDiscarded_eq_pullback D hsT0 N w' w
  unfold exactCoulombBackwardDiscardedQuadraticKernel exactCoulombBackwardQuadraticKernelOf
    discardedQuadraticKernelFrame
  rw [hQphys]
  congr 1
  · exact kernelComposition_pullback_gen D hsT0
      (P := D.ops.Pkernel N s t) (Q := discardedDifferenceKernel D N s) z z'
  · have htrans' : transposedKernel
        (fun w w' => discardedDifferenceKernel D N s (D.Φ 0 s w) (D.Φ 0 s w')) =
        fun w w' => transposedKernel (discardedDifferenceKernel D N s)
          (D.Φ 0 s w) (D.Φ 0 s w') := by
      funext w w'; rfl
    rw [htrans']
    exact kernelComposition_pullback_gen D hsT0
      (P := transposedKernel (discardedDifferenceKernel D N s))
      (Q := D.ops.Pkernel N s t) z z'

set_option maxHeartbeats 790000 in
/-- Pointwise bound for the fixed-frame discarded quadratic kernel. -/
lemma discardedQuadraticKernelFrame_abs_le {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z z' : Phase, |discardedQuadraticKernelFrame D N s t z z'| ≤ C := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hPb : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N :=
    fun z z' => hCP N hN s hs t ht z z'
  have hCPd0 : 0 ≤ CP / softCutoffScale σ N := div_nonneg hCP0 hdpos.le
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hQm : Measurable (Function.uncurry (discardedDifferenceKernel D N s)) :=
    measurable_discardedDifferenceKernel D N hs
  obtain ⟨Cdisc, hCdisc0, hcol, hrow⟩ := discardedDifferenceKernel_l1_bounds D hN hs
  have hQcol : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |discardedDifferenceKernel D N s w z'|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cdisc := hcol
  have hQrow : ∀ z : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |discardedDifferenceKernel D N s z w|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cdisc := hrow
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf D.base.hT0
  have hcomp1 : ∀ z z',
      |kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
        (discardedDifferenceKernel D N s) z z'| ≤
        (CP / softCutoffScale σ N) * Cdisc :=
    fun z z' => abs_kernelComposition_le_of_lintegral_col hPm hQm hCPd0 hCdisc0 hPb hQcol z z'
  have htrans_m : Measurable (Function.uncurry
      (transposedKernel (discardedDifferenceKernel D N s))) := by
    have hfun : Function.uncurry (transposedKernel (discardedDifferenceKernel D N s)) =
        (Function.uncurry (discardedDifferenceKernel D N s)) ∘ Prod.swap := by
      funext p; rfl
    rw [hfun]
    exact hQm.comp measurable_swap
  have hqcol : ∀ z : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal
        |transposedKernel (discardedDifferenceKernel D N s) z w|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cdisc := by
    intro z
    simpa [transposedKernel] using hQcol z
  have hcomp2 : ∀ z z',
      |kernelComposition (vlasovMeasure f 0)
        (transposedKernel (discardedDifferenceKernel D N s))
        (D.ops.Pkernel N s t) z z'| ≤
        Cdisc * (CP / softCutoffScale σ N) :=
    fun z z' => abs_kernelComposition_le_of_lintegral_row htrans_m hPm hCdisc0 hCPd0 hPb hqcol z z'
  refine ⟨2 * ((CP / softCutoffScale σ N) * Cdisc), by positivity, fun z z' => ?_⟩
  calc |discardedQuadraticKernelFrame D N s t z z'|
      = |kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
          (discardedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (discardedDifferenceKernel D N s))
          (D.ops.Pkernel N s t) z z'| := rfl
    _ ≤ |kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
          (discardedDifferenceKernel D N s) z z'| +
        |kernelComposition (vlasovMeasure f 0)
          (transposedKernel (discardedDifferenceKernel D N s))
          (D.ops.Pkernel N s t) z z'| := abs_add_le _ _
    _ ≤ (CP / softCutoffScale σ N) * Cdisc +
        Cdisc * (CP / softCutoffScale σ N) := add_le_add (hcomp1 z z') (hcomp2 z z')
    _ = 2 * ((CP / softCutoffScale σ N) * Cdisc) := by ring

set_option maxHeartbeats 790000 in
/-- General pullback equality for `kernelHSSq` of a bounded measurable
fixed-frame kernel. -/
lemma kernelHSSq_pullback_backward_eq {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) {H : Phase → Phase → ℝ}
    (hHm : Measurable (Function.uncurry H)) {C : ℝ} (hHb : ∀ z z', |H z z'| ≤ C) :
    kernelHSSq (vlasovMeasure f s) (fun z z' => H (D.Φ 0 s z) (D.Φ 0 s z')) =
      kernelHSSq (vlasovMeasure f 0) H := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf D.base.hT0
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf D.base.hT0 D.frame hs
  have hHmeas' : Measurable (fun p : Phase × Phase =>
      H (D.Φ 0 s p.1) (D.Φ 0 s p.2)) := by
    have hmap : Measurable (fun p : Phase × Phase => (D.Φ 0 s p.1, D.Φ 0 s p.2)) :=
      ((D.frame.pushes_measure_backward s hs).measurable.comp measurable_fst).prodMk
        ((D.frame.pushes_measure_backward s hs).measurable.comp measurable_snd)
    exact hHm.comp hmap
  have hHmeas'' : Measurable (Function.uncurry
      (fun z z' : Phase => H (D.Φ 0 s z) (D.Φ 0 s z'))) := by
    change Measurable (fun p : Phase × Phase => H (D.Φ 0 s p.1) (D.Φ 0 s p.2))
    exact hHmeas'
  have hL := kernelHSSq_eq_integral_prod_ae (μ := vlasovMeasure f 0)
    hHm.aestronglyMeasurable ⟨C, by linarith [abs_nonneg (H 0 0), hHb 0 0], hHb⟩
  have hR := kernelHSSq_eq_integral_prod_ae (μ := vlasovMeasure f s)
    hHmeas''.aestronglyMeasurable
    ⟨C, by linarith [abs_nonneg (H 0 0), hHb 0 0], fun z z' => hHb _ _⟩
  rw [hL, hR]
  have hmapB : MeasurePreserving (D.Φ 0 s) (vlasovMeasure f s) (vlasovMeasure f 0) :=
    D.frame.pushes_measure_backward s hs
  have hprod : MeasurePreserving (Prod.map (D.Φ 0 s) (D.Φ 0 s))
      ((vlasovMeasure f s).prod (vlasovMeasure f s))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    hmapB.prod hmapB
  have hrange : Set.range (Prod.map (D.Φ 0 s) (D.Φ 0 s)) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨a, b⟩
    refine ⟨(D.Φ s 0 a, D.Φ s 0 b), ?_⟩
    simp only [Prod.map_apply, phi_backward_phi_forward D hs a,
      phi_backward_phi_forward D hs b]
  have hemb : MeasurableEmbedding (Prod.map (D.Φ 0 s) (D.Φ 0 s)) := by
    refine MeasurableEmbedding.of_measurable_inverse
      (((D.frame.pushes_measure_backward s hs).measurable).prodMap
        ((D.frame.pushes_measure_backward s hs).measurable))
      (by rw [hrange]; exact MeasurableSet.univ)
      (((D.frame.pushes_measure s hs).measurable).prodMap
        ((D.frame.pushes_measure s hs).measurable)) ?_
    rintro ⟨a, b⟩
    simp only [Prod.map_apply, phi_forward_phi_backward D hs a,
      phi_forward_phi_backward D hs b]
  have hcomp := hprod.integral_comp hemb
    (fun q : Phase × Phase => (H q.1 q.2) ^ 2)
  have hpull : (fun p : Phase × Phase =>
      (H ((Prod.map (D.Φ 0 s) (D.Φ 0 s)) p).1
        ((Prod.map (D.Φ 0 s) (D.Φ 0 s)) p).2) ^ 2) =
      fun p : Phase × Phase => (H (D.Φ 0 s p.1) (D.Φ 0 s p.2)) ^ 2 := by
    funext p
    rfl
  rw [hpull] at hcomp
  exact hcomp

set_option maxHeartbeats 790000 in
lemma measurable_discardedQuadraticKernelFrame {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (discardedQuadraticKernelFrame D N s t)) := by
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hQm : Measurable (Function.uncurry (discardedDifferenceKernel D N s)) :=
    measurable_discardedDifferenceKernel D N hs
  have htrans_m : Measurable (Function.uncurry
      (transposedKernel (discardedDifferenceKernel D N s))) := by
    have hfun : Function.uncurry (transposedKernel (discardedDifferenceKernel D N s)) =
        (Function.uncurry (discardedDifferenceKernel D N s)) ∘ Prod.swap := by
      funext p; rfl
    rw [hfun]
    exact hQm.comp measurable_swap
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  have h1 := measurable_kernelComposition (μ := vlasovMeasure f 0) hPm hQm
  have h2 := measurable_kernelComposition (μ := vlasovMeasure f 0) htrans_m hPm
  change Measurable (fun p : Phase × Phase =>
    kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
        (discardedDifferenceKernel D N s) p.1 p.2 +
      kernelComposition (vlasovMeasure f 0)
        (transposedKernel (discardedDifferenceKernel D N s))
        (D.ops.Pkernel N s t) p.1 p.2)
  exact h1.add h2

set_option maxHeartbeats 790000 in
/-- Equality of the kernel Hilbert-Schmidt square of the physical discarded
quadratic kernel and its fixed-frame form. -/
lemma kernelHSSq_discardedQuadraticKernel_eq {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    kernelHSSq (vlasovMeasure f s)
        (exactCoulombBackwardDiscardedQuadraticKernel D N s t) =
      kernelHSSq (vlasovMeasure f 0) (discardedQuadraticKernelFrame D N s t) := by
  have hsf : SoftProfileCoulomb T0 f := D.base.limiting
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have htT0 : t ∈ softTimeInterval T0 := ⟨ht.1, ht.2.trans hT⟩
  have hf := hsf
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hTpos : 0 < T0 := D.base.hT0
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega : 0 < N)
  have hPb : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N :=
    fun z z' => hCP N hN s hsT0 t htT0 z z'
  have hCPd0 : 0 ≤ CP / softCutoffScale σ N := div_nonneg hCP0 hdpos.le
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hsT0 t htT0).continuous.measurable
  have hQm : Measurable (Function.uncurry (discardedDifferenceKernel D N s)) :=
    measurable_discardedDifferenceKernel D N hsT0
  obtain ⟨Cdisc, hCdisc0, hcol, hrow⟩ := discardedDifferenceKernel_l1_bounds D hN hsT0
  have hQcol : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |discardedDifferenceKernel D N s w z'|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cdisc := hcol
  have hqcol : ∀ z : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal
        |transposedKernel (discardedDifferenceKernel D N s) z w|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cdisc := by
    intro z
    simpa [transposedKernel] using hQcol z
  have htrans_m : Measurable (Function.uncurry
      (transposedKernel (discardedDifferenceKernel D N s))) := by
    have hfun : Function.uncurry (transposedKernel (discardedDifferenceKernel D N s)) =
        (Function.uncurry (discardedDifferenceKernel D N s)) ∘ Prod.swap := by
      funext p; rfl
    rw [hfun]
    exact hQm.comp measurable_swap
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hsf hTpos
  have hFm : Measurable (Function.uncurry (discardedQuadraticKernelFrame D N s t)) :=
    measurable_discardedQuadraticKernelFrame D hN hsT0 htT0
  have hFb : ∀ z z', |discardedQuadraticKernelFrame D N s t z z'| ≤
      2 * ((CP / softCutoffScale σ N) * Cdisc) := by
    intro z z'
    have h1 := abs_kernelComposition_le_of_lintegral_col hPm hQm hCPd0 hCdisc0 hPb hQcol z z'
    have h2 := abs_kernelComposition_le_of_lintegral_row htrans_m hPm hCdisc0 hCPd0 hPb hqcol z z'
    calc |discardedQuadraticKernelFrame D N s t z z'|
        = |kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
            (discardedDifferenceKernel D N s) z z' +
          kernelComposition (vlasovMeasure f 0)
            (transposedKernel (discardedDifferenceKernel D N s))
            (D.ops.Pkernel N s t) z z'| := rfl
      _ ≤ |kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
            (discardedDifferenceKernel D N s) z z'| +
          |kernelComposition (vlasovMeasure f 0)
            (transposedKernel (discardedDifferenceKernel D N s))
            (D.ops.Pkernel N s t) z z'| := abs_add_le _ _
      _ ≤ (CP / softCutoffScale σ N) * Cdisc +
          Cdisc * (CP / softCutoffScale σ N) := add_le_add h1 h2
      _ = 2 * ((CP / softCutoffScale σ N) * Cdisc) := by ring
  have hpull : exactCoulombBackwardDiscardedQuadraticKernel D N s t =
      fun z z' => discardedQuadraticKernelFrame D N s t (D.Φ 0 s z) (D.Φ 0 s z') := by
    funext z z'
    exact exactCoulombBackwardDiscardedQuadraticKernel_eq_pullback D hT hN hs ht z z'
  rw [hpull]
  exact kernelHSSq_pullback_backward_eq D hsT0 hFm hFb

end RieszChaos.ProofsB
