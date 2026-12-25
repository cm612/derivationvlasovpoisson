module

public import RieszChaos.ProofsB.E4Inc.E4TripleProjection
public import RieszChaos.ProofsB.E4Inc.E4IncQuadraticSub
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalKernelFacts
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple
public import RieszChaos.ProofsB.E4Inc.E4IncConditionedPairCore
public import RieszChaos.ProofsB.E4Inc.E4IncIncrementDecomp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- The two-particle kernel `Q^T ∘ T^R + (T^R)^T ∘ Q`, with
`Q = physIncrementKernel` and `T^R = regularisedLinearisedKernel` at cutoff
`R`.  This is the symmetrised linear quadratic-kernel block. -/
noncomputable def physIncCompKernel (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t t' : ℝ) (R : ℝ) : Phase → Phase → ℝ :=
  fun x y =>
    kernelComposition (vlasovMeasure f s)
        (transposedKernel (physIncrementKernel D N s t t'))
        (regularisedLinearisedKernel 2 χ R f s) x y +
      kernelComposition (vlasovMeasure f s)
        (transposedKernel (regularisedLinearisedKernel 2 χ R f s))
        (physIncrementKernel D N s t t') x y

/-- The quadratic-kernel increment as written by
`exactCoulombBackwardTruncatedQuadraticKernel_sub`. -/
noncomputable def physIncQuadCompKernel (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t t' : ℝ) : Phase → Phase → ℝ :=
  fun z z' =>
    kernelComposition (vlasovMeasure f s) (physIncrementKernel D N s t t')
        (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
      kernelComposition (vlasovMeasure f s)
        (transposedKernel
          (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s))
        (physIncrementKernel D N s t t') z z'

lemma pairKernelAverage_const_mul_e4 {N : ℕ} (c : ℝ)
    (P : Phase → Phase → ℝ) (W : Config N) :
    pairKernelAverage (fun x y : Phase => c * P x y) W =
      c * pairKernelAverage P W := by
  unfold pairKernelAverage
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
      if i < j then c * P (W i) (W j) else 0) =
      c * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then P (W i) (W j) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> simp [hij]
  rw [hsum]
  ring

private lemma physIncQuadCompKernel_eq_sub
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    physIncQuadCompKernel D N s t t' z z' =
      physIncCompKernel D N s t t' (exactTruncationScale N) z z' -
        physIncCompKernel D N s t t' (softCutoffScale σ N) z z' := by
  classical
  let μ := vlasovMeasure f s
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let Ta : Phase → Phase → ℝ :=
    regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s
  let Td : Phase → Phase → ℝ :=
    regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s
  haveI hprobs : IsProbabilityMeasure μ := by
    have hmap := (D.frame.pushes_measure s hs).map_eq
    dsimp [μ]
    rw [← hmap]
    infer_instance
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  have hTa_bd : ∀ z z', |Ta z z'| ≤ Bψ * (2 * exactTruncationScale N ^ (-2 : ℝ)) := by
    intro z z'
    exact abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs ha hCρ0 hρs
      hBψ0 hψs hρint z z'
  have hTd_bd : ∀ z z', |Td z z'| ≤ Bψ * (2 * softCutoffScale σ N ^ (-2 : ℝ)) := by
    intro z z'
    exact abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs hd hCρ0 hρs
      hBψ0 hψs hρint z z'
  let CQ : ℝ := 2 * (CP / softCutoffScale σ N)
  have hCQ0 : 0 ≤ CQ := by
    have hd0 : 0 < softCutoffScale σ N := hd
    dsimp [CQ]
    exact mul_nonneg (by norm_num) (div_nonneg hCP0 hd0.le)
  have hQ_bd : ∀ z z', |Q z z'| ≤ CQ := by
    intro x y
    have h₁ := hCP N hN s hs t' ht' (D.Φ 0 s x) (D.Φ 0 s y)
    have h₂ := hCP N hN s hs t ht (D.Φ 0 s x) (D.Φ 0 s y)
    have hsub := abs_sub (D.ops.Pkernel N s t' (D.Φ 0 s x) (D.Φ 0 s y))
      (D.ops.Pkernel N s t (D.Φ 0 s x) (D.Φ 0 s y))
    have h1' : |D.ops.Pkernel N s t' (D.Φ 0 s x) (D.Φ 0 s y)| ≤
        CP / softCutoffScale σ N := h₁
    have h2' : |D.ops.Pkernel N s t (D.Φ 0 s x) (D.Φ 0 s y)| ≤
        CP / softCutoffScale σ N := h₂
    have e : Q x y = D.ops.Pkernel N s t' (D.Φ 0 s x) (D.Φ 0 s y) -
        D.ops.Pkernel N s t (D.Φ 0 s x) (D.Φ 0 s y) := rfl
    rw [e]
    calc |D.ops.Pkernel N s t' (D.Φ 0 s x) (D.Φ 0 s y) -
          D.ops.Pkernel N s t (D.Φ 0 s x) (D.Φ 0 s y)|
        ≤ |D.ops.Pkernel N s t' (D.Φ 0 s x) (D.Φ 0 s y)| +
            |D.ops.Pkernel N s t (D.Φ 0 s x) (D.Φ 0 s y)| := hsub
      _ ≤ CQ := by
          dsimp [CQ]
          linarith
  have hQmeas : Measurable (Function.uncurry Q) := by
    have hcd : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) :=
      physIncrementKernel_contDiff D hs ht ht'
    exact hcd.continuous.measurable
  have hQcont : Continuous (fun p : Phase × Phase => Q p.1 p.2) :=
    (physIncrementKernel_contDiff D hs ht ht').continuous
  have hTa_meas : Measurable (fun p : Phase × Phase => Ta p.1 p.2) :=
    measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
  have hTd_meas : Measurable (fun p : Phase × Phase => Td p.1 p.2) :=
    measurable_regularisedLinearisedKernel_soft hχ hf hs hd.le
  -- bounded measurability of the four slices
  have hint_QT (R : Phase → Phase → ℝ)
      (hRm : Measurable (fun p : Phase × Phase => R p.1 p.2))
      {CR : ℝ} (hCR : ∀ u v : Phase, |R u v| ≤ CR) (x y : Phase) :
      Integrable (fun w : Phase => Q x w * R w y) μ := by
    refine integrable_bdd_prob ?_ (C := CQ * CR) (fun w => ?_)
    · exact (hQmeas.comp (measurable_const.prodMk measurable_id)).mul
        (hRm.comp (measurable_id.prodMk measurable_const))
    · rw [abs_mul]
      exact mul_le_mul (hQ_bd x w) (hCR w y) (abs_nonneg _) hCQ0
  have hint_TQ (R : Phase → Phase → ℝ)
      (hRm : Measurable (fun p : Phase × Phase => R p.1 p.2))
      {CR : ℝ} (hCR : ∀ u v : Phase, |R u v| ≤ CR) (x y : Phase) :
      Integrable (fun w : Phase => R w x * Q w y) μ := by
    refine integrable_bdd_prob ?_ (C := CR * CQ) (fun w => ?_)
    · exact (hRm.comp (measurable_id.prodMk measurable_const)).mul
        (hQmeas.comp (measurable_id.prodMk measurable_const))
    · rw [abs_mul]
      exact mul_le_mul (hCR w x) (hQ_bd w y) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hCR w x))
  -- slice measurability of `Q w z'` and `Q w z`
  have hQ_left (y : Phase) : Measurable (fun w : Phase => Q w y) := by
    have h := hQmeas.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Phase => y))
    change Measurable (fun w : Phase => Q w y) at h
    exact h
  have hQ_right (x : Phase) : Measurable (fun w : Phase => Q x w) := by
    have h := hQmeas.comp ((measurable_const : Measurable fun _ : Phase => x).prodMk measurable_id)
    change Measurable (fun w : Phase => Q x w) at h
    exact h
  -- helper bound on `Ta - Td`
  let CTa : ℝ := Bψ * (2 * exactTruncationScale N ^ (-2 : ℝ))
  let CTd : ℝ := Bψ * (2 * softCutoffScale σ N ^ (-2 : ℝ))
  have hCTa0 : 0 ≤ CTa := by
    dsimp [CTa]
    exact mul_nonneg hBψ0 (by positivity)
  have hCTd0 : 0 ≤ CTd := by
    dsimp [CTd]
    exact mul_nonneg hBψ0 (by positivity)
  -- first composition, split in the second kernel
  have hInt1a : Integrable (fun w : Phase => Q z w * Ta w z') μ :=
    hint_QT Ta hTa_meas hTa_bd z z'
  have hInt1d : Integrable (fun w : Phase => Q z w * Td w z') μ :=
    hint_QT Td hTd_meas hTd_bd z z'
  have hsplit1 : (∫ w : Phase, Q z w * (Ta w z' - Td w z') ∂μ) =
      (∫ w : Phase, Q z w * Ta w z' ∂μ) -
        ∫ w : Phase, Q z w * Td w z' ∂μ := by
    rw [← integral_sub hInt1a hInt1d]
    apply integral_congr_ae
    filter_upwards with w
    ring
  -- the first kernel uses symmetry of Q
  have hsym1 : (∫ w : Phase, Q w z * Ta w z' ∂μ) =
      ∫ w : Phase, Q z w * Ta w z' ∂μ := by
    apply integral_congr_ae
    filter_upwards with w
    change physIncrementKernel D N s t t' w z * Ta w z' =
      physIncrementKernel D N s t t' z w * Ta w z'
    rw [physIncrementKernel_symm D N hs ht ht' w z]
  have hsym2 : (∫ w : Phase, Q w z * Td w z' ∂μ) =
      ∫ w : Phase, Q z w * Td w z' ∂μ := by
    apply integral_congr_ae
    filter_upwards with w
    change physIncrementKernel D N s t t' w z * Td w z' =
      physIncrementKernel D N s t t' z w * Td w z'
    rw [physIncrementKernel_symm D N hs ht ht' w z]
  -- second composition, split in the first kernel
  have hInt2a : Integrable (fun w : Phase => Ta w z * Q w z') μ :=
    hint_TQ Ta hTa_meas hTa_bd z z'
  have hInt2d : Integrable (fun w : Phase => Td w z * Q w z') μ :=
    hint_TQ Td hTd_meas hTd_bd z z'
  have hsplit2 : (∫ w : Phase, (Ta w z - Td w z) * Q w z' ∂μ) =
      (∫ w : Phase, Ta w z * Q w z' ∂μ) -
        ∫ w : Phase, Td w z * Q w z' ∂μ := by
    rw [← integral_sub hInt2a hInt2d]
    apply integral_congr_ae
    filter_upwards with w
    ring
  -- unfold both sides
  unfold physIncQuadCompKernel physIncCompKernel kernelComposition transposedKernel
  simp only [exactCoulombBackwardQTruncated]
  change (∫ w : Phase, Q z w * (Ta w z' - Td w z') ∂μ) +
      (∫ w : Phase, (Ta w z - Td w z) * Q w z' ∂μ) =
    ((∫ w : Phase, Q w z * Ta w z' ∂μ) +
      (∫ w : Phase, Ta w z * Q w z' ∂μ)) -
    ((∫ w : Phase, Q w z * Td w z' ∂μ) +
      (∫ w : Phase, Td w z * Q w z' ∂μ))
  rw [hsplit1, hsplit2, hsym1, hsym2]
  ring

/-- **Exact cancellation of the `T^a` quadratic block.**  For
`Q = physIncrementKernel` and `L^a = regularisedForceKernel` at
`a = exactTruncationScale N`, the physical triple sum plus the linear
quadratic-kernel increment equals the sharp triple residual plus the
symmetrised pair block
`pairKernelAverage ((2/N) · S_a - S_d)`, where
`S_R = Q^T ∘ T^R + (T^R)^T ∘ Q` and `d = softCutoffScale σ N`. -/
theorem triple_add_quad_eq_residual_add_compSym
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) {Mg : ℝ}
    (hQg_bd : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg)
    (W : Config N) :
    let μ := vlasovMeasure f s
    let Q := physIncrementKernel D N s t t'
    let a : ℝ := exactTruncationScale N
    let d : ℝ := softCutoffScale σ N
    let L : Phase → Phase → Pos :=
      fun x y : Phase => regularisedForceKernel 2 χ a f s x y
    tripleDotSum (beG Q) L N W +
        pairKernelAverage
          (fun z z' : Phase =>
            kernelComposition μ Q
                (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
              kernelComposition μ
                (transposedKernel
                  (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s))
                Q z z') W =
      indeA (fun x y z : Phase =>
          tripleDotKernel (beG Q) L x y z -
            RieszChaos.ProofsB.inde_q μ (tripleDotKernel (beG Q) L) y z) N W +
        pairKernelAverage
          (fun x y : Phase =>
            (2 / (N : ℝ)) * physIncCompKernel D N s t t' a x y -
              physIncCompKernel D N s t t' d x y) W := by
  intro μ Q a d L
  have hN1 : 1 ≤ N := by omega
  have ha : 0 < a := by
    dsimp [a]
    exact exactTruncationScale_pos (by omega)
  -- decompose the triple sum and evaluate the pair projection
  have htri := tripleDotSum_eq_indeA_residual_add_indeT (N := N) hN μ (beG Q) L W
  have hqraw := physIncrement_indeT_triplePairProj_eq_neg_pairKernelAverage
    D hN1 hs ht ht' ha hQg_bd W
  have hPafun : (fun y z : Phase =>
      kernelComposition μ (transposedKernel Q)
          (regularisedLinearisedKernel 2 χ a f s) y z +
        kernelComposition μ (transposedKernel Q)
          (regularisedLinearisedKernel 2 χ a f s) z y) =
      physIncCompKernel D N s t t' a := by
    funext y z
    unfold physIncCompKernel kernelComposition transposedKernel
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    ring
  have hq' : indeT (inde_q μ (tripleDotKernel (beG Q) L)) N W =
      - pairKernelAverage (physIncCompKernel D N s t t' a) W := by
    rw [hPafun] at hqraw
    unfold triplePairProj at hqraw
    simpa only [μ, Q, a, L] using hqraw
  -- rewrite the quadratic composition kernel
  have hquad : (fun z z' : Phase =>
      kernelComposition μ Q
          (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
        kernelComposition μ
          (transposedKernel
            (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s))
          Q z z') =
      fun z z' : Phase =>
        physIncCompKernel D N s t t' a z z' -
          physIncCompKernel D N s t t' d z z' := by
    funext z z'
    exact physIncQuadCompKernel_eq_sub D hN1 hs ht ht' z z'
  -- combine
  rw [htri, hq', hquad]
  have hLdiff : pairKernelAverage
      (fun z z' : Phase =>
        physIncCompKernel D N s t t' a z z' -
          physIncCompKernel D N s t t' d z z') W =
      pairKernelAverage (physIncCompKernel D N s t t' a) W -
        pairKernelAverage (physIncCompKernel D N s t t' d) W :=
    (pairKernelAverage_sub_e4 (N := N)
      (physIncCompKernel D N s t t' a)
      (physIncCompKernel D N s t t' d) W).symm
  rw [hLdiff]
  have hRdiff : pairKernelAverage
      (fun x y : Phase =>
        (2 / (N : ℝ)) * physIncCompKernel D N s t t' a x y -
          physIncCompKernel D N s t t' d x y) W =
      (2 / (N : ℝ)) * pairKernelAverage (physIncCompKernel D N s t t' a) W -
        pairKernelAverage (physIncCompKernel D N s t t' d) W := by
    rw [← pairKernelAverage_sub_e4 (N := N)
      (fun x y : Phase => (2 / (N : ℝ)) * physIncCompKernel D N s t t' a x y)
      (physIncCompKernel D N s t t' d) W]
    rw [pairKernelAverage_const_mul_e4]
  rw [hRdiff]
  have hcoef' : (2 : ℝ) / (N : ℝ) =
      1 - ((N : ℝ)⁻¹ * ((N : ℝ) - 2)) := by
    field_simp
    ring
  rw [hcoef']
  ring

end RieszChaos.ProofsB.E4Inc
