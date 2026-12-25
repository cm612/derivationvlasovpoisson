module

public import RieszChaos.ProofsB.E4Inc.E4IncPairCancellation
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple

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

/-- Change of variables on a product along a measure-preserving map. -/
private lemma soft_cov2 {g : Phase → Phase} {μs μ0 : Measure Phase} [SFinite μs]
    (hmp : MeasurePreserving g μs μ0) {G : Phase × Phase → ℝ} (hG : Measurable G) :
    ∫ p, G p ∂(μ0.prod μ0) = ∫ p, G (Prod.map g g p) ∂(μs.prod μs) := by
  rw [← hmp.map_eq, Measure.map_prod_map μs μs hmp.measurable hmp.measurable,
    integral_map (hmp.measurable.prodMap hmp.measurable).aemeasurable hG.aestronglyMeasurable]

/-- **Physical cancellation identity.**  For the physical increment kernel
`Q = P_{s,t'} - P_{s,t}` and the centred regularised force kernel at cutoff
`a`, the overall mean of the repeated-pair kernel is the negative of the
`kernelPairing` term in the increment decomposition (with
`qKernelD = P_{s,t'} - P_{s,t}` and the pulled-back regularised kernel at
the same cutoff `a`). -/
theorem physIncrement_pairOverallMean_eq_neg_kernelPairing
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) (ht' : t' ∈ softTimeInterval T0)
    {a : ℝ} (ha : 0 < a)
    {Mg : ℝ} (hQg_bd : ∀ z z',
      ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg) :
    pairOverallMean (vlasovMeasure f s)
        (fun x y : Phase =>
          inner ℝ (beG (physIncrementKernel D N s t t') x y)
            (regularisedForceKernel 2 χ a f s x y))
      = - kernelPairing (vlasovMeasure f 0)
          (qKernelD D N s t t')
          (regularisedPulledBackKernel 2 χ a f D.Φ s) := by
  classical
  let μs := vlasovMeasure f s
  let μ0 := vlasovMeasure f 0
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let Td : Phase → Phase → ℝ := regularisedPulledBackKernel 2 χ a f D.Φ s
  haveI hprobs : IsProbabilityMeasure μs := by
    have hmap := (D.frame.pushes_measure s hs).map_eq
    dsimp [μs]
    rw [← hmap]
    infer_instance
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  -- bound on the physical increment kernel `Q`
  have hNpos : 0 < N := by omega
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  let Cb : ℝ := 2 * (CP / softCutoffScale σ N)
  have hQb : ∀ z z' : Phase, |Q z z'| ≤ Cb := by
    intro z z'
    have h₁ := hCP N hN s hs t' ht' (D.Φ 0 s z) (D.Φ 0 s z')
    have h₂ := hCP N hN s hs t ht (D.Φ 0 s z) (D.Φ 0 s z')
    have e : Q z z' = D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z') -
        D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z') := rfl
    rw [e]
    have hsub := abs_sub (D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z'))
      (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z'))
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h₁ h₂
    dsimp [Cb]
    linarith [abs_nonneg (D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z')),
      abs_nonneg (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z'))]
  have hQcont : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) :=
    physIncrementKernel_contDiff (N := N) D hs ht ht'
  have hQcent : ∀ x : Phase, ∫ y : Phase, Q x y ∂μs = 0 :=
    fun x => physIncrementKernel_centred_second D hN hs ht ht' x
  -- apply the generic cancellation identity
  have hcancel := pairOverallMean_beG_eq_neg_pairing hf hT0 hs hχ ha
    (Q := Q) hQcont hQb hQg_bd hQcent
  -- measurability and bounds for `Td`, the pulled-back kernel
  obtain ⟨CE, hCE0, hCE⟩ := ecm1_regField_bound hf hT0 hχ
  obtain ⟨Bs, hBs0, hBs⟩ := ecm1_score_bound hf
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hLnorm : ∀ x y : Phase,
      ‖regularisedForceKernel 2 χ a f s x y‖ ≤ a ^ (-2 : ℝ) + CE := by
    intro x y
    have hEq : regularisedForceKernel 2 χ a f s x y =
        regularisedKernel 2 χ a (position x - position y) -
          regularisedRieszField 2 χ a f s (position x) := rfl
    rw [hEq]
    exact (norm_sub_le _ _).trans (add_le_add
      (pr_regKernel_bound hα hχ ha (position x - position y))
      (hCE a s hs (position x)))
  have hTdb : ∀ z z' : Phase, |Td z z'| ≤ Bs * (a ^ (-2 : ℝ) + CE) := by
    intro z z'
    have hEq : Td z z' = inner ℝ (velocityScore f s (D.Φ s 0 z))
        (regularisedForceKernel 2 χ a f s (D.Φ s 0 z) (D.Φ s 0 z')) := rfl
    rw [hEq]
    calc |inner ℝ (velocityScore f s (D.Φ s 0 z))
          (regularisedForceKernel 2 χ a f s (D.Φ s 0 z) (D.Φ s 0 z'))|
        ≤ ‖velocityScore f s (D.Φ s 0 z)‖ *
            ‖regularisedForceKernel 2 χ a f s (D.Φ s 0 z) (D.Φ s 0 z')‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ Bs * (a ^ (-2 : ℝ) + CE) :=
          mul_le_mul (hBs s hs (D.Φ s 0 z))
            (hLnorm (D.Φ s 0 z) (D.Φ s 0 z')) (norm_nonneg _) hBs0
  have hQkb : ∀ z z' : Phase, |qKernelD D N s t t' z z'| ≤ Cb := by
    intro z z'
    have h₁ := hCP N hN s hs t' ht' z z'
    have h₂ := hCP N hN s hs t ht z z'
    have e : qKernelD D N s t t' z z' =
        D.ops.Pkernel N s t' z z' - D.ops.Pkernel N s t z z' := rfl
    rw [e]
    have hsub := abs_sub (D.ops.Pkernel N s t' z z') (D.ops.Pkernel N s t z z')
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h₁ h₂
    dsimp [Cb]
    linarith [abs_nonneg (D.ops.Pkernel N s t' z z'),
      abs_nonneg (D.ops.Pkernel N s t z z')]
  -- the product kernel in `kernelPairing`
  let G1 : Phase × Phase → ℝ := fun p =>
    qKernelD D N s t t' p.1 p.2 * Td p.1 p.2
  have hG1m : Measurable G1 := by
    have hP1m : Measurable (Function.uncurry (D.ops.Pkernel N s t')) :=
      measurable_Pkernel_operator D.ops N hs ht'
    have hP2m : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
      measurable_Pkernel_operator D.ops N hs ht
    have hQkm : Measurable (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) := by
      have hsub := hP1m.sub hP2m
      change Measurable (fun p : Phase × Phase =>
        D.ops.Pkernel N s t' p.1 p.2 - D.ops.Pkernel N s t p.1 p.2)
      exact hsub
    have hTdm : Measurable (fun p : Phase × Phase => Td p.1 p.2) := by
      have hK := measurable_regularisedLinearisedKernel_soft (χ := χ) (f := f) hχ hf hs ha.le
      have hΦmeas : Measurable (D.Φ s 0) := (D.frame.pushes_measure s hs).measurable
      have hpair : Measurable (fun p : Phase × Phase =>
          (D.Φ s 0 p.1, D.Φ s 0 p.2)) :=
        (hΦmeas.comp measurable_fst).prodMk (hΦmeas.comp measurable_snd)
      have hcomp := hK.comp hpair
      change Measurable (Function.uncurry Td)
      unfold Td regularisedPulledBackKernel Function.uncurry
      exact hcomp
    exact hQkm.mul hTdm
  have hG1_bd : ∀ p : Phase × Phase,
      |G1 p| ≤ Cb * (Bs * (a ^ (-2 : ℝ) + CE)) := by
    intro p
    rw [show G1 p = qKernelD D N s t t' p.1 p.2 * Td p.1 p.2 from rfl, abs_mul]
    exact mul_le_mul (hQkb p.1 p.2) (hTdb p.1 p.2) (abs_nonneg _) (by
      have hCb0 : 0 ≤ Cb := by
        have : 0 ≤ CP / softCutoffScale σ N :=
          div_nonneg hCP0 (softCutoffScale_pos hNpos).le
        dsimp [Cb]; linarith
      exact hCb0)
  have hG1_int : Integrable G1 ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    integrable_bdd_prob hG1m (fun p => hG1_bd p)
  -- `kernelPairing` as a product integral
  have hpair_eq : kernelPairing (vlasovMeasure f 0)
      (qKernelD D N s t t') (regularisedPulledBackKernel 2 χ a f D.Φ s) =
      ∫ p : Phase × Phase, G1 p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    unfold kernelPairing
    change (∫ z : Phase, ∫ z' : Phase, G1 (z, z')
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) = _
    exact (integral_prod (fun p : Phase × Phase => G1 p) hG1_int).symm
  -- change variables to time `s`
  have hcov := soft_cov2 (g := D.Φ 0 s) (μs := vlasovMeasure f s)
    (μ0 := vlasovMeasure f 0) (D.frame.pushes_measure_backward s hs) hG1m
  have hinv : ∀ x : Phase, D.Φ s 0 (D.Φ 0 s x) = x := by
    intro x
    rw [D.frame.composition s hs 0 h0 s hs x, D.frame.identity s hs x]
  have hfun : ∀ p : Phase × Phase,
      G1 (Prod.map (D.Φ 0 s) (D.Φ 0 s) p) =
        Q p.1 p.2 * inner ℝ (velocityScore f s p.1)
          (regularisedForceKernel 2 χ a f s p.1 p.2) := by
    intro p
    have hQcomp : qKernelD D N s t t' (D.Φ 0 s p.1) (D.Φ 0 s p.2) = Q p.1 p.2 := by
      dsimp [Q, qKernelD, physIncrementKernel, exactCoulombPhysicalKernel]
    have hTdcomp : Td (D.Φ 0 s p.1) (D.Φ 0 s p.2) =
        inner ℝ (velocityScore f s p.1)
          (regularisedForceKernel 2 χ a f s p.1 p.2) := by
      dsimp [Td, regularisedPulledBackKernel, regularisedLinearisedKernel]
      rw [hinv p.1, hinv p.2]
    dsimp [G1, Prod.map]
    rw [hQcomp, hTdcomp]
  -- integrability on the time-`s` product
  have hG2_int : Integrable (fun p : Phase × Phase =>
      Q p.1 p.2 * inner ℝ (velocityScore f s p.1)
        (regularisedForceKernel 2 χ a f s p.1 p.2))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := by
      have h := hQcont.continuous.measurable
      change Measurable (fun p : Phase × Phase => Q p.1 p.2)
      exact h
    have hψm : Measurable (fun p : Phase × Phase => velocityScore f s p.1) :=
      (ecm1_score_continuous hf hT0 hs).measurable.comp measurable_fst
    have hLm : Measurable (fun p : Phase × Phase =>
        regularisedForceKernel 2 χ a f s p.1 p.2) := by
      have h := regularisedForceKernel_measurable D hs ha
      change Measurable (fun p : Phase × Phase =>
        regularisedForceKernel 2 χ a f s p.1 p.2)
      exact h
    have hinner_m : Measurable (fun p : Phase × Phase =>
        inner ℝ (velocityScore f s p.1)
          (regularisedForceKernel 2 χ a f s p.1 p.2)) := by
      have hh : Measurable (fun p : Phase × Phase =>
          inner ℝ (velocityScore f s p.1)
            (regularisedForceKernel 2 χ a f s p.1 p.2)) :=
        continuous_inner.measurable.comp (hψm.prodMk hLm)
      exact hh
    have hCb0 : 0 ≤ Cb := by
      have : 0 ≤ CP / softCutoffScale σ N :=
        div_nonneg hCP0 (softCutoffScale_pos hNpos).le
      dsimp [Cb]; linarith
    refine integrable_bdd_prob (hQm.mul hinner_m)
      (C := Cb * (Bs * (a ^ (-2 : ℝ) + CE))) (fun p => ?_)
    rw [abs_mul]
    have hψb : |inner ℝ (velocityScore f s p.1)
        (regularisedForceKernel 2 χ a f s p.1 p.2)| ≤ Bs * (a ^ (-2 : ℝ) + CE) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hBs s hs p.1) (hLnorm p.1 p.2) (norm_nonneg _) hBs0)
    exact mul_le_mul (hQb p.1 p.2) hψb (abs_nonneg _) hCb0
  -- conclude
  rw [hcancel]
  have hdouble_pair : ∫ x : Phase, ∫ y : Phase,
        Q x y * inner ℝ (velocityScore f s x)
          (regularisedForceKernel 2 χ a f s x y)
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)
      = kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
          (regularisedPulledBackKernel 2 χ a f D.Φ s) := by
    calc ∫ x : Phase, ∫ y : Phase,
          Q x y * inner ℝ (velocityScore f s x)
            (regularisedForceKernel 2 χ a f s x y)
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)
        = ∫ p : Phase × Phase,
            Q p.1 p.2 * inner ℝ (velocityScore f s p.1)
              (regularisedForceKernel 2 χ a f s p.1 p.2)
            ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
            rw [integral_prod (fun p : Phase × Phase =>
              Q p.1 p.2 * inner ℝ (velocityScore f s p.1)
                (regularisedForceKernel 2 χ a f s p.1 p.2)) hG2_int]
        _ = ∫ p : Phase × Phase, G1 (Prod.map (D.Φ 0 s) (D.Φ 0 s) p)
              ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
            apply integral_congr_ae
            filter_upwards with p
            exact (hfun p).symm
        _ = ∫ p : Phase × Phase, G1 p
              ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := hcov.symm
        _ = kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
              (regularisedPulledBackKernel 2 χ a f D.Φ s) := hpair_eq.symm
  rw [hdouble_pair]

end RieszChaos.ProofsB.E4Inc
