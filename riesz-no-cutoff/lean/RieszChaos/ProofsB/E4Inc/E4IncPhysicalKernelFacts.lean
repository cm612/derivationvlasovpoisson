module

public import RieszChaos.ProofsB.E4Inc.E4IncIncrementDecomp
public import RieszChaos.ProofsB.E4Inc.E4IncConditionedPairCore
public import RieszChaos.ProofsB.E4Inc.E4IncTripleKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- The physical increment kernel is `C¹` in the phase pair. -/
lemma physIncrementKernel_contDiff
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {s t t' : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun p : Phase × Phase => physIncrementKernel D N s t t' p.1 p.2) := by
  have h₁ := exactCoulombPhysicalKernel_contDiff (D := D) (N := N) hs ht'
  have h₂ := exactCoulombPhysicalKernel_contDiff (D := D) (N := N) hs ht
  have hfun : (fun p : Phase × Phase => physIncrementKernel D N s t t' p.1 p.2) =
      fun p : Phase × Phase =>
        exactCoulombPhysicalKernel D N t' s p.1 p.2 -
          exactCoulombPhysicalKernel D N t s p.1 p.2 := by
    funext p
    rfl
  rw [hfun]
  exact h₁.sub h₂

/-- Measurability of the velocity gradient `beG` of the physical increment
kernel. -/
lemma beG_physIncrementKernel_measurable
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {s t t' : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase =>
      beG (physIncrementKernel D N s t t') p.1 p.2) :=
  be_beG_measurable (physIncrementKernel_contDiff D hs ht ht')

private lemma measurable_phiBackward_slice
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    Measurable (fun z : Phase => D.Φ 0 s z) := by
  have h := D.frame.contDiffOn_backward
  have hc : ContDiffOn ℝ 1 (fun z : Phase => D.Φ 0 s z) (Set.univ : Set Phase) :=
    ContDiffOn.comp (g := fun q : ℝ × Phase => D.Φ 0 q.1 q.2)
      (f := fun z : Phase => ((s, z) : ℝ × Phase))
      (t := softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
      (s := (Set.univ : Set Phase)) h
      (contDiffOn_const.prodMk contDiffOn_id) (fun z _ => ⟨hs, mem_univ _⟩)
  exact (contDiffOn_univ.mp hc).continuous.measurable

/-- Centring of the physical increment kernel in its second variable under
`vlasovMeasure f s`. -/
lemma physIncrementKernel_centred_second
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z : Phase) :
    ∫ z' : Phase, physIncrementKernel D N s t t' z z' ∂(vlasovMeasure f s) = 0 := by
  have hNpos : 0 < N := by omega
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs).map_eq
    rw [← hmap]
    infer_instance
  let u : Phase := D.Φ 0 s z
  let F : Phase → ℝ := fun w => qKernelD D N s t t' u w
  have hFm : AEStronglyMeasurable F (vlasovMeasure f 0) := by
    have hP₁ := measurable_Pkernel_operator D.ops N hs ht'
    have hP₂ := measurable_Pkernel_operator D.ops N hs ht
    have hm₁ : Measurable (fun w : Phase => D.ops.Pkernel N s t' u w) :=
      hP₁.comp (measurable_const.prodMk measurable_id)
    have hm₂ : Measurable (fun w : Phase => D.ops.Pkernel N s t u w) :=
      hP₂.comp (measurable_const.prodMk measurable_id)
    have hfun : F = fun w : Phase =>
        D.ops.Pkernel N s t' u w - D.ops.Pkernel N s t u w := by
      funext w; rfl
    rw [hfun]
    exact (hm₁.sub hm₂).aestronglyMeasurable
  have hchg : ∫ y : Phase, F y ∂(vlasovMeasure f 0) =
      ∫ z' : Phase, physIncrementKernel D N s t t' z z' ∂(vlasovMeasure f s) := by
    have hmp := D.frame.pushes_measure_backward s hs
    have hFm' : AEStronglyMeasurable F (Measure.map (D.Φ 0 s) (vlasovMeasure f s)) := by
      rwa [hmp.map_eq]
    rw [← hmp.map_eq, integral_map (measurable_phiBackward_slice D hs).aemeasurable]
    · rfl
    · exact hFm'
  have hcent := D.ops.Pkernel_centred N s hs t' ht'
  have hcent2 := D.ops.Pkernel_centred N s hs t ht
  have hFzero : ∫ w : Phase, F w ∂(vlasovMeasure f 0) = 0 := by
    have hsplit : F = fun w : Phase =>
        D.ops.Pkernel N s t' u w - D.ops.Pkernel N s t u w := by
      funext w; rfl
    have hI₁ : Integrable (fun w : Phase => D.ops.Pkernel N s t' u w)
        (vlasovMeasure f 0) := by
      obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
      have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
      refine integrable_bdd_prob ?_ (C := CP / softCutoffScale σ N) (fun w => ?_)
      · exact (measurable_Pkernel_operator D.ops N hs ht').comp
          (measurable_const.prodMk measurable_id)
      · simpa [div_eq_mul_inv] using hCP N hN s hs t' ht' u w
    have hI₂ : Integrable (fun w : Phase => D.ops.Pkernel N s t u w)
        (vlasovMeasure f 0) := by
      obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
      have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
      refine integrable_bdd_prob ?_ (C := CP / softCutoffScale σ N) (fun w => ?_)
      · exact (measurable_Pkernel_operator D.ops N hs ht).comp
          (measurable_const.prodMk measurable_id)
      · simpa [div_eq_mul_inv] using hCP N hN s hs t ht u w
    rw [hsplit, integral_sub hI₁ hI₂, hcent.1 u, hcent2.1 u, sub_zero]
  rw [← hchg]
  exact hFzero

/-- Centring of the physical increment kernel in its first variable under
`vlasovMeasure f s`. -/
lemma physIncrementKernel_centred_first
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z' : Phase) :
    ∫ z : Phase, physIncrementKernel D N s t t' z z' ∂(vlasovMeasure f s) = 0 := by
  have hNpos : 0 < N := by omega
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs).map_eq
    rw [← hmap]
    infer_instance
  let v : Phase := D.Φ 0 s z'
  let F : Phase → ℝ := fun w => qKernelD D N s t t' w v
  have hFm : AEStronglyMeasurable F (vlasovMeasure f 0) := by
    have hP₁ := measurable_Pkernel_operator D.ops N hs ht'
    have hP₂ := measurable_Pkernel_operator D.ops N hs ht
    have hm₁ : Measurable (fun w : Phase => D.ops.Pkernel N s t' w v) :=
      hP₁.comp (measurable_id.prodMk measurable_const)
    have hm₂ : Measurable (fun w : Phase => D.ops.Pkernel N s t w v) :=
      hP₂.comp (measurable_id.prodMk measurable_const)
    have hfun : F = fun w : Phase =>
        D.ops.Pkernel N s t' w v - D.ops.Pkernel N s t w v := by
      funext w; rfl
    rw [hfun]
    exact (hm₁.sub hm₂).aestronglyMeasurable
  have hchg : ∫ y : Phase, F y ∂(vlasovMeasure f 0) =
      ∫ z : Phase, physIncrementKernel D N s t t' z z' ∂(vlasovMeasure f s) := by
    have hmp := D.frame.pushes_measure_backward s hs
    have hFm' : AEStronglyMeasurable F (Measure.map (D.Φ 0 s) (vlasovMeasure f s)) := by
      rwa [hmp.map_eq]
    rw [← hmp.map_eq, integral_map (measurable_phiBackward_slice D hs).aemeasurable]
    · rfl
    · exact hFm'
  have hcent := D.ops.Pkernel_centred N s hs t' ht'
  have hcent2 := D.ops.Pkernel_centred N s hs t ht
  have hFzero : ∫ w : Phase, F w ∂(vlasovMeasure f 0) = 0 := by
    have hsplit : F = fun w : Phase =>
        D.ops.Pkernel N s t' w v - D.ops.Pkernel N s t w v := by
      funext w; rfl
    have hI₁ : Integrable (fun w : Phase => D.ops.Pkernel N s t' w v)
        (vlasovMeasure f 0) := by
      obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
      have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
      refine integrable_bdd_prob ?_ (C := CP / softCutoffScale σ N) (fun w => ?_)
      · exact (measurable_Pkernel_operator D.ops N hs ht').comp
          (measurable_id.prodMk measurable_const)
      · simpa [div_eq_mul_inv] using hCP N hN s hs t' ht' w v
    have hI₂ : Integrable (fun w : Phase => D.ops.Pkernel N s t w v)
        (vlasovMeasure f 0) := by
      obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
      have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
      refine integrable_bdd_prob ?_ (C := CP / softCutoffScale σ N) (fun w => ?_)
      · exact (measurable_Pkernel_operator D.ops N hs ht).comp
          (measurable_id.prodMk measurable_const)
      · simpa [div_eq_mul_inv] using hCP N hN s hs t ht w v
    rw [hsplit, integral_sub hI₁ hI₂, hcent.2 v, hcent2.2 v, sub_zero]
  rw [← hchg]
  exact hFzero

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- General centring of the velocity gradient under a probability measure,
by differentiation under the integral. -/
lemma beG_cent_of_centred {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C)
    (hQg : ∀ z z' : Phase, ‖beG Q z z'‖ ≤ C)
    (hcent : ∀ z : Phase, ∫ z', Q z z' ∂μ = 0) (x : Phase) :
    ∫ y, beG Q x y ∂μ = 0 := by
  have hPd : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2) :=
    hQ.differentiable (by simp)
  have hPc : Continuous (fun p : Phase × Phase => Q p.1 p.2) := hQ.continuous
  have hdc : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
    hQ.continuous_fderiv (by simp)
  set F' : Pos → Phase → (Pos →L[ℝ] ℝ) := fun v y =>
    fderiv ℝ (fun u : Pos => Q (x.1, u) y) v with hF'
  have hFb : ∀ v : Pos, ∀ y : Phase, ‖F' v y‖ ≤ C := by
    intro v y
    have hn : ‖fderiv ℝ (fun u : Pos => Q (x.1, u) y) v‖
        = ‖gradient (fun u : Pos => Q (x.1, u) y) v‖ := by
      unfold gradient
      exact ((InnerProductSpace.toDual ℝ Pos).symm.norm_map _).symm
    have := hQg (x.1, v) y
    simp only [beG] at this
    exact hn.trans_le this
  have hFc : ∀ v : Pos, Continuous (fun y : Phase => F' v y) := by
    intro v
    have e : (fun y : Phase => F' v y) = fun y : Phase =>
        (fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) ((x.1, v), y)).comp
          ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0) := by
      funext y
      exact be_fderiv_slice2 (P := fun q : Phase × Phase => Q q.1 q.2) hPd x.1 v y
    rw [e]
    exact (hdc.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hFm : AEStronglyMeasurable (F' x.2) μ :=
    (hFc x.2).aestronglyMeasurable
  have hFi : Integrable (F' x.2) μ :=
    Integrable.mono' (integrable_const C) hFm
      (Filter.Eventually.of_forall fun y => hFb x.2 y)
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun v y => Q (x.1, v) y) (F' := F') (x₀ := x.2) (s := Set.univ)
    (bound := fun _ => C)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun v =>
      (hPc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by
      refine Integrable.mono' (integrable_const C)
        (hPc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      exact hQb _ _)
    hFm
    (Filter.Eventually.of_forall fun y v _ => hFb v y)
    (integrable_const C)
    (Filter.Eventually.of_forall fun y v _ => by
      have h1 : DifferentiableAt ℝ (fun u : Pos => ((x.1, u), y)) v :=
        ((differentiableAt_const x.1).prodMk differentiableAt_id).prodMk
          (differentiableAt_const y)
      have h2 : DifferentiableAt ℝ (fun u : Pos => Q (x.1, u) y) v :=
        DifferentiableAt.comp (g := fun p : Phase × Phase => Q p.1 p.2) v
          (hPd ((x.1, v), y)) h1
      exact h2.hasFDerivAt)
  have hfun : (fun v : Pos => ∫ y, Q (x.1, v) y ∂μ) = fun _ => (0 : ℝ) :=
    funext fun v => hcent (x.1, v)
  rw [hfun] at hder
  have hI0 : ∫ y, F' x.2 y ∂μ = 0 :=
    ((hasFDerivAt_const (0 : ℝ) x.2).unique hder).symm
  have hcomp := LinearIsometry.integral_comp_comm
    (InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry
    (fun y => F' x.2 y) (μ := μ)
  have hg : (fun y : Phase => beG Q x y) = fun y : Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm (F' x.2 y) := rfl
  rw [hg]
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hcomp
  rw [hcomp, hI0, map_zero]

/-- Centring of `beG` of the physical increment kernel. -/
lemma beG_physIncrementKernel_centred
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) {C : ℝ}
    (hQg : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ C)
    (x : Phase) :
    ∫ y : Phase, beG (physIncrementKernel D N s t t') x y
      ∂(vlasovMeasure f s) = 0 := by
  have hNpos : 0 < N := by omega
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs).map_eq
    rw [← hmap]
    infer_instance
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  let Cb : ℝ := 2 * (CP / softCutoffScale σ N)
  have hQb : ∀ z z', |physIncrementKernel D N s t t' z z'| ≤ Cb := by
    intro z z'
    have h₁ := hCP N hN s hs t' ht' (D.Φ 0 s z) (D.Φ 0 s z')
    have h₂ := hCP N hN s hs t ht (D.Φ 0 s z) (D.Φ 0 s z')
    have e : physIncrementKernel D N s t t' z z' =
        D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z') -
          D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z') := rfl
    rw [e]
    have hsub := abs_sub (D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z'))
      (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z'))
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h₁ h₂
    dsimp [Cb]
    linarith [abs_nonneg (D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z')),
      abs_nonneg (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z'))]
  let C' : ℝ := max C Cb
  have hQb' : ∀ z z', |physIncrementKernel D N s t t' z z'| ≤ C' :=
    fun z z' => (hQb z z').trans (le_max_right C Cb)
  have hQg' : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ C' :=
    fun z z' => (hQg z z').trans (le_max_left C Cb)
  exact beG_cent_of_centred (Q := physIncrementKernel D N s t t')
    (physIncrementKernel_contDiff D hs ht ht') hQb' hQg'
    (fun z => physIncrementKernel_centred_second D hN hs ht ht' z) x

end RieszChaos.ProofsB.E4Inc
