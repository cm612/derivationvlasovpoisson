module

public import RieszChaos.ProofsB.EcTPair
public import RieszChaos.ProofsB.EcSCont

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- The chain-rule derivative of the pair term `(i,j)` along the trajectory `Z0`. -/
noncomputable def ect_pairDeriv (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)] (t : ℝ) (Z0 : Config N) (i j : Fin N)
    (s : ℝ) : ℝ :=
  ect_Aform D hN t (s, (D.S N s Z0 i, D.S N s Z0 j)) +
    fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
      (ect_F3 D (s, (D.S N s Z0 i, D.S N s Z0 j)))
      (fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
        (s, (D.S N s Z0 i, D.S N s Z0 j))
        (0, (rieszParticleField 2 (D.S N s Z0) i, rieszParticleField 2 (D.S N s Z0) j)))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- Continuity of the pair derivative along the trajectory on `[0,t]`. -/
lemma ect_pairDeriv_contOn (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {t : ℝ} (ht : t ∈ softTimeInterval T0) {Z0 : Config N} (hZ0 : IsCollisionFree Z0)
    (i j : Fin N) :
    ContinuousOn (fun s => ect_pairDeriv D hN t Z0 i j s) (Icc 0 t) := by
  have hcont : Continuous (fun u : ℝ => D.S N u Z0) := ect_traj_continuous (D.flow N) hZ0
  have hZi : Continuous (fun u : ℝ => D.S N u Z0 i) := (continuous_apply i).comp hcont
  have hZj : Continuous (fun u : ℝ => D.S N u Z0 j) := (continuous_apply j).comp hcont
  have hFi : Continuous (fun u : ℝ => rieszParticleField 2 (D.S N u Z0) i) :=
    (continuous_apply i).comp (ect_field_continuous (D.flow N) hZ0)
  have hFj : Continuous (fun u : ℝ => rieszParticleField 2 (D.S N u Z0) j) :=
    (continuous_apply j).comp (ect_field_continuous (D.flow N) hZ0)
  have hsub : MapsTo (fun s : ℝ => s) (Icc 0 t) (softTimeInterval T0) :=
    fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hA : ContinuousOn (fun s : ℝ => ect_Aform D hN t (s, (D.S N s Z0 i, D.S N s Z0 j)))
      (Icc 0 t) := by
    have hmap : ContinuousOn (fun s : ℝ => (s, (D.S N s Z0 i, D.S N s Z0 j)))
        (Icc 0 t) :=
      (continuous_id.prodMk (hZi.prodMk hZj)).continuousOn
    exact (ect_Aform_contOn D hT0 hN ht).comp hmap
      (fun s hs => ⟨hsub hs, mem_univ _⟩)
  have hB : ContinuousOn (fun s : ℝ =>
      fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
        (ect_F3 D (s, (D.S N s Z0 i, D.S N s Z0 j)))
        (fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
          (s, (D.S N s Z0 i, D.S N s Z0 j))
          (0, (rieszParticleField 2 (D.S N s Z0) i, rieszParticleField 2 (D.S N s Z0) j))))
      (Icc 0 t) := by
    have hmap : ContinuousOn (fun s : ℝ =>
        (s, ((D.S N s Z0 i, D.S N s Z0 j), (rieszParticleField 2 (D.S N s Z0) i,
          rieszParticleField 2 (D.S N s Z0) j))))
        (Icc 0 t) :=
      (continuous_id.prodMk ((hZi.prodMk hZj).prodMk (hFi.prodMk hFj))).continuousOn
    exact (ect_B_cont D hT0 hN ht).comp hmap
      (fun s hs => ⟨hsub hs, mem_univ _, mem_univ _⟩)
  exact hA.add hB

set_option synthInstance.maxHeartbeats 400000 in
/-- The path-summed pair derivative `(1/N) ∑_{i<j} ∂_s (pair kernel)` along `Z0`. -/
noncomputable def ect_pathSumDeriv (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)] (t : ℝ) (Z0 : Config N) (s : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then ect_pairDeriv D hN t Z0 i j s else 0

/-- The path-evaluated pair average `r ↦ pairKernelAverage (Pkernel N r t (Φ r ·)(Φ r ·)) (S r Z0)`. -/
noncomputable def ect_pathKernel (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (t : ℝ)
    (Z0 : Config N) (r : ℝ) : ℝ :=
  pairKernelAverage (fun z z' : Phase => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z'))
    (D.S N r Z0)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- Fixed-`T` path FTC: the transported derivative integrates to the initial-minus-final
pair average. -/
lemma ect_pkernel_FTC_fixed (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hT : 0 < T) (hTT0 : T ≤ T0) {Z0 : Config N} (hZ0 : IsCollisionFree Z0) :
    IntervalIntegrable (fun s : ℝ => softTransportDerivative T (D.S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r T (D.Φ 0 r z) (D.Φ 0 r z')) Z)
        s (D.S N s Z0)) volume 0 T ∧
      (∫ s in (0 : ℝ)..T, softTransportDerivative T (D.S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r T (D.Φ 0 r z) (D.Φ 0 r z')) Z)
        s (D.S N s Z0)) =
        - pairKernelAverage (fun z z' : Phase => D.ops.Pkernel N 0 T z z') Z0 := by
  have hTm : T ∈ softTimeInterval T0 := ⟨hT.le, hTT0⟩
  have hmem : ∀ s ∈ Icc 0 T, s ∈ softTimeInterval T0 := fun s hs => ⟨hs.1, hs.2.trans hTT0⟩
  have hderiv : ∀ s ∈ Icc 0 T, HasDerivWithinAt (ect_pathKernel D T Z0) (ect_pathSumDeriv D hN T Z0 s)
      (Icc 0 T) s := by
    intro s hs
    have hsoft := hmem s hs
    have hPair : ∀ i j : Fin N, HasDerivWithinAt
        (fun r : ℝ => if i < j then D.ops.Pkernel N r T (D.Φ 0 r (D.S N r Z0 i))
          (D.Φ 0 r (D.S N r Z0 j)) else 0)
        (if i < j then ect_pairDeriv D hN T Z0 i j s else 0) (Icc 0 T) s := by
      intro i j
      split_ifs with hij
      · exact (ect_pair_hasDerivWithinAt D hT0 hN hTm hZ0 i j hsoft).mono (Icc_subset_Icc_right hTT0)
      · exact hasDerivWithinAt_const _ _ _
    have inner : ∀ i : Fin N, HasDerivWithinAt
        (fun r : ℝ => ∑ j : Fin N, if i < j then D.ops.Pkernel N r T (D.Φ 0 r (D.S N r Z0 i))
          (D.Φ 0 r (D.S N r Z0 j)) else 0)
        (∑ j : Fin N, if i < j then ect_pairDeriv D hN T Z0 i j s else 0) (Icc 0 T) s :=
      fun i => by
        have h := HasDerivWithinAt.sum (u := Finset.univ) (fun j _ => hPair i j)
        simp only [Finset.sum_fn] at h
        exact h
    have hsum : HasDerivWithinAt (fun r : ℝ => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then D.ops.Pkernel N r T (D.Φ 0 r (D.S N r Z0 i)) (D.Φ 0 r (D.S N r Z0 j))
          else 0)
        (ect_pathSumDeriv D hN T Z0 s) (Icc 0 T) s := by
      unfold ect_pathSumDeriv
      have h := HasDerivWithinAt.sum (u := Finset.univ) fun i _ => inner i
      simp only [Finset.sum_fn] at h
      exact HasDerivWithinAt.const_mul ((N : ℝ)⁻¹) h
    exact hsum
  have hcontL : ContinuousOn (ect_pathSumDeriv D hN T Z0) (Icc 0 T) := by
    have hsumc : ∀ (I : Finset (Fin N)) (g : Fin N → ℝ → ℝ),
        (∀ i, ContinuousOn (g i) (Icc 0 T)) →
        ContinuousOn (fun s => ∑ i ∈ I, g i s) (Icc 0 T) := by
      intro I g hg
      refine Finset.induction_on I ?_ ?_
      · simpa using continuousOn_const
      · intro a I ha ih
        simp only [Finset.sum_insert ha]
        exact (hg a).add ih
    unfold ect_pathSumDeriv
    refine continuousOn_const.mul (hsumc _ _ (fun i => hsumc _ _ (fun j => ?_)))
    by_cases hij : i < j
    · simp only [hij, ite_true]
      exact ect_pairDeriv_contOn D hT0 hN hTm hZ0 i j
    · simp only [hij, ite_false]
      exact continuousOn_const
  have hint : IntervalIntegrable (ect_pathSumDeriv D hN T Z0) volume 0 T :=
    hcontL.intervalIntegrable_of_Icc hT.le
  have hST : ∀ s ∈ Icc 0 T, softTransportDerivative T (D.S N)
      (fun r Z => pairKernelAverage
        (fun z z' : Phase => D.ops.Pkernel N r T (D.Φ 0 r z) (D.Φ 0 r z')) Z)
      s (D.S N s Z0) = ect_pathSumDeriv D hN T Z0 s := by
    intro s hs
    unfold softTransportDerivative
    have hfun : (fun r : ℝ => pairKernelAverage
        (fun z z' : Phase => D.ops.Pkernel N r T (D.Φ 0 r z) (D.Φ 0 r z'))
        (D.S N (r - s) (D.S N s Z0))) = ect_pathKernel D T Z0 := by
      funext r
      unfold ect_pathKernel
      rw [← (D.flow N).flow_add (r - s) s Z0 hZ0, sub_add_cancel]
    show derivWithin (fun r : ℝ => pairKernelAverage
        (fun z z' : Phase => D.ops.Pkernel N r T (D.Φ 0 r z) (D.Φ 0 r z'))
        (D.S N (r - s) (D.S N s Z0))) (Icc 0 T) s = _
    rw [hfun]
    exact (hderiv s hs).derivWithin ((uniqueDiffOn_Icc hT) s hs)
  have hcontH : ContinuousOn (ect_pathKernel D T Z0) (Icc 0 T) :=
    fun s hs => (hderiv s hs).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcontH
    (fun s hs => (hderiv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hint
  have hTzero : ect_pathKernel D T Z0 T = 0 := by
    unfold ect_pathKernel pairKernelAverage
    simp only [ec_Pkernel_diagonal_zero D hN hTm]
    simp
  have hid0 : ∀ z : Phase, D.Φ 0 0 z = z := fun z =>
    D.frame.identity 0 (Set.left_mem_Icc.2 hT0.le) z
  have h0 : ect_pathKernel D T Z0 0 =
      pairKernelAverage (fun z z' : Phase => D.ops.Pkernel N 0 T z z') Z0 := by
    unfold ect_pathKernel
    simp only [hid0, (D.flow N).zero Z0]
  have hae : (fun s : ℝ => softTransportDerivative T (D.S N)
      (fun r Z => pairKernelAverage
        (fun z z' : Phase => D.ops.Pkernel N r T (D.Φ 0 r z) (D.Φ 0 r z')) Z)
      s (D.S N s Z0)) =ᵐ[volume.restrict (Set.uIoc 0 T)] ect_pathSumDeriv D hN T Z0 := by
    rw [Set.uIoc_of_le hT.le]
    exact ae_restrict_of_forall_mem measurableSet_Ioc
      (fun s hs => hST s ⟨hs.1.le, hs.2⟩)
  refine ⟨hint.congr_ae hae.symm, ?_⟩
  rw [intervalIntegral.integral_congr (fun s hs => hST s (by rwa [Set.uIcc_of_le hT.le] at hs))]
  rw [hFTC, hTzero, h0]
  ring

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- The path FTC hypothesis `ExactCoulombPkernelPathFTC D t N` for every `t ∈ (0,T]`
and every `N ≥ 1`, for `T ≤ T0`. -/
theorem ect_pkernel_FTC (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hT : 0 < T) (hTT0 : T ≤ T0) :
    ∀ t ∈ Ioc 0 T, ExactCoulombPkernelPathFTC D t N :=
  fun t ht Z0 hZ0 => ect_pkernel_FTC_fixed D hT0 hN ht.1 (ht.2.trans hTT0) hZ0

end RieszChaos.ProofsB
