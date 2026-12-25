module

public import RieszChaos.ProofsB.ExactCoulombIdentityReduction
public import RieszChaos.ProofsB.M3DiscardedQuadratic

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Continuity in the particle time of the regularised linearised kernel
along a collision-free exact trajectory. -/
lemma continuousOn_regLinearisedKernel_along
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : T ≤ T0) {Z0 : Config N} (hZ : IsCollisionFree Z0)
    (i j : Fin N) :
    ContinuousOn (fun s : ℝ =>
      regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s
        ((D.S N s Z0) i) ((D.S N s Z0) j)) (Set.Icc 0 T) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hR : 0 < softCutoffScale σ N := softCutoffScale_pos hN
  have hsub : Set.Icc 0 T ⊆ softTimeInterval T0 :=
    fun s hs => ⟨hs.1, hs.2.trans hT⟩
  have hpath : ∀ k : Fin N, ContinuousOn (fun s : ℝ => (D.S N s Z0) k) (Set.Icc 0 T) := by
    intro k s hs
    exact (hasDerivAt_pi.mp ((D.flow N).deriv s Z0 hZ) k).continuousAt.continuousWithinAt
  have hψjoint : ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    soft_velocityScore_continuousOn hf hT0
  have hmap_i : ContinuousOn (fun s : ℝ => (s, (D.S N s Z0) i)) (Set.Icc 0 T) :=
    continuousOn_id.prodMk (hpath i)
  have hψ : ContinuousOn (fun s : ℝ => velocityScore f s ((D.S N s Z0) i))
      (Set.Icc 0 T) :=
    hψjoint.comp hmap_i (fun s hs => ⟨hsub hs, Set.mem_univ _⟩)
  have hp_i : ContinuousOn (fun s : ℝ => position ((D.S N s Z0) i)) (Set.Icc 0 T) :=
    continuous_fst.comp_continuousOn (hpath i)
  have hp_j : ContinuousOn (fun s : ℝ => position ((D.S N s Z0) j)) (Set.Icc 0 T) :=
    continuous_fst.comp_continuousOn (hpath j)
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hK : ContinuousOn (fun s : ℝ =>
      regularisedKernel 2 χ (softCutoffScale σ N)
        (position ((D.S N s Z0) i) - position ((D.S N s Z0) j)))
      (Set.Icc 0 T) :=
    (pr_regKernel_continuous hα hχ hR).comp_continuousOn (hp_i.sub hp_j)
  have hE : ContinuousOn (fun s : ℝ =>
      regularisedRieszField 2 χ (softCutoffScale σ N) f s
        (position ((D.S N s Z0) i))) (Set.Icc 0 T) := by
    have hjoint := m14_regField_continuousOn hf hT0 hχ hR
    have hmap : ContinuousOn (fun s : ℝ =>
        (s, position ((D.S N s Z0) i))) (Set.Icc 0 T) :=
      continuousOn_id.prodMk hp_i
    exact hjoint.comp hmap (fun s hs => ⟨hsub hs, Set.mem_univ _⟩)
  unfold regularisedLinearisedKernel regularisedForceKernel
  exact hψ.inner (hK.sub hE)

/-- Continuity in the particle time of the symmetrised regularised kernel
along a collision-free exact trajectory. -/
lemma continuousOn_pairKernelAverage_bKernel_reg_along
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : T ≤ T0) {Z0 : Config N} (hZ : IsCollisionFree Z0) :
    ContinuousOn (fun s : ℝ =>
      pairKernelAverage (bKernel
        (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f) s)
        (D.S N s Z0)) (Set.Icc 0 T) := by
  unfold pairKernelAverage bKernel symmetrisedKernel transposedKernel
  refine continuousOn_const.mul ?_
  have hsum := continuousOn_finsetSum (Finset.univ) (t := Set.Icc 0 T)
    (f := fun r : Fin N => fun s : ℝ => ∑ j : Fin N,
      if r < j then
        (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s
            ((D.S N s Z0) r) ((D.S N s Z0) j) +
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s
            ((D.S N s Z0) j) ((D.S N s Z0) r))
      else 0)
    (fun r _ => ?_)
  · simpa [Finset.sum_apply] using hsum
  refine continuousOn_finsetSum (Finset.univ) (t := Set.Icc 0 T)
    (f := fun j : Fin N => fun s : ℝ =>
      if r < j then
        (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s
            ((D.S N s Z0) r) ((D.S N s Z0) j) +
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s
            ((D.S N s Z0) j) ((D.S N s Z0) r))
      else 0)
    (fun j _ => ?_)
  by_cases hrj : r < j
  · simp only [hrj, if_true]
    exact (continuousOn_regLinearisedKernel_along D hN hT hZ r j).add
      (continuousOn_regLinearisedKernel_along D hN hT hZ j r)
  · simp only [hrj, if_false]
    exact continuousOn_const

/-- Pair average is linear in the kernel. -/
lemma pairKernelAverage_sub (N : ℕ) (P Q : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun z z' => P z z' - Q z z') Z =
      pairKernelAverage P Z - pairKernelAverage Q Z := by
  unfold pairKernelAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, if_true]
  · simp [hij]

lemma pairKernelAverage_neg (N : ℕ) (P : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun z z' => - P z z') Z = - pairKernelAverage P Z := by
  unfold pairKernelAverage
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j <;> simp [hij]

/-- The pathwise FTC condition for the pair observable. -/
def ExactCoulombPkernelPathFTC
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) : Prop :=
  ∀ Z0 : Config N, IsCollisionFree Z0 →
    IntervalIntegrable (fun s : ℝ => softTransportDerivative T (D.S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r T (D.Φ 0 r z) (D.Φ 0 r z')) Z)
        s (D.S N s Z0)) volume 0 T ∧
      (∫ s in (0 : ℝ)..T, softTransportDerivative T (D.S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r T (D.Φ 0 r z) (D.Φ 0 r z')) Z)
        s (D.S N s Z0)) =
        - pairKernelAverage (fun z z' : Phase => D.ops.Pkernel N 0 T z z') Z0

/-- The pairing splitting condition for the exact Coulomb kernels. -/
def ExactCoulombPairingSplit
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) : Prop :=
  IntervalIntegrable (fun s : ℝ =>
      kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s T)
        (pulledBackKernel 2 f D.Φ s)) volume 0 T ∧
    (∫ s in (0 : ℝ)..T,
      kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s T)
        (pulledBackKernel 2 f D.Φ s)) =
      RieszChaos.m (A_t_R (D.ops.Ud N) T) + exactCoulombFirstIntegral D N T

/-- Interval integrability of the exact backward quadratic pair term along
the exact particle flow. -/
def ExactCoulombQuadraticPathIntegrable
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) : Prop :=
  ∀ Z0 : Config N, IsCollisionFree Z0 →
    IntervalIntegrable (fun s : ℝ =>
      pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s T)
        (D.S N s Z0)) volume 0 T

/-- The integrated backward identity `ExactCoulombBackwardTelescopes` follows
from the three explicit analytic inputs above. -/
theorem exactCoulomb_backwardTelescopes_of_pathFTC_and_split
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (hN : 1 ≤ N)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hFTC : ExactCoulombPkernelPathFTC D T N)
    (hSplit : ExactCoulombPairingSplit D T N)
    (hQint : ExactCoulombQuadraticPathIntegrable D T N) :
    ExactCoulombBackwardTelescopes D T N := by
  intro Z0 hZ
  have hNpos : 0 < N := by omega
  have hBd_cont := continuousOn_pairKernelAverage_bKernel_reg_along D hNpos hT hZ
  have hBd_int : IntervalIntegrable (fun s : ℝ =>
      pairKernelAverage (bKernel
        (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f) s)
        (D.S N s Z0)) volume 0 T :=
    hBd_cont.intervalIntegrable_of_Icc hTpos.le
  have hB_cont := continuousOn_pairKernelAverage_bKernel_along D hT hZ
  have hB_int : IntervalIntegrable (fun s : ℝ =>
      pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0))
      volume 0 T := hB_cont.intervalIntegrable_of_Icc hTpos.le
  have hTder_int := (hFTC Z0 hZ).1
  have hTder_eq := (hFTC Z0 hZ).2
  have hPair_int := hSplit.1
  have hPair_eq := hSplit.2
  have hQ_int := hQint Z0 hZ
  -- Interval integrability of the exact backward error
  have hEfun : (fun s : ℝ => exactCoulombBackwardError D T N s T (D.S N s Z0)) =
      fun s : ℝ =>
        softTransportDerivative T (D.S N)
          (fun r Z => pairKernelAverage
            (fun z z' : Phase =>
              D.ops.Pkernel N r T (D.Φ 0 r z) (D.Φ 0 r z')) Z) s (D.S N s Z0) +
        pairKernelAverage (bKernel
          (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f) s)
          (D.S N s Z0) +
        kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s T)
          (pulledBackKernel 2 f D.Φ s) -
        pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s T)
          (D.S N s Z0) := rfl
  have hEint : IntervalIntegrable (fun s : ℝ =>
      exactCoulombBackwardError D T N s T (D.S N s Z0)) volume 0 T := by
    rw [hEfun]
    exact ((hTder_int.add hBd_int).add hPair_int).sub hQ_int
  -- Integrate the definition of the exact backward error
  have hE_integral : (∫ s in (0 : ℝ)..T,
        exactCoulombBackwardError D T N s T (D.S N s Z0)) =
      (∫ s in (0 : ℝ)..T, softTransportDerivative T (D.S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r T (D.Φ 0 r z) (D.Φ 0 r z')) Z)
        s (D.S N s Z0)) +
      (∫ s in (0 : ℝ)..T, pairKernelAverage (bKernel
        (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f) s)
        (D.S N s Z0)) +
      (∫ s in (0 : ℝ)..T, kernelPairing (vlasovMeasure f 0)
        (D.ops.Pkernel N s T) (pulledBackKernel 2 f D.Φ s)) -
      (∫ s in (0 : ℝ)..T,
        pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s T)
          (D.S N s Z0)) := by
    rw [hEfun]
    rw [intervalIntegral.integral_sub ((hTder_int.add hBd_int).add hPair_int) hQ_int]
    rw [intervalIntegral.integral_add (hTder_int.add hBd_int) hPair_int]
    rw [intervalIntegral.integral_add hTder_int hBd_int]
  -- Compute the second integral from `RHS`
  have hSecond : exactCoulombSecondIntegral D T Z0 =
      (∫ s in (0 : ℝ)..T, pairKernelAverage (bKernel (linearisedKernel 2 f) s)
          (D.S N s Z0)) -
        ∫ s in (0 : ℝ)..T, pairKernelAverage (bKernel
          (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f) s)
          (D.S N s Z0) := by
    unfold exactCoulombSecondIntegral
    have hfun : (fun s : ℝ => pairKernelAverage
        (fun z z' : Phase =>
          bKernel (linearisedKernel 2 f) s z z' -
            bKernel (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f) s z z')
        (D.S N s Z0)) =
        fun s : ℝ => pairKernelAverage (bKernel (linearisedKernel 2 f) s)
            (D.S N s Z0) -
          pairKernelAverage (bKernel
            (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f) s)
            (D.S N s Z0) := by
      funext s
      exact pairKernelAverage_sub N _ _ _
    rw [hfun, intervalIntegral.integral_sub hB_int hBd_int]
  -- RHS + ∫B(b) - ∫B(Q)
  have hRHS_int : exactCoulombRHS D N T Z0 +
        (∫ s in (0 : ℝ)..T, pairKernelAverage (bKernel (linearisedKernel 2 f) s)
          (D.S N s Z0)) -
        (∫ s in (0 : ℝ)..T,
          pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s T)
            (D.S N s Z0)) =
      - pairKernelAverage (fun z z' : Phase => D.ops.Pkernel N 0 T z z') Z0 +
        (∫ s in (0 : ℝ)..T, pairKernelAverage (bKernel
          (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f) s)
          (D.S N s Z0)) +
        (∫ s in (0 : ℝ)..T, kernelPairing (vlasovMeasure f 0)
          (D.ops.Pkernel N s T) (pulledBackKernel 2 f D.Φ s)) -
        (∫ s in (0 : ℝ)..T,
          pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s T)
            (D.S N s Z0)) := by
    unfold exactCoulombRHS
    rw [hSecond]
    have hneg : pairKernelAverage (fun z z' : Phase => - D.ops.Pkernel N 0 T z z') Z0 =
        - pairKernelAverage (fun z z' : Phase => D.ops.Pkernel N 0 T z z') Z0 :=
      pairKernelAverage_neg N _ Z0
    rw [hneg]
    have hfirst : exactCoulombFirstIntegral D N T =
        (∫ s in (0 : ℝ)..T, kernelPairing (vlasovMeasure f 0)
          (D.ops.Pkernel N s T) (pulledBackKernel 2 f D.Φ s)) -
        RieszChaos.m (A_t_R (D.ops.Ud N) T) := by
      have hpair := hPair_eq
      linarith
    rw [hfirst]
    ring
  rw [hE_integral, hTder_eq, hPair_eq]
  rw [hRHS_int, hPair_eq]

end RieszChaos.ProofsB
