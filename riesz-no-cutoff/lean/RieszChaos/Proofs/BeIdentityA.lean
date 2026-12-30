module

public import RieszChaos.Proofs.BeChar
public import RieszChaos.Proofs.BeInitial
public import RieszChaos.Estimates.BackwardDefs
public import RieszChaos.Estimates.MicroDefs

/-!
# Step A of the residual identity: the time derivative of the pair observable

The time derivative of `r ↦ N⁻¹ ∑_{i<j} P_r(Φ_{0,r} S_{r-s} Z)_i,j` along the particle flow equals
the right-hand side of `bi_pair_sum_deriv` with `G = bi_G`, `P = D.Pkernel`, and the
characteristic velocities of `bi_char_deriv`. The residual `backwardError` is unfolded and the
time derivative is identified by uniqueness of the derivative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

open RieszChaos

/-- Step A: the time derivative of the pair observable in `backwardError`. -/
theorem bi_timeDeriv {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) {Z : Config N} (hZ : IsCollisionFree Z) :
    particleTransportDerivative T S (fun r Z => pairKernelAverage (backwardPhysicalKernel D r t) Z)
        s Z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (if i < j then
        (bi_G D s t (D.base.Φ 0 s (Z i)) (D.base.Φ 0 s (Z j)) +
          fderiv ℝ (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) (D.base.Φ 0 s (Z i),
            D.base.Φ 0 s (Z j))
            (fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) (Z i)
              (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))),
             fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) (Z j)
              (0, rieszAcceleration α Z j - rieszField α f s (position (Z j)))))
        else 0) := by
  have hT : 0 < T := hbase.hT
  have hG := (bq_initial hα hbase hχ hR D).2 t ht
  have hPint : ∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      D.Pkernel r t z z' - D.Pkernel s t z z' = ∫ u in s..r, bi_G D u t z z' :=
    fun s hs r hr z z' => (bq_initial hα hbase hχ hR D).1 t ht s hs r hr z z'
  have hPc : ∀ s ∈ profileTimeInterval T, ContDiff ℝ 1 (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) :=
    fun s hs => D.phase_contDiff s hs t ht
  have hZc : HasDerivWithinAt (fun r : ℝ => fun i : Fin N => D.base.Φ 0 r (S (r - s) Z i))
      (fun i : Fin N => fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) (Z i)
        (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))))
      (profileTimeInterval T) s :=
    hasDerivWithinAt_pi.mpr fun i =>
      bi_char_deriv hT D.base.frame.characteristics hS hs hZ i
  have key := bi_pair_sum_deriv hG hPint hPc hs hZc
  have hfun : (fun r : ℝ => pairKernelAverage (backwardPhysicalKernel D r t) (S (r - s) Z)) =
      fun r : ℝ => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (if i < j then
        D.Pkernel r t (D.base.Φ 0 r (S (r - s) Z i)) (D.base.Φ 0 r (S (r - s) Z j)) else 0) := rfl
  have hD : particleTransportDerivative T S (fun r Z => pairKernelAverage
      (backwardPhysicalKernel D r t) Z) s Z = derivWithin (fun r : ℝ =>
        pairKernelAverage (backwardPhysicalKernel D r t) (S (r - s) Z)) (profileTimeInterval T) s :=
    rfl
  rw [hD, hfun]
  rw [(key.derivWithin ((uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hs))]
  simp only [sub_self, hS.zero]
  rfl
