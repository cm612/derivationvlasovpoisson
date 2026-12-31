module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs

/-! # L13 derivative identity: the derivative of `zspF` along the flow is `zspError` -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- The pair average is linear in its kernel. -/
theorem zsp13_pkA_sub {N : ℕ} (P Q : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun x y => P x y - Q x y) Z =
      pairKernelAverage P Z - pairKernelAverage Q Z := by
  unfold pairKernelAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The derivative of the corrected likelihood `zspF` along the particle flow at a
collision-free configuration is `zspError`. -/
theorem zsp13_deriv (H : ZsbFamily α T f F (rieszField α f)) {N : ℕ} (hN : 1 ≤ N)
    (D : LinearisedData α T f) (P : ZsbArray D F χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (hr : ZspResidual D P S) (ht : ZspTrace D P) (C : ConfigObservable N)
    (hC : SmoothSymmetricCorrection T (S N) C)
    {R : ℝ} (hR : 0 < R) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) T) (ht' : t ∈ processTimeInterval T)
    (hst : s < t) {z : Config N} (hz : IsCollisionFree z) :
    HasDerivAt (fun r => zspF D P R hR N hN (S N) C t r z)
      (zspError D P R hR N hN (S N) C s t (S N s z)) s := by
  have hSN := hS N
  have hzs : IsCollisionFree (S N s z) := hSN.preserves_collisionFree s z hz
  -- the flow identity along the path through `S N s z`
  have key : ∀ r, S N r z = S N (r - s) (S N s z) := fun r => by
    rw [← hSN.flow_add (r - s) s z hz]
    congr 1
    ring
  -- (1) the log-ratio source (`zpl_source`)
  have hpl := zpl_source (H.trans N hN) hSN (by omega : 0 < N) hs.1 hs.2 hz
  -- (2) the observable along the flow (`TransportDifferentiable`, interior point)
  have hnhds : profileTimeInterval T ∈ 𝓝 s :=
    Icc_mem_nhds hs.1 (by linarith [hs.2])
  have hdiffW := hC.transport s ⟨hs.1.le, by linarith [hs.2]⟩ (S N s z) hzs
  have hCd : HasDerivAt (fun r => C r (S N (r - s) (S N s z)))
      (particleTransportDerivative T (S N) C s (S N s z)) s := by
    unfold particleTransportDerivative
    rw [derivWithin_of_mem_nhds hnhds]
    exact (hdiffW.differentiableAt hnhds).hasDerivAt
  -- (3) the pair average (`ZspResidual`)
  have hres := hr R hR N hN s hs t ht' (S N s z) hzs
  -- (4) the trace term (`ZspTrace`)
  have htr := ((ht R hR N hN).2 t ht').2.1 s ⟨hs.1, hst⟩
  have hfun : (fun r => zspF D P R hR N hN (S N) C t r z) =
      fun r => ((pathLogRatio (S N) (F N) (F N 0) r z - C r (S N (r - s) (S N s z))) -
        pairKernelAverage (zspPhys D P R hR N hN r t) (S N (r - s) (S N s z))) +
        RieszChaos.m (-P_R (P R hR N hN).UR r t) :=
    funext fun r => by unfold zspF; rw [key r]
  rw [hfun]
  have hsum := ((hpl.sub hCd).sub hres).add htr
  convert hsum using 1
  unfold zspError zspMicro zspPairing zspSelf zsbExtra
  rw [zsp13_pkA_sub]
  ring

end RieszChaos.ProofsB

