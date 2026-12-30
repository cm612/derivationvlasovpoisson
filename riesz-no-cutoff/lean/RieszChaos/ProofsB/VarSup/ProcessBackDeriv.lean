module

public import RieszChaos.Proofs.BeIdentityA
public import RieszChaos.Proofs.BeInstance

@[expose] public section

open Set
open scoped Topology BigOperators

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}
variable {χ : ℝ → ℝ} {R : ℝ}

/-- The backward pair observable along the particle flow has the transport
derivative at each interior start time. -/
theorem varSup_back_transport (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R)
    {n : ℕ} {S : ℝ → Config n → Config n} (hS : IsRieszParticleFlow α S)
    {s t : ℝ} (hs : s ∈ Ioo 0 T) (ht : t ∈ Icc 0 T) {z : Config n}
    (hz : IsCollisionFree z) :
    HasDerivAt (fun r => pairKernelAverage (backwardPhysicalKernel D r t) (S r z))
      (particleTransportDerivative T S
        (fun r Z => pairKernelAverage (backwardPhysicalKernel D r t) Z) s (S s z)) s := by
  let Z := S s z
  have hZ : IsCollisionFree Z := hS.preserves_collisionFree s z hz
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1.le, by linarith [hs.2]⟩
  have ht' : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2]⟩
  have hneigh : profileTimeInterval T ∈ 𝓝 s := Icc_mem_nhds hs.1 (by linarith [hs.2])
  have hG := (bq_initial hα hf hχ hR D).2 t ht'
  have hPint : ∀ u ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T, ∀ x y : Phase,
      D.Pkernel r t x y - D.Pkernel u t x y = ∫ w in u..r, bi_G D w t x y :=
    fun u hu r hr x y => (bq_initial hα hf hχ hR D).1 t ht' u hu r hr x y
  have hPc : ∀ u ∈ profileTimeInterval T,
      ContDiff ℝ 1 (fun p : Phase × Phase => D.Pkernel u t p.1 p.2) :=
    fun u hu => D.phase_contDiff u hu t ht'
  have hZc : HasDerivWithinAt (fun r : ℝ => fun i : Fin n => D.base.Φ 0 r (S (r - s) Z i))
      (fun i : Fin n => fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) (Z i)
        (0, RieszChaos.rieszAcceleration α Z i - rieszField α f s (position (Z i))))
      (profileTimeInterval T) s :=
    hasDerivWithinAt_pi.mpr fun i =>
      bi_char_deriv hf.hT D.base.frame.characteristics hS hs' hZ i
  have hdiff : DifferentiableWithinAt ℝ
      (fun r => pairKernelAverage (backwardPhysicalKernel D r t) (S (r - s) Z))
      (profileTimeInterval T) s :=
    (bi_pair_sum_deriv hG hPint hPc hs' hZc).differentiableWithinAt
  have hder : HasDerivAt
      (fun r => pairKernelAverage (backwardPhysicalKernel D r t) (S (r - s) Z))
      (particleTransportDerivative T S
        (fun r Z => pairKernelAverage (backwardPhysicalKernel D r t) Z) s (S s z)) s :=
    hdiff.hasDerivWithinAt.hasDerivAt hneigh
  convert hder using 1
  funext r
  dsimp only [Z]
  rw [← hS.flow_add (r - s) s z hz, sub_add_cancel]

/-- The backward pair observable vanishes when its start and terminal times coincide. -/
theorem varSup_back_terminal (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R)
    {t : ℝ} (ht : t ∈ Icc 0 T) {n : ℕ} (z : Config n) :
    pairKernelAverage (backwardPhysicalKernel D t t) z = 0 := by
  have ht' : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨q, _, _, _, hq⟩ := be_terminal_data hα hf hχ hR D
  have hzero (x y : Phase) : backwardPhysicalKernel D t t x y = 0 := by
    unfold backwardPhysicalKernel
    rw [hq t ht' t ht', intervalIntegral.integral_same]
  simp [pairKernelAverage, hzero]

end RieszChaos.ProofsB
