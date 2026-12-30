module

public import RieszChaos.ProofsB.VarSup.ProcessCorrected

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory

private theorem varSup_endpoint_log_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {n : ℕ} {S : ℝ → Config n → Config n} {z : Config n}
    (hflow : Continuous (fun t : ℝ => S t z)) :
    Continuous (fun t : processTimeInterval T => pathLogRatio S f (f 0) t z) := by
  have hlog : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Real.log (f p.1 p.2))
      (processTimeInterval T ×ˢ (univ : Set Phase)) := by
    apply ContDiffOn.log (hf.classical.contDiffOn.mono
      (prod_mono_left (Icc_subset_Icc (by linarith [hf.hT]) (by linarith))))
    intro p hp
    exact (hf.positive p.1 (mem_profileTimeInterval_of_mem_processTimeInterval hp.1) p.2).ne'
  unfold pathLogRatio
  refine continuous_finsetSum _ fun i _ => continuous_const.sub ?_
  have hmap : Continuous (fun t : processTimeInterval T => (t.1, S t z i)) :=
    continuous_subtypeVal.prodMk ((continuous_apply i).comp (hflow.comp continuous_subtypeVal))
  exact hlog.continuousOn.comp_continuous hmap (fun t => ⟨t.2, mem_univ _⟩)

private theorem varSup_endpoint_pair_neg {n : ℕ} (P : Phase → Phase → ℝ) (z : Config n) :
    pairKernelAverage (fun x y => -P x y) z = -pairKernelAverage P z := by
  simp only [pairKernelAverage, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split <;> simp

/-- The corrected increment starts from zero and its terminal expression is the
likelihood minus the regularised quadratic path, with the two correction terms. -/
theorem varSup_process_endpoint {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R)
    {n : ℕ} {S : ℝ → Config n → Config n} (hS : IsRieszParticleFlow α S)
    {C : ConfigObservable n} (hC : SmoothSymmetricCorrection T S C)
    {z : Config n} (hz : IsCollisionFree z) :
    let A := fun t : processTimeInterval T => varSupProcessF D S C t t z - varSupProcessF D S C t 0 z
    Continuous A ∧ A ⟨0,le_rfl,hf.hT.le⟩ = 0 ∧ ∀ t : processTimeInterval T,
      A t = pathLogRatio S f (f 0) t z - varSupQuadPath (varSupRegQuadratic hα hf hχ hR D) z t +
        C 0 z - C t (S t z) := by
  intro A
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval ⟨le_rfl, hf.hT.le⟩
  have hfix : ∀ x : Phase, D.base.Φ 0 0 x = x := D.base.frame.characteristics.identity 0 h0
  have hlog₀ : pathLogRatio S f (f 0) 0 z = 0 := by simp only [pathLogRatio, hS.zero, sub_self, Finset.sum_const_zero]
  have he (t : processTimeInterval T) :
      A t = pathLogRatio S f (f 0) t z - varSupQuadPath (varSupRegQuadratic hα hf hχ hR D) z t +
        C 0 z - C t (S t z) := by
    have htrace := (varSup_trace_deriv hα hf hχ hR D t.2).2.2
    change varSupProcessF D S C t t z - varSupProcessF D S C t 0 z = _
    unfold varSupProcessF varSupQuadPath
    rw [varSup_back_terminal hα hf hχ hR D t.2 (S t z), htrace.1, htrace.2, hlog₀, hS.zero]
    have hkernel : backwardPhysicalKernel D 0 t = D.Pkernel 0 t := by
      funext x y
      simp only [backwardPhysicalKernel, hfix]
    rw [hkernel]
    change _ = pathLogRatio S f (f 0) t z -
      (pairKernelAverage (fun x y => -D.Pkernel 0 t x y) z + RieszChaos.m (A_t_R D.UR t)) +
        C 0 z - C t (S t z)
    rw [varSup_endpoint_pair_neg]
    ring
  refine ⟨?_, sub_self _, he⟩
  have hflow : Continuous (fun t : ℝ => S t z) :=
    continuous_iff_continuousAt.mpr fun t => (hS.deriv t z hz).continuousAt
  have hCpath : Continuous (fun t : processTimeInterval T => C t (S t z)) := by
    have hmap : Continuous (fun t : processTimeInterval T => (t.1, S t z)) :=
      continuous_subtypeVal.prodMk (hflow.comp continuous_subtypeVal)
    exact hC.smooth.continuousOn.comp_continuous hmap
      (fun t => ⟨mem_profileTimeInterval_of_mem_processTimeInterval t.2, mem_univ _⟩)
  have hc := (((varSup_endpoint_log_continuous hf hflow).sub
    (varSup_quad_continuous (varSupRegQuadratic hα hf hχ hR D) z)).add
    (continuous_const (y := C 0 z))).sub hCpath
  rw [show A = _ from funext he]
  exact hc

end RieszChaos.ProofsB
