module

public import RieszChaos.ProofsB.VarSup.ProcessCorrected
public import RieszChaos.ProofsB.VarSup.ProjectionFlow

@[expose] public section

open MeasureTheory Set
open scoped Topology BigOperators

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ} {n : ℕ}

/-- The corrected likelihood has derivative equal to the residual along
each collision-free path at interior times. -/
theorem varSup_corrected_deriv (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R)
    {S : ℝ → Config n → Config n} (hS : IsRieszParticleFlow α S) (hn : 0 < n)
    {C : ConfigObservable n} (hC : SmoothSymmetricCorrection T S C)
    (t : processTimeInterval T) {z : Config n} (hz : IsCollisionFree z)
    {s : ℝ} (hs : s ∈ Ioo 0 (t : ℝ)) :
    HasDerivAt (fun r => varSupProcessF D S C t r z)
      (varSupProcessError D S C s t (S s z)) s := by
  have hsT : s < T := hs.2.trans_le t.2.2
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1.le, by linarith⟩
  have hpath : (fun r => C r (S (r - s) (S s z))) = fun r => C r (S r z) := by
    funext r
    rw [← hS.flow_add (r - s) s z hz, sub_add_cancel]
  have hdC : HasDerivAt (fun r => C r (S r z)) (particleTransportDerivative T S C s (S s z)) s := by
    have hdiff := hC.transport s hsp (S s z) (hS.preserves_collisionFree s z hz)
    have hd := hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 (show s < T + 1 by linarith))
    change HasDerivAt (fun r => C r (S (r - s) (S s z)))
      (particleTransportDerivative T S C s (S s z)) s at hd
    rwa [hpath] at hd
  have hlog := varSup_process_source hf hS hn hs.1 hsT hz
  have hback := varSup_back_transport hα hf hχ hR D hS ⟨hs.1, hsT⟩ t.2 hz
  have htrace := (varSup_trace_deriv hα hf hχ hR D t.2).2.1 s hs
  rw [varSup_process_error_eq]
  exact ((hlog.sub hdC).sub hback).add htrace

/-- The corrected likelihood and its residual fit the terminal-time sweep. -/
noncomputable def varSupCorrectedSweep (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R)
    {S : ℝ → Config n → Config n} (hS : IsRieszParticleFlow α S) (hn : 0 < n)
    {C : ConfigObservable n} (hC : SmoothSymmetricCorrection T S C) : VarSupSweep T n where
  F := varSupProcessF D S C
  G := fun t s z => varSupProcessError D S C s t (S s z)
  measurable := by
    intro t s hs
    have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
    have hsp : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, t.2.2]⟩
    have hCmeas : Measurable (fun z => C s (S s z)) :=
      hC.measurable.comp (measurable_const.prodMk (hS.measurable s))
    have hΦ := (D.base.frame.pushes_measure_backward s hsp).measurable
    have hK : Measurable (Function.uncurry (backwardPhysicalKernel D s t)) :=
      (D.phase_contDiff s hsp t ht).continuous.measurable.comp
        ((hΦ.comp measurable_fst).prodMk (hΦ.comp measurable_snd))
    have hB := (measurable_pairKernelAverage hK).comp (hS.measurable s)
    exact (((varSup_projection_log hf hS hsp).sub hCmeas).sub hB).add measurable_const
  continuous := by
    intro t z hz
    let I := Icc (0 : ℝ) (t : ℝ)
    have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
    have hI : I ⊆ profileTimeInterval T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hSpath : Continuous (fun r => S r z) :=
      continuous_iff_continuousAt.mpr fun r => (hS.deriv r z hz).continuousAt
    have hScoord (i : Fin n) : Continuous (fun r => S r z i) :=
      (continuous_apply i).comp hSpath
    have hCcont : ContinuousOn (fun r => C r (S r z)) I :=
      hC.smooth.continuousOn.comp (continuous_id.prodMk hSpath).continuousOn
        (fun r hr => ⟨hI hr, mem_univ _⟩)
    have hlog (i : Fin n) : ContinuousOn (fun r => Real.log (f r (S r z i))) I := by
      apply ContinuousOn.log
      · exact hf.classical.contDiffOn.continuousOn.comp
          (continuous_id.prodMk (hScoord i)).continuousOn (fun r hr => ⟨hI hr, mem_univ _⟩)
      · exact fun r hr => (hf.positive r (hI hr) _).ne'
    have hLcont : ContinuousOn (fun r => pathLogRatio S f (f 0) r z) I :=
      continuousOn_finsetSum _ fun i _ => continuousOn_const.sub (hlog i)
    have hΦ (i : Fin n) : ContinuousOn (fun r => D.base.Φ 0 r (S r z i)) I :=
      D.base.frame.characteristics.contDiffOn_backward.continuousOn.comp
        (continuous_id.prodMk (hScoord i)).continuousOn (fun r hr => ⟨hI hr, mem_univ _⟩)
    have hBcont : ContinuousOn
        (fun r => pairKernelAverage (backwardPhysicalKernel D r t) (S r z)) I := by
      unfold pairKernelAverage
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun j _ => ?_)
      by_cases hij : i < j
      · simp only [ite_eq_left hij, backwardPhysicalKernel]
        exact D.joint_continuous.comp
          ((continuousOn_id.prodMk continuousOn_const).prodMk ((hΦ i).prodMk (hΦ j)))
          (fun r hr => ⟨⟨hI hr, ht⟩, mem_univ _⟩)
      · simpa only [ite_eq_right hij] using (continuousOn_const (c := (0 : ℝ)))
    exact ((hLcont.sub hCcont).sub hBcont).add (varSup_trace_deriv hα hf hχ hR D t.2).1
  deriv := fun t z hz s hs => varSup_corrected_deriv hα hf hχ hR D hS hn hC t hz hs

end RieszChaos.ProofsB
