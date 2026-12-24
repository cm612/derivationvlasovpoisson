module
public import RepulsiveChaos.Step.Rest.LabelDuhamel

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

theorem finish_mem_step {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c) (back : Bool) :
    stepFinish s back ∈ Icc s.a s.b := by
  unfold stepFinish
  have hab := hs.2.2.2.2.2.2.2.2.2.2.1.1
  split_ifs <;> exact ⟨by linarith,by linarith⟩

/-- CP2 exact row cancellation in the relative acceleration. -/
theorem label_accel_sub_ref_rows {N : ℕ} (hN : 2 ≤ N) (s : PhysicalStep N) (back : Bool) (i : Fin N) (t : ℝ) :
    labelAccelError s back i t - ∑ j,forceRow s.δ s.σ s.f t (refStep s back t) i j =
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),charge N •
        (coreForce (coreRadius s.δ N) s.σ ((physical s t i).1-(physical s t j).1)-
          coreForce (coreRadius s.δ N) s.σ ((refStep s back t i).1-(refStep s back t j).1)) := by
  rw [← force_sub_field_eq_rows s.δ s.σ hN]
  unfold labelAccelError
  have heq : (force s.δ s.σ (physical s t) i-E s.f t (refStep s back t i).1)-
      (force s.δ s.σ (refStep s back t) i-E s.f t (refStep s back t i).1) =
      force s.δ s.σ (physical s t) i-force s.δ s.σ (refStep s back t) i := by abel
  rw [heq]
  unfold force CoulombCutoff.particleForce charge
  rw [← smul_sub,← Finset.sum_sub_distrib,Finset.smul_sum]
  have hfilter : (Finset.univ : Finset (Fin N)).filter (fun j => j ≠ i) = Finset.univ.erase i := by ext j; simp
  rw [hfilter]

theorem step_fullImpulse_eq_integral {N : ℕ} (s : PhysicalStep N) (back : Bool) (i j : Fin N) :
    fullImpulse s back i j = ∫ v in stepLaunch s back..stepFinish s back,
      phaseWeight (spacingD N) (stepFinish s back) v (forceRow s.δ s.σ s.f v (refStep s back v) i j) := by
  unfold fullImpulse phaseWeight
  split_ifs with h
  · subst j
    simp [forceRow] <;> rfl
  · rfl

/-- CP2, exact oriented integral form of the frozen step remainder. -/
theorem remainder_identity (T pad Cdata cdata : ℝ) {N : ℕ} (s : PhysicalStep N) (hs : s.Valid T pad Cdata cdata) (back : Bool) (i : Fin N) :
    scaledError s back (stepFinish s back) i - ∑ j, fullImpulse s back i j =
      ∫ u in stepLaunch s back..stepFinish s back,
        (((stepFinish s back-u)/spacingD N) •
            (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), charge N •
              (coreForce (coreRadius s.δ N) s.σ ((physical s u i).1-(physical s u j).1) -
                coreForce (coreRadius s.δ N) s.σ ((refStep s back u i).1-(refStep s back u j).1))),
          ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), charge N •
              (coreForce (coreRadius s.δ N) s.σ ((physical s u i).1-(physical s u j).1) -
                coreForce (coreRadius s.δ N) s.σ ((refStep s back u i).1-(refStep s back u j).1))) := by
  let l := stepLaunch s back
  let t := stepFinish s back
  let D := spacingD N
  let J := uIcc l t
  have hl := launch_mem_step T pad Cdata cdata s hs back
  have ht := finish_mem_step T pad Cdata cdata s hs back
  have hsub : J ⊆ Icc s.a s.b := fun v hv => ⟨(le_min hl.1 ht.1).trans hv.1,hv.2.trans (max_le hl.2 ht.2)⟩
  have hc : ContinuousOn (refStep s back) (Icc s.a s.b) := by
    apply continuousOn_pi.mpr
    have hsCopy := hs
    obtain ⟨_,_,_,_,_,_,hd,htr,_,ha,hb,_⟩ := hsCopy
    exact fun j => refStep_continuousOn s hd.pad_pos htr.1 ha hb back j
  let row (j : Fin N) (v : ℝ) := forceRow s.δ s.σ s.f v (refStep s back v) i j
  have hrow (j : Fin N) : ContinuousOn (row j) J :=
    (step_forceRow_continuousOn T pad Cdata cdata s hs (refStep s back) hc i j).mono hsub
  have hrowI (j : Fin N) : IntervalIntegrable (fun v => phaseWeight D t v (row j v)) volume l t :=
    (phaseWeight_continuousOn D t (row j) J (hrow j)).intervalIntegrable
  have hsum : (∑ j,fullImpulse s back i j) =
      ∫ v in l..t, phaseWeight D t v (∑ j,row j v) := by
    simp_rw [step_fullImpulse_eq_integral]
    rw [← intervalIntegral.integral_finsetSum (fun j _ => hrowI j)]
    apply intervalIntegral.integral_congr
    intro v hv
    exact (phaseWeight_sum D t v Finset.univ (fun j => row j v)).symm
  change scaledError s back t i-∑ j,fullImpulse s back i j = _
  rw [scaled_error_integral T pad Cdata cdata s hs back i t ht,hsum]
  have hA : IntervalIntegrable (fun v => phaseWeight D t v (labelAccelError s back i v)) volume l t :=
    (phaseWeight_continuousOn D t (labelAccelError s back i) J ((labelAccel_continuousOn T pad Cdata cdata s hs back i).mono hsub)).intervalIntegrable
  have hB : IntervalIntegrable (fun v => phaseWeight D t v (∑ j,row j v)) volume l t :=
    (phaseWeight_continuousOn D t _ J (continuousOn_finsetSum _ fun j _ => hrow j)).intervalIntegrable
  rw [← intervalIntegral.integral_sub hA hB]
  apply intervalIntegral.integral_congr
  intro v hv
  change phaseWeight D t v (labelAccelError s back i v)-phaseWeight D t v (∑ j,row j v)=_
  rw [← phaseWeight_sub,label_accel_sub_ref_rows hs.1]
  rfl

end RepulsiveChaos.StepRest
