module
public import RieszChaos.ProofsB.Mid.MidPhysicalData
public import RieszChaos.ProofsB.Mid.MidRawBIntegrable
public import RieszChaos.ProofsB.N2.N2Scales
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
/-- All admissibility inequalities follow eventually, uniformly
in the shell parameter. -/
theorem mid_physical_scales_eventually {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) :
    ∀ᶠ N : ℕ in atTop,∀ z∈K,MidPhysicalScales (sc z) N := by
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  filter_upwards [Hh,Hsmall,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc] with N hh hs hp hb z hz
  obtain ⟨hr,hhp,_,_,_,_,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hb z hz
  exact ⟨hr,hhp,(hh z hz).trans (by simpa using hs),hc,hcB,hν,hL,hL1⟩
/-- Zero corrections for finitely many inactive particle numbers are
legitimate for the unchanged source. -/
theorem mid_physical_zero_fixed {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (sc : MidScales) {S : ℝ → Config N → Config N}
    (hB : ∀ s∈Icc (0:ℝ) T,
      Integrable (fun X : Config N=>pairKernelAverage (shellSymmetrisedKernel α χ (sc.r N) f s) X) (productLaw f s N)) :
    MidPhysicalFixed α T f χ sc S (fun _ _=>0) (fun _ _=>0) (fun _ _=>0) := by
  have ht : TransportDifferentiable T S (fun _ _=>0) := by
    intro t ht X hX
    exact differentiableWithinAt_const _
  have hz (s : ℝ) (X : Config N) : particleTransportDerivative T S (fun _ _=>0) s X=0 := by
    unfold particleTransportDerivative
    simp
  refine ⟨?_,?_,measurable_const,measurable_const,ht,ht,?_,?_,?_,?_,?_,?_,?_⟩
  · intros; rfl
  · intros; rfl
  · intros; exact integrable_zero _ _ _
  · intros; exact integrable_zero _ _ _
  · intros; simp
  · intros; exact aestronglyMeasurable_const
  · intros; simp
  · intro s hs
    simp only [hz,zero_add,add_zero]
    exact hB s hs
  · intro s hs
    simp only [hz,sub_zero]
    exact integrable_zero _ _ _
end RieszChaos.ProofsB
