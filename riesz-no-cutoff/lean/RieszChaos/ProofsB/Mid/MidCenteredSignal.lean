module

public import RieszChaos.ProofsB.Mid.MidN2Adapter
public import RieszChaos.ProofsB.MicLagTri

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

/-- Continuity of the actual centered annular force along a fixed
reference pair of trajectories, clamped in time. The centering is
under the fixed starting law; no joint derivative of f is needed. -/
theorem mid_centered_signal_continuous {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hT : 0<T) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {c B ν s : ℝ} (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (hs : s∈profileTimeInterval T) (p z : Phase) :
    Continuous (fun r : ℝ=>centredKernel α f χ B c ν Φ (micClamp T r) s p z) := by
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  let F (r : ℝ) (w : Phase) := rawKernel α χ B c ν Φ (micClamp T r) s p w
  have hraw := mid_annulus_raw_continuous hα hχ hc hcB hν
  have hFrow (r : ℝ) : Continuous (F r) := by
    have hflow := continuous_flow_shifted hframe (micClamp_mem hT r) hs
    have H := hraw.comp ((continuous_const : Continuous (fun _ : Phase=>Φ (micClamp T r) s p)).prodMk hflow)
    change Continuous (fun w : Phase=>midAnnulusRaw α χ c B ν (Φ (micClamp T r) s p) (Φ (micClamp T r) s w))
    exact H
  have hFtime (w : Phase) : Continuous (fun r=>F r w) := by
    have hΦ (k : Phase) : ContinuousOn (fun r : ℝ=>Φ r s k) (profileTimeInterval T) :=
      fun r hr=>(hframe.characteristics.deriv r hr s hs k).continuousWithinAt
    have hg (k : Phase) : Continuous (fun r : ℝ=>Φ (micClamp T r) s k) :=
      (hΦ k).comp_continuous (micClamp_continuous T) (fun r=>micClamp_mem hT r)
    have H := hraw.comp ((hg p).prodMk (hg w))
    change Continuous (fun r : ℝ=>midAnnulusRaw α χ c B ν (Φ (micClamp T r) s p) (Φ (micClamp T r) s w))
    exact H
  have hFb (r : ℝ) (w : Phase) : ‖F r w‖≤c^(-α) :=
    norm_rawKernel_le_cpow (by linarith [hα] : 0<α) hχ (hc.trans_le hcB) hc hν hcB Φ (micClamp T r) s p w
  have hMean : Continuous (fun r=>∫ w,F r w ∂μ) :=
    continuous_of_dominated (bound:=fun _=>c^(-α)) (fun r=>(hFrow r).aestronglyMeasurable)
      (fun r=>ae_of_all _ (hFb r)) (integrable_const _) (ae_of_all _ hFtime)
  change Continuous (fun r=>F r z-∫ w,F r w ∂μ)
  exact (hFtime z).sub hMean

end RieszChaos.ProofsB
