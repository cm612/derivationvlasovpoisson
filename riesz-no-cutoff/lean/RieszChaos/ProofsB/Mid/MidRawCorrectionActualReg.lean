module
public import RieszChaos.ProofsB.Mid.MidAClampedJointReg
public import RieszChaos.ProofsB.Mid.MidPrimitiveJointReg
public import RieszChaos.ProofsB.Mid.MidClampKernelMeasurable
public import RieszChaos.ProofsB.Mid.MidRawCorrectionTransport
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- The actual shifted correction has the measurable and transport
differentiable interfaces needed for the raw certificate, including
time endpoints. -/
theorem mid_raw_correction_actual_reg {α T h r c B ν L : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) (hL : 0<L) (hr : 0<r) (hh : 0<h)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) :
    let p (s : ℝ) := shlP T h α χ r f Φ (micClamp T s)
    let A := midAClamped α T χ c B ν L f Φ
    let Z := midRawCorrection (N:=N) p A
    Measurable (Function.uncurry Z) ∧ TransportDifferentiable T S Z := by
  intro p A Z
  have hp := mid_primitive_joint_reg hα hb hframe hχ hr hh
  have hA := mid_A_clamped_joint_reg hα hb hframe hχ hc hcB hν hL
  have hpc : ContDiffOn ℝ 1 (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) := by
    apply hp.congr
    intro q hq
    unfold p
    rw [micClamp_of_mem hq.1]
  have hpm : Measurable (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2) :=
    mid_clamp_kernel_measurable hb.hT _ hp.continuousOn
  have hAm : Measurable (fun q : ℝ×Phase×Phase=>A q.1 q.2.1 q.2.2) := by
    have H := mid_clamp_kernel_measurable hb.hT _ hA.continuousOn
    have he (q : ℝ×Phase×Phase) :
        A (micClamp T q.1) q.2.1 q.2.2=A q.1 q.2.1 q.2.2 := by
      unfold A midAClamped
      rw [micClamp_of_mem (micClamp_mem hb.hT q.1)]
    change Measurable (fun q : ℝ×Phase×Phase=>A (micClamp T q.1) q.2.1 q.2.2) at H
    simp_rw [he] at H
    exact H
  exact ⟨mid_raw_correction_measurable p A hpm hAm,
    mid_raw_correction_transport hS p A (fun q hq=>hpc.differentiableOn one_ne_zero q hq)
      (fun q hq=>hA.differentiableOn one_ne_zero q hq)⟩
end RieszChaos.ProofsB
