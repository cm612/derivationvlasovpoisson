module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Setting.Basic

/-! # The launch density `f 0` of the data `ChaosData` satisfies `LaunchDensity`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology
open ChaosF

theorem launch_of_chaos {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) :
    LaunchDensity (f 0) := by
  have h0 : (0 : ℝ) ∈ paddedWindow T pad := by
    unfold paddedWindow
    exact ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  refine ⟨?_, fun z => hf.positive 0 h0 z, (hf.probability 0 h0).1, (hf.probability 0 h0).2, ?_⟩
  · apply continuous_iff_continuousAt.2
    intro z
    have hS : (paddedWindow T pad ×ˢ (univ : Set Phase)) ∈ 𝓝 ((0 : ℝ), z) := by
      apply IsOpen.mem_nhds
      · exact (isOpen_Ioo).prod isOpen_univ
      · exact ⟨h0, mem_univ z⟩
    have hc : ContinuousAt (fun p : ℝ × Phase => f p.1 p.2) ((0 : ℝ), z) :=
      (hf.smooth.continuousOn.continuousAt hS)
    have hin : ContinuousAt (fun w : Phase => ((0 : ℝ), w)) z :=
      (continuousAt_const.prodMk continuousAt_id)
    exact hc.comp (f := fun w : Phase => ((0 : ℝ), w)) hin
  · refine ⟨C, c, hf.C_pos, hf.c_pos, fun z => ?_⟩
    have h := hf.density_derivatives 0 h0 z 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive 0 h0 z)] at h
    exact h

end ChaosF.BarrierProofs

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology
open ChaosF

theorem launch_of_thermal {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) :
    LaunchDensity (f 0) := by
  have h0 : (0 : ℝ) ∈ paddedWindow T pad := by
    unfold paddedWindow
    exact ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  refine ⟨?_, fun z => hf.positive 0 h0 z, (hf.probability 0 h0).1, (hf.probability 0 h0).2, ?_⟩
  · apply continuous_iff_continuousAt.2
    intro z
    have hS : (paddedWindow T pad ×ˢ (univ : Set Phase)) ∈ 𝓝 ((0 : ℝ), z) := by
      apply IsOpen.mem_nhds
      · exact (isOpen_Ioo).prod isOpen_univ
      · exact ⟨h0, mem_univ z⟩
    have hc : ContinuousAt (fun p : ℝ × Phase => f p.1 p.2) ((0 : ℝ), z) :=
      (hf.smooth.continuousOn.continuousAt hS)
    have hin : ContinuousAt (fun w : Phase => ((0 : ℝ), w)) z :=
      (continuousAt_const.prodMk continuousAt_id)
    exact hc.comp (f := fun w : Phase => ((0 : ℝ), w)) hin
  · refine ⟨C, c, hf.C_pos, hf.c_pos, fun z => ?_⟩
    have h := hf.density_derivatives 0 h0 z 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive 0 h0 z)] at h
    exact h

end ChaosF.BarrierProofs
