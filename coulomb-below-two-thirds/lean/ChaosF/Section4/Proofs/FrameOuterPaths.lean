module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.FrameOuterTest
public import ChaosF.Section4.Proofs.FrameSliceTransfer
public import ChaosF.Section4.Proofs.TestedProb
public import RepulsiveChaos.Likelihood.Outer.ExteriorScore
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open ChaosF.BarrierProofs

/-- Joint measurability of the likelihood along initial
configurations, with time clamped solely outside the physical
interval. -/
theorem frame_likelihood_joint {T pad C c : ℝ} {f : ℝ→Phase→ℝ}
    (hf : BaseData T pad C c f) {K : Pos→Pos} (hK : General.FlowKernel K)
    (N : ℕ) (hN : 1≤N) :
    Measurable (fun p : ℝ×Config N=>General.likelihood K f (RepulsiveChaos.tpClamp T p.1) p.2) := by
  have hfl := bf_flow_general K hK N hN
  have hgood := hfl.1
  have hgrp := hfl.2.2.2.2.1
  let cl := RepulsiveChaos.tpClamp T
  have hcl : Continuous cl := RepulsiveChaos.tpClamp_continuous T
  have hclW (u : ℝ) : cl u∈paddedWindow T pad :=
    dns_stop_padded hf.toDensData (RepulsiveChaos.tpClamp_mem hf.T_pos.le u)
  have hfc : Continuous (fun p : ℝ×Phase=>f (cl p.1) p.2) :=
    hf.smooth.continuousOn.comp_continuous ((hcl.comp continuous_fst).prodMk continuous_snd)
      (fun p=>⟨hclW _,mem_univ _⟩)
  have hf0 : Measurable (f 0) := (dns_slice_cont hf (t:=0) ⟨by linarith [hf.pad_pos],by linarith [hf.pad_pos,hf.T_pos]⟩).measurable
  let Y := fun p : ℝ×Config N=>General.flow K (cl p.1) p.2
  have hYm : Measurable Y := hfl.2.2.2.1.comp ((hcl.measurable.comp measurable_fst).prodMk measurable_snd)
  have he (p : ℝ×Config N) :
      General.likelihood K f (cl p.1) p.2=
        if p.2∈General.goodInitial K then
          Real.log (∏ i,f 0 (p.2 i))-Real.log (∏ i,f (cl p.1) (Y p i))
        else 0 := by
    by_cases h : p.2∈General.goodInitial K
    · unfold General.likelihood General.particleDensity RepulsiveChaos.referenceDensity
      rw [if_pos h,if_pos (bf_flow_good h (cl p.1)),if_pos h]
      unfold Y
      rw [hgrp,neg_add_cancel,bf_flow_zero]
    · simp [General.likelihood,h]
  change Measurable (fun p : ℝ×Config N=>General.likelihood K f (cl p.1) p.2)
  simp_rw [he]
  apply Measurable.ite (measurable_snd hgood)
  · apply Measurable.sub
    · exact Real.measurable_log.comp (Finset.measurable_prod _ fun i _=>hf0.comp ((measurable_pi_apply i).comp measurable_snd))
    · exact Real.measurable_log.comp (Finset.measurable_prod _ fun i _=>hfc.measurable.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp hYm)))
  · exact measurable_const


/-- General entire flow is continuous in time, including the
constant extension on invalid initial data. -/
theorem frame_flow_time_cont {K : Pos→Pos} {N : ℕ} (Z : Config N) :
    Continuous (fun u=>General.flow K u Z) := by
  by_cases hZ : Z∈General.goodInitial K
  · exact continuous_iff_continuousAt.mpr fun u=>((bf_chosen_entire hZ).2.2 u).continuousAt
  · have he : (fun u=>General.flow K u Z)=fun _=>Z := by funext u; unfold General.flow; rw [dif_neg hZ]
    rw [he]
    exact continuous_const

/-- A continuous bounded odd score kernel evaluated on a general
flow is jointly measurable, and time-continuous on the interval. -/
theorem frame_score_paths {T pad Cf cf Cs : ℝ} {f : ℝ→Phase→ℝ} {s : ℝ→Phase→Pos}
    (hf : BaseData T pad Cf cf f) (hs : VelData T pad Cs s) (N : ℕ) (hN : 1≤N)
    (P K : Pos→Pos) (hP : General.FlowKernel P)
    (hK : Continuous K) (hKo : ∀ x,K (-x)= -K x)
    (B : ℝ) (hB : 0≤B) (hcap : ∀ x,‖K x‖≤B) :
    let Q := fun u Z=>scoreSumS s f K u (General.flow P u Z)
    Measurable (fun p : ℝ×Config N=>Q (RepulsiveChaos.tpClamp T p.1) p.2) ∧
      (∀ Z,ContinuousOn (fun u=>Q u Z) (Icc 0 T)) ∧
      (∀ Z u,u∈Icc 0 T→|Q u Z|≤(N:ℝ)^2*(8*Cs*B)) := by
  intro Q
  have hfl := bf_flow_general P hP N hN
  have hbound := gen_scoreSum_joint hf.toDensData hs hK hKo hB hcap N
  let cl := RepulsiveChaos.tpClamp T
  have hcl := RepulsiveChaos.tpClamp_continuous T
  have hYm : Measurable (fun p : ℝ×Config N=>General.flow P (cl p.1) p.2) :=
    hfl.2.2.2.1.comp ((hcl.measurable.comp measurable_fst).prodMk measurable_snd)
  refine ⟨?_,?_,?_⟩
  · have he := hbound.measurable.comp (measurable_fst.prodMk hYm)
    exact he
  · intro Z
    have hY := frame_flow_time_cont (K:=P) Z
    exact (hbound.comp (continuous_id.prodMk hY)).continuousOn.congr
      (fun u hu=>by change Q u Z=scoreSumS s f K (cl u) (General.flow P u Z); rw [show cl u=u from RepulsiveChaos.tpClamp_of_mem hu])
  · intro Z u hu
    exact gen_scoreSum_cap hf.toDensData hs hK hKo hB hcap
      (gen_stop_padded hf.toDensData hu) hN (General.flow P u Z)

/-- Actual outer score along the physical flow, with a polynomial
cap for the exceptional-time estimate. -/
theorem frame_outer_score_paths_of {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf Cs : ℝ}
    (hE : E.Good pad Cf cf) {s : ℝ→Phase→Pos} (hs : VelData E.T pad Cs s) (N : ℕ) (hN : 2≤N) :
    let K := fun x=>E.K N x-nearK E χ N x
    let Q := fun u Z=>scoreSumS s E.f K u (General.flow (E.K N) u Z)
    Measurable (fun p : ℝ×Config N=>Q (RepulsiveChaos.tpClamp E.T p.1) p.2) ∧
      (∀ Z,ContinuousOn (fun u=>Q u Z) (Icc 0 E.T)) ∧
      (∀ Z u,u∈Icc 0 E.T→|Q u Z|≤8*Cs*(N:ℝ)^4) := by
  intro K Q
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1≤N := by omega
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hfk := tested_core_flowKernel E.ζ hE.cut hε
  have heq : K=RepulsiveChaos.outerForce χ frameOuterDelta (1/2) N := frame_outer_kernel hχ hE N hN
  have hB := RepulsiveChaos.outer_kernel_bounds (δ:=frameOuterDelta) (σ:=1/2) hχ hN1 (by norm_num) (by norm_num)
  dsimp only at hB
  rw [frame_outer_tau,←heq] at hB
  have hτ0 : 0<scTau N := (future_step_scales N hN).2.1
  obtain ⟨hm,hc,hcap⟩ := frame_score_paths hE.data hs N hN1 (E.K N) K hfk hB.1 hB.2.1
    ((scTau N)⁻¹^2) (by positivity) hB.2.2.2.1
  refine ⟨hm,hc,?_⟩
  intro Z u hu
  have hτ : (N:ℝ)⁻¹≤scTau N := (light_far_scale_floor N hN).1.trans (future_step_scales N hN).2.2.2.2.2.1
  have h := inv_anti₀ (inv_pos.mpr hn) hτ
  rw [inv_inv] at h
  have hCf : 0≤Cs := hs.C_nonneg (gen_stop_padded hE.data.toDensData ⟨le_rfl,hE.data.T_pos.le⟩)
  exact (hcap Z u hu).trans (((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr hτ0.le) h 2) (by positivity : 0≤8*Cs)) (by positivity))).trans_eq (by ring))

/-- `frame_outer_score_paths_of` for the velocity field of the environment. -/
theorem frame_outer_score_paths {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (N : ℕ) (hN : 2≤N) :
    let K := fun x=>E.K N x-nearK E χ N x
    let Q := fun u Z=>scoreSumS E.s E.f K u (General.flow (E.K N) u Z)
    Measurable (fun p : ℝ×Config N=>Q (RepulsiveChaos.tpClamp E.T p.1) p.2) ∧
      (∀ Z,ContinuousOn (fun u=>Q u Z) (Icc 0 E.T)) ∧
      (∀ Z u,u∈Icc 0 E.T→|Q u Z|≤8*Cf*(N:ℝ)^4) :=
  frame_outer_score_paths_of hχ hE hE.vel N hN

end ChaosF.Proofs
