module

public import RieszChaos.ProofsB.Cut.MixJetImpulseDerivativeRows
public import RieszChaos.ProofsB.Cut.MixJetImpulseRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 375000 in
set_option maxHeartbeats 740000 in
theorem cut_mix_impulse_fixed (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hN : 1≤N) {s L c B ν : ℝ} (hs : s∈Icc 0 D.T)
    (hL : 0<L) (hL1 : L≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (w : ℝ→ℝ) (hw : Measurable w) (hwb : ∀ u∈Icc 0 L,|w u|≤1) :
    let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i k
    let P (i k : Phase) := fderiv ℝ (fun v : Pos=>U (i.1,v) k) i.2
    (∀ x : Pos,∀ k : Phase,Differentiable ℝ (fun v : Pos=>U (x,v) k)) ∧
    Measurable (Function.uncurry U) ∧ Measurable (Function.uncurry P) ∧
    ∃ M ≥ 0,∀ i k,‖P i k‖≤M := by
  intro U P
  let Q (q : (Phase×Phase)×ℝ) :=
    w q.2 • fderiv ℝ (fun v : Pos=>centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ
      (s+clamp01 L q.2) s (q.1.1.1,v) q.1.2) q.1.1.2
  have hQ : Measurable Q := by
    have H := cut_mix_centered_time_derivative_measurable D hm hN hs hL.le hL1 hc hcB hν
    have hswap : Measurable (fun q : (Phase×Phase)×ℝ=>(q.2,q.1)) := measurable_swap
    have H' := H.comp hswap
    change Measurable (fun q : (Phase×Phase)×ℝ =>
      fderiv ℝ (fun v : Pos=>centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ
        (s+clamp01 L q.2) s (q.1.1.1,v) q.1.2) q.1.1.2) at H'
    exact (hw.comp measurable_snd).smul H'
  let W (q : Phase×Phase) := ∫ u,Q (q,u) ∂(volume.restrict (Ioc 0 L))
  have hW : Measurable W := hQ.stronglyMeasurable.integral_prod_right'.measurable
  have hD (i k : Phase) :=
    cut_mix_impulse_velocity_derivative D hm hN hs hL hL1 hc hcB hν w hw hwb i.1 i.2 k
  have he (q : Phase×Phase) : P q.1 q.2=W q := by
    unfold P W U
    rw [(hD q.1 q.2).fderiv,intervalIntegral.integral_of_le hL.le]
    exact setIntegral_congr_fun measurableSet_Ioc (fun u hu=>by unfold Q; rw [clamp01_eq_of_mem_Ioc hu])
  refine ⟨fun x k v=>(hD (x,v) k).differentiableAt,
    cut_mix_impulse_measurable D hs hL.le hL1 hc hcB hν hw,?_⟩
  have hPm : Measurable (Function.uncurry P) := by simp_rw [Function.uncurry_def,he]; exact hW
  obtain ⟨C,hC,HS⟩ := cut_mix_centered_derivative_uniform D hm
  let b := C*(c^(-(1+D.α))+ν⁻¹*c^(-D.α))
  refine ⟨hPm, L*b, by positivity,?_⟩
  intro i k
  rw [he (i,k)]
  unfold W
  have hnorm (u : ℝ) (hu : u∈Ioc 0 L) : ‖Q ((i,k),u)‖≤b := by
    have H := HS N hN s hs u hu.1.le (hu.2.trans hL1) c B ν hc hcB hν i.1 i.2 k
    unfold Q
    rw [clamp01_eq_of_mem_Ioc hu,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hwb u ⟨hu.1.le,hu.2⟩)).trans H
  have H := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (s := Ioc (0:ℝ) L) (C := b) (by simp) hnorm
  simpa [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hL.le),max_eq_left hL.le,mul_comm] using H

end RieszChaos.ProofsB
