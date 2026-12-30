module

public import RieszChaos.ProofsB.Mid.MidCenteredTimeMeas
public import RieszChaos.ProofsB.Mid.MidActualCenteredDerivative

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 750000

/-- Derivative of the actual weighted centered time impulse in the
first starting velocity. Applies both to A and LU. The result is
the integral of the real centered kernel derivative. -/
theorem mid_actual_impulse_velocity_derivative {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s L c B ν : ℝ} (hs : s∈Icc 0 T)
    (hL : 0<L) (hL1 : L≤1) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (w : ℝ→ℝ) (hw : Measurable w) (hwb : ∀ u∈Icc 0 L,|w u|≤1)
    (x v : Pos) (z : Phase) :
    HasFDerivAt (fun a : Pos=>∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s (x,a) z)
      (∫ u in (0:ℝ)..L,w u • fderiv ℝ (fun a : Pos=>centredKernel α f χ B c ν Φ (s+u) s (x,a) z) v) v := by
  obtain ⟨C,hC,HC⟩ := mid_raw_derivative_uniform hα hbase hframe hχ
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  let τ := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  let t (u : ℝ) := clamp01 L u
  let F (a : Pos) (u : ℝ) := w (t u) • centredKernel α f χ B c ν Φ (s+t u) s (x,a) z
  let D (a : Pos) (u : ℝ) := fderiv ℝ (fun b : Pos=>F b u) a
  have ht (u : ℝ) : t u∈Icc 0 L := clamp01_mem hL.le u
  have ht1 (u : ℝ) : t u≤1 := (ht u).2.trans hL1
  have ht' (u : ℝ) : s+t u∈profileTimeInterval T := ⟨by linarith [hs.1,(ht u).1],by linarith [hs.2,ht1 u]⟩
  have hw' : Measurable (fun u=>w (t u)) := hw.comp (continuous_clamp01 L).measurable
  have hm := mid_centered_time_measurable hα hframe hχ hs hL.le hL1 hc hcB hν
  have hFm (a : Pos) : Measurable (F a) := by
    have hmap : Measurable (fun u : ℝ=>(u,((x,a),z))) := measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ=>((x,a),z)))
    have Hm0 : Measurable ((fun q : ℝ×Phase×Phase=>centredKernel α f χ B c ν Φ (s+clamp01 L q.1) s q.2.1 q.2.2) ∘ (fun u : ℝ=>(u,((x,a),z)))) := hm.comp hmap
    have Hm : Measurable (fun u : ℝ=>centredKernel α f χ B c ν Φ (s+t u) s (x,a) z) := Hm0
    exact hw'.smul Hm
  have hFb (a : Pos) (u : ℝ) : ‖F a u‖≤2*c^(-α) := by
    unfold F
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hwb (t u) (ht u))).trans ?_
    exact (norm_sub_le _ _).trans ((add_le_add
      (norm_rawKernel_le_cpow (by linarith) hχ (hc.trans_le hcB) hc hν hcB Φ _ _ _ _)
      (norm_centring_le_cpow (by linarith) hbase hframe hχ (hc.trans_le hcB) hc hν hcB (ht' u) hs' (x,a))).trans_eq (by ring))
  have hDiff (a : Pos) (u : ℝ) : DifferentiableAt ℝ (fun b=>F b u) a := by
    change DifferentiableAt ℝ (w (t u) • (fun b : Pos=>centredKernel α f χ B c ν Φ (s+t u) s (x,b) z)) a
    exact ((mid_actual_centered_derivative hα hbase hframe hχ hs (ht u).1 (ht1 u) hc hcB hν x a z).const_smul (w (t u))).differentiableAt
  let M := C*(c^(-(1+α))+ν⁻¹*c^(-α))
  have hM : 0≤M := by unfold M; positivity
  have hRawDb (a : Pos) (u : ℝ) (y : Phase) :
      ‖fderiv ℝ (fun b : Pos=>rawKernel α χ B c ν Φ (s+t u) s (x,b) y) a‖≤M :=
    HC s hs' (t u) (ht u).1 (ht1 u) (ht' u).2 c B ν hc hcB hν x a y
  have hcentD (a : Pos) (u : ℝ) := (mid_actual_centered_derivative hα hbase hframe hχ hs (ht u).1 (ht1 u) hc hcB hν x a z).fderiv
  have hD_eq (a : Pos) (u : ℝ) :
      D a u=w (t u) • (fderiv ℝ (fun b : Pos=>rawKernel α χ B c ν Φ (s+t u) s (x,b) z) a-
        (∫ y,fderiv ℝ (fun b : Pos=>rawKernel α χ B c ν Φ (s+t u) s (x,b) y) a ∂μ)) := by
    unfold D F
    have H := ((mid_actual_centered_derivative hα hbase hframe hχ hs (ht u).1 (ht1 u) hc hcB hν x a z).const_smul (w (t u))).fderiv
    exact H
  have hmD := mid_centered_raw_derivative_time_measurable hα hbase hframe hχ hs hL.le hL1 hc hcB hν
  have hDm (a : Pos) : Measurable (D a) := by
    have hmap : Measurable (fun u : ℝ=>(u,((x,a),z))) := measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ=>((x,a),z)))
    have Hm0 : Measurable ((fun q : ℝ×Phase×Phase=>fderiv ℝ (fun b : Pos=>rawKernel α χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,b) q.2.2) q.2.1.2-
        ∫ y,fderiv ℝ (fun b : Pos=>rawKernel α χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,b) y) q.2.1.2 ∂μ) ∘ (fun u : ℝ=>(u,((x,a),z)))) := hmD.comp hmap
    have Hm : Measurable (fun u : ℝ=>fderiv ℝ (fun b : Pos=>rawKernel α χ B c ν Φ (s+t u) s (x,b) z) a-
        ∫ y,fderiv ℝ (fun b : Pos=>rawKernel α χ B c ν Φ (s+t u) s (x,b) y) a ∂μ) := Hm0
    have Hm' := hw'.smul Hm
    rw [show D a=(fun u=>w (t u) • (fderiv ℝ (fun b : Pos=>rawKernel α χ B c ν Φ (s+t u) s (x,b) z) a-
        ∫ y,fderiv ℝ (fun b : Pos=>rawKernel α χ B c ν Φ (s+t u) s (x,b) y) a ∂μ)) from funext (hD_eq a)]
    exact Hm'
  have hDb (a : Pos) (u : ℝ) : ‖D a u‖≤2*M := by
    rw [hD_eq,norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hwb (t u) (ht u))).trans ?_
    have hI : (∫ y,‖fderiv ℝ (fun b : Pos=>rawKernel α χ B c ν Φ (s+t u) s (x,b) y) a‖ ∂μ)≤M := by
      have H := integral_mono_of_nonneg (μ:=μ) (ae_of_all _ (fun _=>norm_nonneg _)) (integrable_const M) (ae_of_all _ (hRawDb a u))
      simpa using H
    exact (norm_sub_le _ _).trans ((add_le_add (hRawDb a u z) ((norm_integral_le_integral_norm _).trans hI)).trans_eq (by ring))
  have H := mid_differentiate_mean (μ:=τ) F hFm hFb hDiff hDm hDb v
  have hF_eq (a : Pos) : (∫ u,F a u ∂τ)=∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s (x,a) z := by
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have he : t u=u := clamp01_eq_of_mem_Ioc hu
    change w (t u) • centredKernel α f χ B c ν Φ (s+t u) s (x,a) z=w u • centredKernel α f χ B c ν Φ (s+u) s (x,a) z
    rw [he]
  have hD_int : (∫ u,D v u ∂τ)=∫ u in (0:ℝ)..L,w u • fderiv ℝ (fun a : Pos=>centredKernel α f χ B c ν Φ (s+u) s (x,a) z) v := by
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have he : t u=u := clamp01_eq_of_mem_Ioc hu
    rw [hD_eq,←hcentD v u,he]
  have H' : HasFDerivAt (fun a=>∫ u,F a u ∂τ) (∫ u,D v u ∂τ) v := H
  rw [show (fun a=>∫ u,F a u ∂τ)=(fun a=>∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s (x,a) z) from funext hF_eq,hD_int] at H'
  exact H'

end RieszChaos.ProofsB
