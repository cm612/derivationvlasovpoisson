module
public import RieszChaos.ProofsB.Cut.MixDASecondDerivative
public import RieszChaos.ProofsB.Mid.MidActualSecondImpulseRows
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true

set_option maxHeartbeats 700000 in
/-- Actual second-velocity A derivative, with both first rows at the
exact N2 scale L² B^d times the permitted dyadic shell count. The
same theorem holds for the unit-clock LU derivative. -/
theorem cut_DA_second_impulse_rows (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) (hα2 : V.α ≤ 2) :
    ∃ C : ℝ,0≤C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s∈Icc 0 V.T,∀ L : ℝ,0<L→L≤1→
      ∀ c B ν d : ℝ,0<c→c≤B→B≤L→0<ν→ν≤1→0≤d→d≤2-V.α→
      ∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→∀ p : Phase,
      let Q (p z : Phase) := ‖fderiv ℝ (fun a : Pos=>∫ u in (0:ℝ)..L,w u •
        centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s z (p.1,a)) p.2‖
      let μ := vlasovMeasure (V.F N) s
      Integrable (Q p) μ ∧ Integrable (fun z=>Q z p) μ ∧
      (∫ z,Q p z ∂μ)≤C*(shellJ B c+1 : ℕ)*L^2*B^d ∧
      (∫ z,Q z p ∂μ)≤C*(shellJ B c+1 : ℕ)*L^2*B^d := by
  obtain ⟨C,hC,HR⟩ := cut_mix_raw_derivative_rows V hm hα2
  obtain ⟨Csup,hCsup,HS⟩ := cut_mix_raw_derivative_uniform V hm
  refine ⟨2*C,by positivity,?_⟩
  intro N hN s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα w hw hwb p Q μ
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval V.T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := V.prob N hN s hs'
  let D (u : ℝ) (p z : Phase) := -fderiv ℝ (fun a : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+clamp01 L u) s (p.1,a) z) p.2
  have hD : Measurable (fun q : ℝ×Phase×Phase=>D q.1 q.2.1 q.2.2) :=
    (mid_raw_derivative_clamped_measurable V.hα.1 V.frame V.hχ hs hL.le hL1 hc hcB hν).neg
  have hEq (p z : Phase) : Q p z=‖∫ u in (0:ℝ)..L,w u • D u p z‖ := by
    have he := (cut_DA_second_impulse_derivative V hm hN hs hL hL1 hc hcB hν w hw hwb p.1 p.2 z).fderiv
    unfold Q
    rw [he]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hL.le] at hu
    have ht : clamp01 L u=u := by unfold clamp01; rw [min_eq_left hu.2,max_eq_right hu.1]
    change w u • fderiv ℝ (fun a : Pos=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s z (p.1,a)) p.2=w u • D u p z
    unfold D
    rw [ht]
    have ht' : s+u∈profileTimeInterval V.T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
    rw [(cut_DA_centered_second_velocity_derivative (f := V.F N) V.hα.1 V.frame V.hχ hs' ht' hc hcB hν z p.1 p.2).fderiv]
  let M := Csup*(c^(-(1+V.α))+ν⁻¹*c^(-V.α))
  let K := C*(shellJ B c+1 : ℕ)
  have hM : 0≤M := by unfold M; positivity
  have hK : 0≤K := by unfold K; positivity
  have hDb (u : ℝ) (hu : u∈Ioc 0 L) (p z : Phase) : ‖D u p z‖≤M :=
    by unfold D; rw [norm_neg]; exact HS s hs (clamp01 L u) (clamp01_mem hL.le u).1 ((clamp01_mem hL.le u).2.trans hL1) c B ν hc hcB hν p.1 p.2 z
  have hR1 (u : ℝ) (hu : u∈Ioc 0 L) : ∫ z,‖D u p z‖ ∂μ≤K*(u*B^d+ν^2*B^(1+d)) := by
    have ht := clamp01_eq_of_mem_Ioc hu
    unfold D
    rw [ht]
    simp only [norm_neg]
    exact (HR N hN s hs u hu.1.le (hu.2.trans hL1) c B ν d hc hcB (hBL.trans hL1) hν hd hdα p).2.2.1
  have hR2 (u : ℝ) (hu : u∈Ioc 0 L) : ∫ z,‖D u z p‖ ∂μ≤K*(u*B^d+ν^2*B^(1+d)) := by
    have ht := clamp01_eq_of_mem_Ioc hu
    unfold D
    rw [ht]
    simp only [norm_neg]
    exact (HR N hN s hs u hu.1.le (hu.2.trans hL1) c B ν d hc hcB (hBL.trans hL1) hν hd hdα p).2.2.2
  have hMap1 : Measurable (fun q : ℝ×Phase=>(q.1,p,q.2)) :=
    measurable_fst.prodMk ((measurable_const : Measurable (fun _ : ℝ×Phase=>p)).prodMk measurable_snd)
  have hMap2 : Measurable (fun q : ℝ×Phase=>(q.1,q.2,p)) :=
    measurable_fst.prodMk (measurable_snd.prodMk (measurable_const : Measurable (fun _ : ℝ×Phase=>p)))
  have hm1 : Measurable (fun q : ℝ×Phase=>D q.1 p q.2) := by
    have H : Measurable ((fun q : ℝ×Phase×Phase=>D q.1 q.2.1 q.2.2) ∘ (fun q : ℝ×Phase=>(q.1,p,q.2))) := hD.comp hMap1
    exact H
  have hm2 : Measurable (fun q : ℝ×Phase=>D q.1 q.2 p) := by
    have H : Measurable ((fun q : ℝ×Phase×Phase=>D q.1 q.2.1 q.2.2) ∘ (fun q : ℝ×Phase=>(q.1,q.2,p))) := hD.comp hMap2
    exact H
  obtain ⟨hI1,hR1'⟩ := mid_derivative_time_row (μ:=μ) (fun u z=>D u p z) w hm1 hw hL hB hBL hν hν1 hK hM
    (fun u hu z=>hDb u hu p z) (fun u hu=>hwb u ⟨hu.1.le,hu.2⟩) hR1
  obtain ⟨hI2,hR2'⟩ := mid_derivative_time_row (μ:=μ) (fun u z=>D u z p) w hm2 hw hL hB hBL hν hν1 hK hM
    (fun u hu z=>hDb u hu z p) (fun u hu=>hwb u ⟨hu.1.le,hu.2⟩) hR2
  rw [show Q p=(fun z=>‖∫ u in (0:ℝ)..L,w u • D u p z‖) from funext (hEq p)]
  simp_rw [hEq]
  refine ⟨hI1,hI2,hR1'.trans_eq ?_,hR2'.trans_eq ?_⟩ <;> unfold K <;> ring

end RieszChaos.ProofsB
