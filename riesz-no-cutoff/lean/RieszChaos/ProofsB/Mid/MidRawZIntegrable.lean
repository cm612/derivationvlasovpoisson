module
public import RieszChaos.ProofsB.Mid.MidTripleBounded
public import RieszChaos.ProofsB.Mid.MidRawCorrectionActualReg
public import RieszChaos.ProofsB.Mid.MidActualAClamped
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
theorem mid_shifted_integrable_generic {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos)
    (hpm : Measurable (Function.uncurry p)) (hAm : Measurable (Function.uncurry A))
    {C : ℝ} (hC : 0≤C) (hp : ∀ i j, |p i j|≤C) :
    let Z (X : Config N) := (N:ℝ)⁻¹ * midTripleSum (fun i j k => p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j))
    Integrable Z μ ∧ Integrable (fun X=>Z X^2) μ := by
  intro Z
  let V (i j k : Fin N) (X : Config N) := p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j)
  have hVm (i j k : Fin N) : Measurable (V i j k) := by
    have hmap : Measurable (fun X : Config N=>(X i,X k)) := (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    have hA' : Measurable (fun X : Config N=>A (X i) (X k)) := hAm.comp hmap
    have hm : Measurable (fun X : Config N=>((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k))) :=
      (measurable_pi_apply i).fst.prodMk ((measurable_pi_apply i).snd.add ((measurable_const (a:=(N:ℝ)⁻¹)).smul hA'))
    have h₁ : Measurable (fun X : Config N=>p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) := by
      change Measurable (Function.uncurry p ∘ (fun X : Config N=>(((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)),X j)))
      exact hpm.comp (hm.prodMk (measurable_pi_apply j))
    have h₂ : Measurable (fun X : Config N=>p (X i) (X j)) := by
      change Measurable (Function.uncurry p ∘ (fun X : Config N=>(X i,X j)))
      exact hpm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact h₁.sub h₂
  have hVb (i j k : Fin N) (X : Config N) : |V i j k X|≤2*C := by
    have H := abs_sub_le (p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) 0 (p (X i) (X j))
    rw [sub_zero,zero_sub,abs_neg] at H
    exact H.trans (by linarith [hp ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j),hp (X i) (X j)])
  obtain ⟨_,_,hI,hI2⟩ := mid_triple_bounded (μ:=μ) V hVm (by positivity : 0≤2*C) hVb ((N:ℝ)⁻¹)
  exact ⟨hI,hI2⟩

/-- First and second integrability of the actual shifted correction,
at fixed admissible scales. The rough finite bound is not used for
the quantitative second-norm estimate. -/
theorem mid_raw_Z_integrable {α T h r c B ν L : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) (hL : 0<L)
    (hr : 0<r) (hh : 0<h) {N : ℕ} {s : ℝ} (hs : s∈Icc 0 T) :
    let p (t : ℝ) := shlP T h α χ r f Φ (micClamp T t)
    let A := midAClamped α T χ c B ν L f Φ
    let Z := midRawCorrection (N:=N) p A
    let μ := productLaw f s N
    Integrable (Z s) μ ∧ Integrable (fun X=>Z s X^2) μ := by
  intro p A Z μ
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe hs')
  have hp := mid_primitive_joint_reg hα hb hframe hχ hr hh
  have hA := mid_A_clamped_joint_reg hα hb hframe hχ hc hcB hν hL
  have hpm : Measurable (Function.uncurry (p s)) := by
    have hm : Continuous (fun q : Phase×Phase=>(micClamp T s,q)) := continuous_const.prodMk continuous_id
    exact (hp.continuousOn.comp_continuous hm (fun _=>⟨micClamp_mem hb.hT s,mem_univ _⟩)).measurable
  have hAm : Measurable (Function.uncurry (A s)) := by
    have hm : Continuous (fun q : Phase×Phase=>(s,q)) := continuous_const.prodMk continuous_id
    exact (hA.continuousOn.comp_continuous hm (fun _=>⟨hs',mem_univ _⟩)).measurable
  obtain ⟨C,hC,HC⟩ := msh_shell_bounded hα hb hχ hr
  have hpb (i j : Phase) : |p s i j|≤C*h := msh_micTri_abs_le hb.hT hframe hh hC HC _ i j
  exact mid_shifted_integrable_generic (μ:=μ) (p s) (A s) hpm hAm (by positivity : 0≤C*h) hpb

end RieszChaos.ProofsB
