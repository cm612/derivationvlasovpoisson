module
public import RieszChaos.ProofsB.Cut.SymRegPrimitiveBound
public import RieszChaos.ProofsB.Cut.SymRegPhysical
public import RieszChaos.ProofsB.Cut.SubMixtureBounded
public import RieszChaos.ProofsB.Cut.NineFixed
public import RieszChaos.ProofsB.Cut.SymNineSource
@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.N2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 740000 in
theorem cut_sym_fixed_moments (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    {N : ℕ} (sc : MidScales) (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    let P := cut_sym_raw_P D R (N := N) sc s
    let Z := cut_sym_raw_Z D R (N := N) sc s
    let W := cut_sym_raw_W D R (N := N) sc s
    let μ := productLaw D.g s N
    Integrable P μ ∧ Integrable Z μ ∧ Integrable (fun X => Z X^2) μ ∧
      Measurable W ∧ Integrable W μ ∧ Integrable (fun X => W X^2) μ := by
  intro P Z W μ
  obtain ⟨hr,hh,_,hc,hcB,hν,_,_⟩ := hsc
  have hs' := profileTimeInterval_subset hs
  let ρ := vlasovMeasure D.g s
  let _ : IsProbabilityMeasure ρ := h.base.isProbabilityMeasure_vlasovMeasure h.frame hs'
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw
    (h.base.isProbabilityMeasure_vlasovMeasure h.frame hs')
  let p := cut_sym_p D R N (sc.r N) (sc.h N) s
  let A := midAClamped 2 D.T D.χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) D.g D.flow.Φ s
  let J := centredKernel 2 D.g D.χ (sc.B N) (sc.c N) (sc.nu N) D.flow.Φ s s
  obtain ⟨_,hpm,hgm,B,hB,HB⟩ := cut_sym_p_bound D R h N hr hh hs
  have hpB (i j : Phase) : |p i j| ≤ B := (HB i j).1
  have hgB (i j : Phase) : ‖midPrimitiveG p i j‖ ≤ B := (HB i j).2
  have hA := (cut_sym_A_smooth D R h hc hcB hν (sc.L N)).continuousOn
  have hAm : Measurable (Function.uncurry A) := by
    let e (q : Phase×Phase) : ℝ×Phase×Phase := (s,q)
    have he : Continuous e := continuous_const.prodMk continuous_id
    exact (hA.comp_continuous he (fun _ => ⟨hs',mem_univ _⟩)).measurable
  have hPm := measurable_pairKernelAverage (N := N) hpm
  have hP : Integrable (pairKernelAverage p) μ :=
    (integrable_const ((N:ℝ)*B)).mono' hPm.aestronglyMeasurable
      (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs]
        exact indd_pairAvg_bound p hB hpB X)
  have hZ := mid_shifted_integrable_generic (μ := μ) p A hpm hAm hB hpB
  have hPe : P = pairKernelAverage p := by
    unfold P cut_sym_raw_P mshPClamp p cut_sym_p
    rw [micClamp_of_mem hs']
  have hZe : Z = fun X => (N:ℝ)⁻¹ * midTripleSum
      (fun i j k => p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j)) := by
    unfold Z cut_sym_raw_Z midRawCorrection p A
    simp only [micClamp_of_mem hs']
  rw [hPe,hZe]
  have hα : IsRieszExponent 2 := by simpa only [h.alpha] using D.hα
  obtain ⟨hJm,hJb⟩ := cut_sub_retained_kernel_bounded (f:=D.g) hα h.frame D.hχ hs' hc hcB hν
  have hW := mid_retained_integrable_generic (μ:=μ) (midPrimitiveG p) J hgm hJm hB (by positivity) hgB hJb
  exact ⟨hP,hZ.1,hZ.2,hW⟩

def cut_sym_fixed_residuals (D : CutTrial) (R : ℕ → ℝ) (sc : MidScales) (N : ℕ) : Prop :=
  ∀ s ∈ Icc 0 D.T,
    Integrable (cut_sym_e1_raw D R sc (N:=N) s) (productLaw D.g s N) ∧
    Integrable (cut_sym_e2_raw D R sc (N:=N) s) (productLaw D.g s N)

theorem cut_sym_nine_fixed (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    {N : ℕ} (sc : MidScales) (hsc : MidPhysicalScales sc N) (he : cut_sym_fixed_residuals D R sc N) :
    let P := cut_sym_raw_P D R (N := N) sc
    let Z := cut_sym_raw_Z D R (N := N) sc
    let W := cut_sym_raw_W D R (N := N) sc
    let Q := cut_sym_Q D R N (sc.r N)
    cut_mix_physical_reg D P Z ∧ cut_nine_fixed D.T D.g Q (D.S N) P Z W ∧
    ∀ s ∈ Icc 0 D.T,
      let B := pairKernelAverage (N:=N) (Q s)
      let μ := productLaw D.g s N
      Measurable B ∧ Integrable B μ ∧ Integrable (fun X => B X^2) μ := by
  intro P Z W Q
  have hreg := cut_sym_physical_reg D R h sc hsc
  have hmom (s : ℝ) (hs : s ∈ Icc 0 D.T) := cut_sym_fixed_moments D R h sc hsc hs
  exact ⟨hreg,⟨hreg.symP,hreg.symZ,hreg.measP,hreg.measZ,hreg.tdP,hreg.tdZ,
    fun s hs => (hmom s hs).1,
    fun s hs => (hmom s hs).2.1,
    fun s hs => (hmom s hs).2.2.1,
    fun s hs => (hmom s hs).2.2.2.1.aestronglyMeasurable,
    fun s hs => (hmom s hs).2.2.2.2.2,
    fun s hs => (he s hs).1,
    fun s hs => (he s hs).2⟩,
    fun s hs => cut_sym_B_integrable D R h N hsc.1 hs⟩

end RieszChaos.ProofsB
