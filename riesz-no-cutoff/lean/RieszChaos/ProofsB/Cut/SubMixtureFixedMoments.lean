module

public import RieszChaos.ProofsB.Cut.SubMixtureBounded
public import RieszChaos.ProofsB.Cut.SubMixturePrimitive
public import RieszChaos.ProofsB.Cut.MixJetCanonical

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.N2

set_option maxHeartbeats 760000 in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 370000 in
theorem cut_sub_mix_fixed_PZ (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 2 ≤ N) (sc : MidScales) (hsc : MidPhysicalScales sc N)
    (hrh : sc.r N ≤ sc.h N) {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    let P := midPhysicalP (N := N) D.α D.T (D.F N) D.flow.Φ D.χ sc s
    let Z := midPhysicalZ (N := N) D.α D.T (D.F N) D.flow.Φ D.χ sc s
    let μ := productLaw (D.F N) s N
    Integrable P μ ∧ Integrable Z μ ∧ Integrable (fun X => Z X^2) μ := by
  intro P Z μ
  obtain ⟨hr,_,hh1,hc,hcB,hν,_,_⟩ := hsc
  have hs' := profileTimeInterval_subset hs
  have hN' : 1 ≤ N := by omega
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  let ρ := vlasovMeasure (D.F N) s
  let : IsProbabilityMeasure ρ := D.prob N hN' s hs'
  let : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (D.prob N hN' s hs')
  let p := shlP D.T (sc.h N) D.α D.χ (sc.r N) (D.F N) D.flow.Φ s
  let A := midAClamped D.α D.T D.χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) (D.F N) D.flow.Φ s
  obtain ⟨_,_,HJ⟩ := cut_mix_canonical_primitive_jets D hm ha zero_lt_one
  have hpj := HJ N hN (sc.r N) (sc.h N) s hr hrh hh1 hs
  obtain ⟨B,hB,HB⟩ := hpj.2.1
  have hΦ := cut_path_flow_all D
  have hA := (cut_sub_mix_A_smooth D hΦ hm hN' hc hcB hν (sc.L N)).continuousOn
  have hAm : Measurable (Function.uncurry A) :=
    (hA.comp_continuous (continuous_const.prodMk continuous_id :
      Continuous (fun q : Phase × Phase => (s,q))) (fun _ => ⟨hs',mem_univ _⟩)).measurable
  have hPm := measurable_pairKernelAverage (N := N) hpj.1
  have hP : Integrable (pairKernelAverage p) μ :=
    (integrable_const ((N:ℝ)*B)).mono' hPm.aestronglyMeasurable
      (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs]
        exact indd_pairAvg_bound p hB (fun i j => (HB i j).1) X)
  have hZ := mid_shifted_integrable_generic (μ := μ) p A hpj.1 hAm hB (fun i j => (HB i j).1)
  have hPe : P = pairKernelAverage p := by
    unfold P midPhysicalP mshPClamp p shlP
    rw [micClamp_of_mem hs']
  have hZe : Z = fun X => (N:ℝ)⁻¹ * midTripleSum
      (fun i j k => p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j)) := by
    unfold Z midPhysicalZ midRawCorrection p A
    simp only [micClamp_of_mem hs']
  rw [hPe,hZe]
  exact ⟨hP,hZ⟩

set_option maxHeartbeats 670000 in
theorem cut_sub_mix_fixed_W (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 2 ≤ N) (sc : MidScales) (hsc : MidPhysicalScales sc N)
    (hrh : sc.r N ≤ sc.h N) {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    let W := midPhysicalW (N := N) D.α D.T (D.F N) D.flow.Φ D.χ sc s
    let μ := productLaw (D.F N) s N
    Measurable W ∧ Integrable W μ ∧ Integrable (fun X => W X^2) μ := by
  intro W μ
  obtain ⟨hr,_,hh1,hc,hcB,hν,_,_⟩ := hsc
  have hs' := profileTimeInterval_subset hs
  have hN' : 1 ≤ N := by omega
  let ρ := vlasovMeasure (D.F N) s
  let : IsProbabilityMeasure ρ := D.prob N hN' s hs'
  let : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (D.prob N hN' s hs')
  let R := centredKernel D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) D.flow.Φ s s
  obtain ⟨_,_,HJ⟩ := cut_mix_canonical_primitive_jets D hm ha zero_lt_one
  have hpj := HJ N hN (sc.r N) (sc.h N) s hr hrh hh1 hs
  obtain ⟨hRm,hRb⟩ := cut_sub_retained_kernel_bounded (f := D.F N) D.hα D.frame D.hχ hs' hc hcB hν
  exact cut_sub_retained_integrable (μ := μ) hpj R hRm (by positivity) hRb

theorem cut_sub_mix_fixed_moments (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 2 ≤ N) (sc : MidScales) (hsc : MidPhysicalScales sc N)
    (hrh : sc.r N ≤ sc.h N) {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    let P := midPhysicalP (N := N) D.α D.T (D.F N) D.flow.Φ D.χ sc s
    let Z := midPhysicalZ (N := N) D.α D.T (D.F N) D.flow.Φ D.χ sc s
    let W := midPhysicalW (N := N) D.α D.T (D.F N) D.flow.Φ D.χ sc s
    let μ := productLaw (D.F N) s N
    Integrable P μ ∧ Integrable Z μ ∧ Integrable (fun X => Z X^2) μ ∧
      Measurable W ∧ Integrable W μ ∧ Integrable (fun X => W X^2) μ := by
  obtain ⟨hP,hZ,hZ₂⟩ := cut_sub_mix_fixed_PZ D hm ha hN sc hsc hrh hs
  exact ⟨hP,hZ,hZ₂,cut_sub_mix_fixed_W D hm ha hN sc hsc hrh hs⟩

end RieszChaos.ProofsB
