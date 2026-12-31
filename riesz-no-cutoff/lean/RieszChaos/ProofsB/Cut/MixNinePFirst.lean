module

public import RieszChaos.ProofsB.Cut.MixJetPrimitiveRow
public import RieszChaos.ProofsB.Cut.MixJetPrimitiveFixed
public import RieszChaos.ProofsB.Cut.MixNineGradient
public import RieszChaos.ProofsB.Mid.MidPFirst
public import RieszChaos.ProofsB.Mid.MidL1Assembly
public import RieszChaos.ProofsB.Mid.MidPhysicalData

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 CoulombCutoff Set MeasureTheory Filter
open scoped ENNReal

set_option maxHeartbeats 500000 in
private theorem cut_mix_nine_row_L2_real (μ : Measure Phase) [IsProbabilityMeasure μ]
    (p : Phase → Phase → ℝ) (hpm : Measurable (Function.uncurry p)) {P₀ P : ℝ}
    (hP₀ : 0 ≤ P₀) (hP : 0 ≤ P) (hpb : ∀ i j, |p i j| ≤ P₀)
    (hProw : rowNorm μ p ≤ ENNReal.ofReal P) :
    ∀ i, (∫ j,p i j^2 ∂μ) ≤ P^2 := by
  intro i
  have hpm' : Measurable (p i) := hpm.comp (measurable_prodMk_left (x := i))
  have hI : Integrable (fun j => p i j^2) μ :=
    (integrable_const (P₀^2)).mono' (hpm'.pow_const 2).aestronglyMeasurable (ae_of_all _ fun j => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpb i j) 2)
  have hLp : eLpNorm (p i) 2 μ ≤ ENNReal.ofReal P :=
    (le_iSup (fun j => eLpNorm (p j) 2 μ) i).trans hProw
  have H := (mid_real_L2_eq (p i) hpm'.aestronglyMeasurable hI).le.trans
    (ENNReal.toReal_le_of_le_ofReal hP hLp)
  exact (Real.sqrt_le_iff.mp H).2


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 740000 in
theorem cut_mix_nine_P_first (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N,D.a N=velocityScore (D.F N)) (hα2 : D.α≤2)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α) :
    UniformShellTimeStarBound K D.T
      (fun z N s=>configL1Norm (D.F N) s (midPhysicalP (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (sc z) s))
      (fun z N=>Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by
  intro η hη
  obtain ⟨H,hH,hH1,C,hC,HC⟩ := cut_mix_primitive_row D hm ha hη
  obtain ⟨_,_,HG⟩ := cut_mix_nine_gradient D hm ha hα2 hsc hdα hη
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hhsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh hH
  refine ⟨C,hC,?_⟩
  filter_upwards [HG,Hh,Hhsmall,hsc.positive_lengths,hsc.r_le_h,eventually_ge_atTop (2:ℕ)]
    with N hg hh hsmall hp hrh hN z hz s hs
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,_,_⟩ := hp z hz
  have hhh : a.h N≤H := (by simpa only [mul_one] using hh z hz : a.h N≤Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hsmall)
  have hh1 := hhh.trans hH1
  have hn : 1≤N := by omega
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hn s (profileTimeInterval_subset hs)
  let _ : IsProbabilityMeasure (productLaw (D.F N) s N) := isProbabilityMeasure_productLaw (D.prob N hn s (profileTimeInterval_subset hs))
  let p := shlP D.T (a.h N) D.α D.χ (a.r N) (D.F N) D.flow.Φ s
  let P₁ := C*(N:ℝ)^η*(Real.sqrt (a.h N)*a.r N^a.d)
  have hP₁ : 0≤P₁ := by unfold P₁; positivity
  obtain ⟨_,hpm,_,Q,hQ,hpb,_,_⟩ := cut_mix_primitive_fixed D hm ha hN hr (hrh z hz) hh1 hs (hg z hz s hs false).1
  have hrow := HC N hN a.d (hsc.d_nonneg z hz) (hdα z hz) _ _ s hr (hrh z hz) hhh hs
  have hR := cut_mix_nine_row_L2_real μ p hpm hQ hP₁ hpb hrow
  have hcent := cut_mix_canonical_primitive_center D hm ha hN hr hhpos hh1 hs
  have hI : Integrable (fun q : Phase×Phase=>p q.1 q.2^2) (μ.prod μ) :=
    (integrable_const (Q^2)).mono' (hpm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpb q.1 q.2) 2)
  have hprod : (∫ q : Phase×Phase,p q.1 q.2^2 ∂(μ.prod μ))≤P₁^2 := by
    rw [integral_prod _ hI]
    exact (integral_mono (hI.integral_prod_left) (integrable_const _) hR).trans_eq (by simp)
  let V (X : Config N) := pairKernelAverage p X
  have hV : midPhysicalP (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ a s=V := by
    unfold midPhysicalP mshPClamp
    rw [indc_micClamp_of_mem hs]
    rfl
  have hVm := indc_pairAvg_memLp (N:=N) μ p hpm hI
  have hVI := (memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).mp hVm
  have hsq := (inda_A0 (N:=N) μ p hpm hI hcent.2 hcent.1).trans hprod
  have H := (mid_real_L1_le_L2 V hVm.aestronglyMeasurable hVI).2.trans
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hP₁))
  have hnorm : 0≤configL1Norm (D.F N) s V := integral_nonneg (fun _=>abs_nonneg _)
  rw [hV,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hnorm,abs_of_nonneg (by positivity)]
  exact H

end RieszChaos.ProofsB
