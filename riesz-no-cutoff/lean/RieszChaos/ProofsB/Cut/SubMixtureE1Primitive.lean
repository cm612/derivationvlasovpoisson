module

public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetPrimitiveFixed
public import RieszChaos.ProofsB.Cut.NineOuter
public import RieszChaos.ProofsB.Mid.MidUniformRawL2

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory CoulombCutoff
open scoped ENNReal

set_option maxHeartbeats 510000 in
theorem cut_sub_mix_pair_square_real (μ : Measure Phase) [IsProbabilityMeasure μ]
    (p : Phase → Phase → ℝ) (hpm : Measurable (Function.uncurry p)) {P₀ P : ℝ}
    (hP : 0 ≤ P) (hpb : ∀ i j, |p i j| ≤ P₀)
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

set_option maxHeartbeats 640000 in
theorem cut_sub_mix_e1_primitive (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) {N : ℕ} (hN : 2 ≤ N)
    {r h s P G : ℝ} (hr : 0 < r) (hrh : r ≤ h) (hh₁ : h ≤ 1) (hs : s ∈ Icc 0 D.T) (hP : 0 ≤ P) :
    let μ := vlasovMeasure (D.F N) s
    let p := cut_mix_p D h r N s
    let g := midPrimitiveG p
    Measurable (Function.uncurry g) →
    rowNorm μ p ≤ ENNReal.ofReal P →
    (∀ i, ∫ j, ‖g i j‖^2 ∂μ ≤ G^2) →
    cut_nine_primitive μ p P G := by
  intro μ p g hg hrow hgrow
  have hN' : 1 ≤ N := by omega
  let _ : IsProbabilityMeasure μ := D.prob N hN' s (profileTimeInterval_subset hs)
  obtain ⟨hpd,hpm,hgm,P₀,hP₀,hpb,hgb,hgc⟩ := cut_mix_primitive_fixed D hm ha hN hr hrh hh₁ hs hg
  have hGcenter (i : Phase) (a : Pos) : (∫ j, g i j a ∂μ) = 0 := by
    have hi : Integrable (g i) μ :=
      (integrable_const P₀).mono' (hgm.comp (measurable_prodMk_left (x := i))).aestronglyMeasurable
        (ae_of_all _ (hgb i))
    have H := (ContinuousLinearMap.apply ℝ ℝ a).integral_comp_comm hi
    change (∫ j,g i j a ∂μ) = (∫ j,g i j ∂μ) a at H
    have he : (∫ j,g i j ∂μ) = 0 := hgc i
    rw [H,he]
    rfl
  exact ⟨hpd,hpm,hgm,⟨P₀,hP₀,hpb,hgb⟩,hGcenter,cut_sub_mix_pair_square_real μ p hpm hP hpb hrow,hgrow⟩

end RieszChaos.ProofsB
