module

public import RieszChaos.ProofsB.Mid.MidProjectionNorm
public import RieszChaos.Setting.Measures
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- V(i,j,k)=g(i+δ(i,k),j)⋅U(i,k), with translation allowed to depend
on both i and k and no independence assumption between them. -/
noncomputable def midTranslatedDerivativeKernel (g : Phase→Phase→(Pos→L[ℝ] ℝ)) (U : Phase→Phase→Pos) (δ : Phase→Phase→Pos)
    (i j k : Phase) : ℝ := g (i.1,i.2+δ i k) j (U i k)

/-- N4 full-kernel row: integrate j first, retaining exact centering
and the norm bound G²R². Applicable to R=C₂/L and either U or A/L. -/
theorem mid_translated_derivative_full_moment {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g : Phase→Phase→(Pos→L[ℝ] ℝ)) (U : Phase→Phase→Pos) (δ : Phase→Phase→Pos)
    (hgm : Measurable (Function.uncurry g)) (hUm : Measurable (Function.uncurry U))
    (hδ : Measurable (Function.uncurry δ))
    {G R Bg BU : ℝ} (hG : 0≤G) (hR : 0≤R) (hBg : 0≤Bg) (hBU : 0≤BU)
    (hgB : ∀ i j,‖g i j‖≤Bg) (hUB : ∀ i k,‖U i k‖≤BU)
    (hgc : ∀ i,∫ j,g i j ∂μ=0)
    (hg : ∀ i,∫ j,‖g i j‖^2 ∂μ≤G^2)
    (hU : ∀ i,∫ k,‖U i k‖^2 ∂μ≤R^2) :
    let V := midTranslatedDerivativeKernel g U δ
    Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) ∧
    (∀ i j k,|V i j k|≤Bg*BU) ∧
    (∀ i k,∫ j,V i j k ∂μ=0) ∧
    (∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))≤(G*R)^2 := by
  intro V
  have hshift : Measurable (fun q : Phase×Phase×Phase=>
      (q.1.1,q.1.2+δ q.1 q.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add (hδ.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hg' : Measurable (fun q : Phase×Phase×Phase=>g (q.1.1,q.1.2+δ q.1 q.2.2) q.2.1) :=
    hgm.comp (hshift.prodMk measurable_snd.fst)
  have hU' : Measurable (fun q : Phase×Phase×Phase=>U q.1 q.2.2) :=
    hUm.comp (measurable_fst.prodMk measurable_snd.snd)
  have hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hg'.prodMk hU')
  have hVb (i j k : Phase) : |V i j k|≤Bg*BU :=
    by rw [←Real.norm_eq_abs]; exact ((g (i.1,i.2+δ i k) j).le_opNorm (U i k)).trans (mul_le_mul (hgB _ j) (hUB i k) (norm_nonneg _) hBg)
  have hbounded {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
      (a : Y→ℝ) (ha : Measurable a) (D : ℝ) (hD : ∀ q,|a q|≤D) : Integrable a ρ :=
    (integrable_const D).mono' ha.aestronglyMeasurable (ae_of_all _ fun q=>by simpa [Real.norm_eq_abs] using hD q)
  refine ⟨hVm,hVb,?_,?_⟩
  · intro i k
    let z := (i.1,i.2+δ i k)
    have hgz : Integrable (fun j=>g z j) μ :=
      (integrable_const Bg).mono' (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ (fun j=>hgB z j))
    change (∫ j,g z j (U i k) ∂μ)=0
    have H := (ContinuousLinearMap.apply ℝ ℝ (U i k)).integral_comp_comm hgz
    change (∫ j,g z j (U i k) ∂μ)=(∫ j,g z j ∂μ) (U i k) at H
    rw [hgc] at H
    simpa using H
  · have hsq (i j k : Phase) : (V i j k)^2≤(Bg*BU)^2 := by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hVb i j k) 2
    have hi : Integrable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2^2) (μ.prod (μ.prod μ)) :=
      hbounded _ _ (hVm.pow_const 2) _ (fun q=>by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq _ _ _)
    rw [integral_prod _ hi]
    have hrow (i k : Phase) : (∫ j,V i j k^2 ∂μ)≤G^2*‖U i k‖^2 := by
      let z : Phase := (i.1,i.2+δ i k)
      have hgz : Integrable (fun j=>‖g z j‖^2) μ :=
        hbounded _ _ ((hgm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2) (Bg^2)
          (fun j=>by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hgB z j) 2)
      have hVij : Integrable (fun j=>V i j k^2) μ :=
        hbounded _ _ ((hVm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).pow_const 2) _ (fun j=>by
          rw [abs_of_nonneg (sq_nonneg _)]; exact hsq i j k)
      have H := integral_mono hVij (hgz.const_mul (‖U i k‖^2)) (fun j=>by
        rw [←sq_abs]
        have hh : |V i j k|≤‖g z j‖*‖U i k‖ := by
          rw [←Real.norm_eq_abs]
          exact (g z j).le_opNorm (U i k)
        exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq (by ring))
      rw [integral_const_mul] at H
      exact H.trans ((mul_le_mul_of_nonneg_left (hg z) (sq_nonneg _)).trans_eq (mul_comm _ _))
    have houter (i : Phase) : (∫ q : Phase×Phase,V i q.1 q.2^2 ∂(μ.prod μ))≤(G*R)^2 := by
      have hv : Integrable (fun q : Phase×Phase=>V i q.1 q.2^2) (μ.prod μ) :=
        hbounded _ _ ((hVm.comp (measurable_const.prodMk measurable_id)).pow_const 2) _
          (fun q=>by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq _ _ _)
      rw [integral_prod _ hv,integral_integral_swap hv]
      have hu : Integrable (fun k=>‖U i k‖^2) μ :=
        hbounded _ _ ((hUm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2) (BU^2)
          (fun k=>by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hUB i k) 2)
      have H := integral_mono hv.integral_prod_right (hu.const_mul (G^2)) (hrow i)
      rw [integral_const_mul] at H
      exact H.trans ((mul_le_mul_of_nonneg_left (hU i) (sq_nonneg _)).trans_eq (by ring))
    exact (integral_mono hi.integral_prod_left (integrable_const ((G*R)^2)) houter).trans_eq (by simp)

end RieszChaos.ProofsB
