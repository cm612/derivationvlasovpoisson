module
public import ChaosF.Section5.Proofs.VisitWeightFubini
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter
open scoped ENNReal

/-- Abstract visit integral estimate, separating deterministic occupation
and the one-time mark-law mass estimate from Fubini and the scalar budget. -/
theorem visit_weight_abstract {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ r v₀ v ell Cv B : ℝ)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hr : 0 < r) (hrt : r ≤ 2*τ)
    (hv₀ : 0 ≤ v₀) (hv₀v : v₀ ≤ v) (hvτ : v ≤ τ)
    (he0 : 0 ≤ ell) (heL : ell*(v-v₀) ≤ r) (hCv : 0 ≤ Cv) (hB : 0 ≤ B)
    (G W₀ : (Ω×Ω)×ℝ → ℝ) (hGM : Measurable G) (hW₀M : Measurable W₀)
    (hGb : ∀ p, 0 ≤ G p ∧ G p ≤ 2)
    (hWb : ∀ p, 0 ≤ W₀ p ∧ W₀ p ≤ 2)
    (hcomp : ∀ p, G p ≤ ell+W₀ p)
    (hocc : ∀ z z', ∫ u in Icc 0 τ,W₀ ((z,z'),u) ≤ Cv*r)
    (hmean : ∀ z u, ∫ z',G ((z,z'),u) ∂μ ≤ B*r^3) :
    let W := fun z z' => τ*r^2+r⁻¹*∫ u in Icc v₀ v,G ((z,z'),u)
    Measurable (Function.uncurry W) ∧ ∀ z, (∀ z',0 ≤ W z z' ∧ W z z' ≤ 6+Cv+B) ∧
      ∫ z',W z z' ∂μ ≤ (6+Cv+B)*(τ*r^2) := by
  let J := Icc v₀ v
  let J₀ := Icc 0 τ
  let ν := volume.restrict J
  let ν₀ := volume.restrict J₀
  letI : IsFiniteMeasure ν := visit_restrict_finite v₀ v
  letI : IsFiniteMeasure ν₀ := visit_restrict_finite 0 τ
  let W := fun z z' => τ*r^2+r⁻¹*∫ u,G ((z,z'),u) ∂ν
  have hJ : J ⊆ J₀ := Icc_subset_Icc hv₀ hvτ
  have hGI (z z' : Ω) : Integrable (fun u => G ((z,z'),u)) ν :=
    visit_integrable_bounded ν _ (hGM.comp measurable_prodMk_left) 2 (fun u => hGb _)
  have hWI (z z' : Ω) : Integrable (fun u => W₀ ((z,z'),u)) ν₀ :=
    visit_integrable_bounded ν₀ _ (hW₀M.comp measurable_prodMk_left) 2 (fun u => hWb _)
  have hν : ν.real univ = v-v₀ := by
    unfold ν
    rw [Measure.real_def]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hv₀v)]
  have hGupper (z z' : Ω) : ∫ u,G ((z,z'),u) ∂ν ≤ (1+Cv)*r := by
    have hI : Integrable (fun u => W₀ ((z,z'),u)) ν := (hWI z z').mono_measure (Measure.restrict_mono hJ le_rfl)
    calc
      _ ≤ ∫ u,ell+W₀ ((z,z'),u) ∂ν := integral_mono (hGI z z') ((integrable_const _).add hI) (fun u => hcomp _)
      _ = ell*(v-v₀)+∫ u,W₀ ((z,z'),u) ∂ν := by
        rw [integral_add (integrable_const _) hI,integral_const,hν,smul_eq_mul]
        ring
      _ ≤ ell*(v-v₀)+∫ u,W₀ ((z,z'),u) ∂ν₀ :=
        add_le_add_right (setIntegral_mono_set (hWI z z') (Filter.Eventually.of_forall fun u => (hWb _).1)
          (Filter.Eventually.of_forall fun u hu => hJ hu)) _
      _ ≤ _ := by linarith [heL,hocc z z']
  have hWmeas : Measurable (Function.uncurry W) := by
    exact measurable_const.add (measurable_const.mul (hGM.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable)
  change Measurable (Function.uncurry W) ∧ _
  refine ⟨hWmeas,?_⟩
  intro z
  refine ⟨?_,?_⟩
  · intro z'
    have hnon : 0 ≤ ∫ u,G ((z,z'),u) ∂ν := integral_nonneg fun u => (hGb _).1
    constructor
    · exact add_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hr.le) hnon)
    · have hh : r⁻¹*((1+Cv)*r)=1+Cv := by field_simp
      have hmul := mul_le_mul_of_nonneg_left (hGupper z z') (inv_nonneg.mpr hr.le)
      rw [hh] at hmul
      have hr2 : r ≤ 2 := by linarith
      have hr4 : r^2 ≤ 4 := by nlinarith
      have hτ4 : τ*r^2 ≤ 4 := by nlinarith [mul_le_mul_of_nonneg_right hτ1 (sq_nonneg r)]
      dsimp [W]
      linarith
  · have hgm : Measurable (Function.uncurry (fun z' : Ω => fun u => G ((z,z'),u))) :=
      hGM.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    obtain ⟨hInt,hav⟩ := visit_fubini_mean μ v₀ v hv₀v (fun z' u=>G ((z,z'),u)) hgm
      (fun z' u=>hGb _) (B*r^3) (hmean z)
    change (∫ z',τ*r^2+r⁻¹*(∫ u,G ((z,z'),u) ∂ν) ∂μ) ≤ (6+Cv+B)*(τ*r^2)
    rw [integral_add (integrable_const _) (hInt.const_mul _),integral_const,Measure.real_def,
      measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul]
    have hstep : (v-v₀)*(B*r^3) ≤ τ*(B*r^3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hh := mul_le_mul_of_nonneg_left (hav.trans hstep) (inv_nonneg.mpr hr.le)
    have hcancel : r⁻¹*(τ*(B*r^3)) = B*(τ*r^2) := by field_simp
    rw [hcancel] at hh
    nlinarith [mul_nonneg (show 0 ≤ 5+Cv by linarith) (mul_nonneg hτ (sq_nonneg r))]

end ChaosF.Proofs
