module
public import RieszChaos.ProofsB.Mid.MidCLMChordEnvelope
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- Full mutual-force kernel, with the single impulse second row.
Only here is the force supremum used in the quantitative coefficient. -/
theorem mid_N8_mutual_full {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g : Phase→Phase→(Pos→L[ℝ] ℝ)) (A U : Phase→Phase→Pos)
    (hgd : ∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))
    (hgm : Measurable (Function.uncurry g))
    (hAm : Measurable (Function.uncurry A)) (hUm : Measurable (Function.uncurry U))
    (hDgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2))
    {N : ℕ} (hN : 0<N) {C M B R Q K : ℝ} (hC : 0≤C) (hM : 0≤M) (hB : 0≤B) (hR : 0≤R) (hQ : 0≤Q) (hK : 0≤K)
    (hDb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤C)
    (hDr : ∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤M^2)
    (hgb : ∀ i j,‖g i j‖≤Q) (hgc : ∀ i,∫ j,g i j ∂μ=0)
    (hAb : ∀ i k,‖A i k‖≤B) (hUb : ∀ i k,‖U i k‖≤K)
    (hAr : ∀ i,∫ k,‖A i k‖^2 ∂μ≤R^2) :
    let V (i j k : Phase) := (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (U i k)
    Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) ∧
    (∀ i j k,|V i j k|≤2*Q*K) ∧ (∀ i k,∫ j,V i j k ∂μ=0) ∧
    (∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))≤(M*R*K/N)^2 := by
  intro V
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let δ (i k : Phase) := (N:ℝ)⁻¹•A i k
  have hδ : Measurable (Function.uncurry δ) := (measurable_const (a:=(N:ℝ)⁻¹)).smul hAm
  obtain ⟨hDm,hD0,hDR,hchord⟩ := mid_clm_chord_envelope (μ:=μ) g δ hgd hgm hδ hDgm hC hM hDb hDr
  have hUrow (i : Phase) : ∫ k,‖U i k‖^2 ∂μ≤K^2 := by
    exact (integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) (integrable_const _) (ae_of_all _ fun k=>pow_le_pow_left₀ (norm_nonneg _) (hUb i k) 2)).trans_eq (by simp)
  have hgrow (i : Phase) : ∫ j,‖g i j‖^2 ∂μ≤Q^2 := by
    exact (integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) (integrable_const _) (ae_of_all _ fun j=>pow_le_pow_left₀ (norm_nonneg _) (hgb i j) 2)).trans_eq (by simp)
  obtain ⟨hm₁,hb₁,hc₁,_⟩ := mid_translated_derivative_full_moment g U δ hgm hUm hδ hQ hK hQ hK hgb hUb hgc hgrow hUrow
  obtain ⟨hm₀,hb₀,hc₀,_⟩ := mid_translated_derivative_full_moment g U (fun _ _=>0) hgm hUm measurable_const hQ hK hQ hK hgb hUb hgc hgrow hUrow
  have heq (i j k : Phase) : V i j k=midTranslatedDerivativeKernel g U δ i j k-midTranslatedDerivativeKernel g U (fun _ _=>0) i j k := by
    simp [V,δ,midTranslatedDerivativeKernel]
  have hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) := by
    simp_rw [heq]
    exact hm₁.sub hm₀
  have hVb (i j k : Phase) : |V i j k|≤2*Q*K := by
    rw [heq]
    have H := abs_sub_le (midTranslatedDerivativeKernel g U δ i j k) 0 (midTranslatedDerivativeKernel g U (fun _ _=>0) i j k)
    rw [sub_zero,zero_sub,abs_neg] at H
    exact H.trans (by linarith [hb₁ i j k,hb₀ i j k])
  have hbounded {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
      (a : Y→ℝ) (ha : Measurable a) (D : ℝ) (hD : ∀ q,|a q|≤D) : Integrable a ρ :=
    (integrable_const D).mono' ha.aestronglyMeasurable (ae_of_all _ fun q=>by simpa [Real.norm_eq_abs] using hD q)
  refine ⟨hVm,hVb,?_,?_⟩
  · intro i k
    simp_rw [heq]
    let map : Phase→Phase×Phase×Phase := fun j=>(i,j,k)
    have hmap : Measurable map := measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have h₁ : Integrable (fun j=>midTranslatedDerivativeKernel g U δ i j k) μ := hbounded _ _ (hm₁.comp hmap) _ (fun j=>hb₁ i j k)
    have h₀ : Integrable (fun j=>midTranslatedDerivativeKernel g U (fun _ _=>0) i j k) μ := hbounded _ _ (hm₀.comp hmap) _ (fun j=>hb₀ i j k)
    rw [integral_sub h₁ h₀,hc₁,hc₀,sub_zero]
  · let D (i j k : Phase) := ∫ l in (0:ℝ)..1,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) (i.2+l•δ i k)‖
    have hsq (i j k : Phase) : V i j k^2≤(2*Q*K)^2 := by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hVb i j k) 2
    have hv (i j k : Phase) : V i j k^2≤((N:ℝ)⁻¹*‖A i k‖*K)^2*D i j k^2 := by
      have H := ((g (i.1,i.2+δ i k) j-g i j).le_opNorm (U i k)).trans
        (mul_le_mul (hchord i j k) (hUb i k) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hD0 i j k).1))
      change |V i j k|≤‖δ i k‖*D i j k*K at H
      have he : ‖δ i k‖=(N:ℝ)⁻¹*‖A i k‖ := by unfold δ; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
      rw [he] at H
      rw [←sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) H 2).trans_eq (by ring)
    have hi : Integrable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2^2) (μ.prod (μ.prod μ)) :=
      hbounded _ _ (hVm.pow_const 2) _ (fun q=>by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq _ _ _)
    rw [integral_prod _ hi]
    have hrow (i k : Phase) : (∫ j,V i j k^2 ∂μ)≤((N:ℝ)⁻¹*‖A i k‖*K)^2*M^2 := by
      have H := integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg (V i _ k))
        ((hbounded μ (fun j=>D i j k^2) ((hDm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).pow_const 2) (C^2)
          (fun j=>by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hD0 i j k).1 (hD0 i j k).2 2)).const_mul (((N:ℝ)⁻¹*‖A i k‖*K)^2))
        (ae_of_all _ fun j=>hv i j k)
      rw [integral_const_mul] at H
      exact H.trans (mul_le_mul_of_nonneg_left (hDR i k) (sq_nonneg _))
    have houter (i : Phase) : (∫ q : Phase×Phase,V i q.1 q.2^2 ∂(μ.prod μ))≤(M*R*K/N)^2 := by
      have hvi : Integrable (fun q : Phase×Phase=>V i q.1 q.2^2) (μ.prod μ) :=
        hbounded _ _ ((hVm.comp (measurable_const.prodMk measurable_id)).pow_const 2) _
          (fun q=>by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq _ _ _)
      rw [integral_prod _ hvi,integral_integral_swap hvi]
      have ha : Integrable (fun k=>‖A i k‖^2) μ :=
        hbounded _ _ ((hAm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2) (B^2)
          (fun k=>by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hAb i k) 2)
      have H := integral_mono hvi.integral_prod_right (ha.const_mul ((M*K/N)^2)) (fun k=>
        (hrow i k).trans_eq (by ring))
      rw [integral_const_mul] at H
      exact H.trans ((mul_le_mul_of_nonneg_left (hAr i) (sq_nonneg _)).trans_eq (by ring))
    exact (integral_mono hi.integral_prod_left (integrable_const ((M*R*K/N)^2)) houter).trans_eq (by simp)
end RieszChaos.ProofsB
