module

public import RieszChaos.ProofsB.Mid.MidN4ProjectionAssembly
public import RieszChaos.ProofsB.Mid.MidTranslatedDerivativeFull
public import RieszChaos.ProofsB.Mid.MidShiftedDifferenceSingle
public import RieszChaos.ProofsB.Mid.MidShiftedDifferenceDouble

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 650000 in
theorem cut_mix_Z_projection {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (g : Phase → Phase → (Pos →L[ℝ] ℝ)) (A : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hAm : Measurable (Function.uncurry A))
    (hgd : ∀ x : Pos, ∀ j : Phase, ContDiff ℝ 1 (fun v : Pos => g (x,v) j))
    (hDgm : Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => g (q.1.1,v) q.2) q.1.2))
    {Q B E R G I M₂ M₁ : ℝ}
    (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hE : 0 ≤ E) (hR : 0 ≤ R) (hG : 0 ≤ G) (hI : 0 ≤ I)
    (hM₂ : 0 ≤ M₂) (hM₁ : 0 ≤ M₁)
    (hgb : ∀ i j, ‖g i j‖ ≤ B) (hAb : ∀ i k, ‖A i k‖ ≤ B)
    (hDb : ∀ i j : Phase, ‖fderiv ℝ (fun v : Pos => g (i.1,v) j) i.2‖ ≤ Q)
    (hg2 : ∀ i, (∫ j, ‖g i j‖^2 ∂μ) ≤ G^2)
    (hD2 : ∀ i : Phase, (∫ j, ‖fderiv ℝ (fun v : Pos => g (i.1,v) j) i.2‖^2 ∂μ) ≤ M₂^2)
    (hD1 : ∀ j : Phase, (∫⁻ i, ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => g (i.1,v) j) i.2‖ ∂μ) ≤
      ENNReal.ofReal M₁)
    (hgc : ∀ i, (∫ j,g i j ∂μ) = 0) (hAc : ∀ i, (∫ k,A i k ∂μ) = 0)
    (hAi : ∀ k, (∫ i,‖A i k‖^2 ∂μ) ≤ R)
    (hAk : ∀ i, (∫ k,‖A i k‖^2 ∂μ) ≤ R)
    (hi : (∫ q : Phase × Phase,midProjI μ (fun i j k => g i j (A i k)) q.1 q.2^2 ∂(μ.prod μ)) ≤ I^2)
    (M : Phase × Phase → ℝ) (hMm : Measurable M) (hM0 : ∀ q,0 ≤ M q)
    (hMrow : ∀ i, (∫⁻ k,ENNReal.ofReal (M (i,k)^2) ∂μ) ≤ ENNReal.ofReal R)
    (hshift : ∀ l ∈ Icc (0:ℝ) 1,
      let σ (q : Phase × Phase) := (l/(N:ℝ)) • A q.1 q.2
      let ψ (q : Phase × Phase) := ((q.1.1,q.1.2+σ q),(q.2.1,q.2.2+σ q))
      (∀ H : Phase × Phase → ℝ≥0∞, Measurable H →
        (∫⁻ q,H (ψ q) ∂(μ.prod μ)) ≤ ENNReal.ofReal E*(∫⁻ q,H q ∂(μ.prod μ))) ∧
        (∀ q : Phase × Phase, ‖A q.1 q.2‖ ≤ M (ψ q))) :
    ∀ l ∈ Icc (0:ℝ) 1,
    let V (i j k : Phase) := g (i.1,i.2+(l/(N:ℝ))•A i k) j (A i k)
    (∫ X : Config N, (((N:ℝ)^2)⁻¹ * midTripleSum (fun i j k => V (X i) (X j) (X k)))^2
      ∂(Measure.pi fun _ : Fin N => μ)) ≤
      720*(G*Real.sqrt R/Real.sqrt N+I+R*M₂/N+Real.sqrt N*(E*R*M₁/N))^2 := by
  intro l hl V
  let A' (i k : Phase) := l • A i k
  have hA'm : Measurable (Function.uncurry A') := (measurable_const (a := l)).smul hAm
  have hA'b (i k : Phase) : ‖A' i k‖ ≤ B := by
    unfold A'
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl.2).trans (hAb i k)
  have hAI (k : Phase) : (∫ i,‖A' i k‖*‖A i k‖ ∂μ) ≤ R := by
    have he (i : Phase) : ‖A' i k‖*‖A i k‖ = l*‖A i k‖^2 := by
      unfold A'
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl.1]
      ring
    simp_rw [he,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hAi k) hl.1).trans (mul_le_of_le_one_left hR hl.2)
  have hAK (i : Phase) : (∫ k,‖A' i k‖*‖A i k‖ ∂μ) ≤ R := by
    have he (k : Phase) : ‖A' i k‖*‖A i k‖ = l*‖A i k‖^2 := by
      unfold A'
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl.1]
      ring
    simp_rw [he,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hAk i) hl.1).trans (mul_le_of_le_one_left hR hl.2)
  have he (t : ℝ) (i k : Phase) : (t/(N:ℝ))•A' i k = ((t*l)/(N:ℝ))•A i k := by
    unfold A'
    rw [smul_smul]
    congr 1
    ring
  have hscale (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t*l ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ht.1 hl.1,(mul_le_of_le_one_right ht.1 hl.2).trans ht.2⟩
  have Hs := mid_shifted_difference_single_of_rows (μ := μ) g A' A hgd hgm hA'm hAm hDgm
    hN hQ hM₂ hB hR hDb hD2 hA'b hAb hAI hAK
  have Hd := mid_shifted_difference_double_of_majorant (μ := μ) g A' A hgd hgm hA'm hAm hDgm
    hN hQ hB hE hR hM₁ hgb hAb hDb hD1 M hMm hM0 hMrow
    (by intro t ht H hH; simp_rw [he]; exact (hshift (t*l) (hscale t ht)).1 H hH)
    (by
      intro t ht q
      simp_rw [he]
      have h := (hshift (t*l) (hscale t ht)).2 q
      exact (mul_le_mul
        ((show ‖A' q.1 q.2‖ ≤ ‖A q.1 q.2‖ by
          unfold A'
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hl.2).trans h)
        h (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by ring))
  let δ (i k : Phase) := (l/(N:ℝ)) • A i k
  have hδ : Measurable (Function.uncurry δ) := (measurable_const (a := l/(N:ℝ))).smul hAm
  have hAk' (i : Phase) : (∫ k,‖A i k‖^2 ∂μ) ≤ (Real.sqrt R)^2 := by rw [Real.sq_sqrt hR]; exact hAk i
  obtain ⟨hVm,hVb,hVc,hV2⟩ := mid_translated_derivative_full_moment (μ := μ)
    g A δ hgm hAm hδ hG (Real.sqrt_nonneg _) hB hB hgb hAb hgc hg2 hAk'
  let V₀ (i j k : Phase) := g i j (A i k)
  obtain ⟨hVm₀,hVb₀,_,_⟩ := mid_translated_derivative_full_moment (μ := μ)
    g A (fun _ _ => 0) hgm hAm measurable_const hG (Real.sqrt_nonneg _) hB hB hgb hAb hgc hg2 hAk'
  have hzero : midTranslatedDerivativeKernel g A (fun _ _ => 0) = V₀ := by
    funext i j k
    simp [V₀,midTranslatedDerivativeKernel]
  rw [hzero] at hVm₀ hVb₀
  have hkc (i j : Phase) : midProjK μ V₀ i j = 0 := by
    have hAi' : Integrable (A i) μ := (integrable_const B).mono'
      (hAm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hAb i))
    change (∫ k,g i j (A i k) ∂μ) = 0
    rw [(g i j).integral_comp_comm hAi', hAc, map_zero]
  have he' (i k : Phase) : (N:ℝ)⁻¹•A' i k = (l/(N:ℝ))•A i k := by
    unfold A'
    rw [smul_smul,div_eq_mul_inv,mul_comm]
  simp_rw [he'] at Hs Hd
  have hdiff : (fun i j k => V i j k - V₀ i j k) =
      fun i j k => (g (i.1,i.2+(l/(N:ℝ))•A i k) j - g i j) (A i k) := by
    funext i j k
    simp [V,V₀]
  exact mid_N4_projection_assembly (μ := μ) hN V V₀ hVm hVm₀ (by positivity)
    (by positivity) hI (by positivity) (by positivity) hVb hVb₀ hVc hkc hV2 hi
    (by rw [hdiff]; exact Hs.1) (by rw [hdiff]; exact Hs.2) (by rw [hdiff]; exact Hd)

end RieszChaos.ProofsB
