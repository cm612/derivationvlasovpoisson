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
theorem cut_mix_shifted_projection {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (g : Phase → Phase → (Pos →L[ℝ] ℝ)) (A U : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hAm : Measurable (Function.uncurry A)) (hUm : Measurable (Function.uncurry U))
    (hgd : ∀ x : Pos, ∀ j : Phase, ContDiff ℝ 1 (fun v : Pos => g (x,v) j))
    (hDgm : Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => g (q.1.1,v) q.2) q.1.2))
    {Q B E R G I M₂ M₁ : ℝ}
    (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hE : 0 ≤ E) (hR : 0 ≤ R) (hG : 0 ≤ G) (hI : 0 ≤ I)
    (hM₂ : 0 ≤ M₂) (hM₁ : 0 ≤ M₁)
    (hgb : ∀ i j, ‖g i j‖ ≤ B) (hAb : ∀ i k, ‖A i k‖ ≤ B) (hUb : ∀ i k, ‖U i k‖ ≤ B)
    (hDb : ∀ i j : Phase, ‖fderiv ℝ (fun v : Pos => g (i.1,v) j) i.2‖ ≤ Q)
    (hg2 : ∀ i, (∫ j, ‖g i j‖^2 ∂μ) ≤ G^2)
    (hD2 : ∀ i : Phase, (∫ j, ‖fderiv ℝ (fun v : Pos => g (i.1,v) j) i.2‖^2 ∂μ) ≤ M₂^2)
    (hD1 : ∀ j : Phase, (∫⁻ i, ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => g (i.1,v) j) i.2‖ ∂μ) ≤
      ENNReal.ofReal M₁)
    (hgc : ∀ i, (∫ j,g i j ∂μ) = 0) (hUc : ∀ i, (∫ k,U i k ∂μ) = 0)
    (hAi : ∀ k, (∫ i,‖A i k‖^2 ∂μ) ≤ R)
    (hAk : ∀ i, (∫ k,‖A i k‖^2 ∂μ) ≤ R)
    (hUi : ∀ k, (∫ i,‖U i k‖^2 ∂μ) ≤ R)
    (hUk : ∀ i, (∫ k,‖U i k‖^2 ∂μ) ≤ R)
    (hi : (∫ q : Phase × Phase,midProjI μ (fun i j k => g i j (U i k)) q.1 q.2^2 ∂(μ.prod μ)) ≤ I^2)
    (M : Phase × Phase → ℝ) (hMm : Measurable M) (hM0 : ∀ q,0 ≤ M q)
    (hMrow : ∀ i, (∫⁻ k,ENNReal.ofReal (M (i,k)^2) ∂μ) ≤ ENNReal.ofReal R)
    (hshift : ∀ l ∈ Icc (0:ℝ) 1,
      let σ (q : Phase × Phase) := (l/(N:ℝ)) • A q.1 q.2
      let ψ (q : Phase × Phase) := ((q.1.1,q.1.2+σ q),(q.2.1,q.2.2+σ q))
      (∀ H : Phase × Phase → ℝ≥0∞, Measurable H →
        (∫⁻ q,H (ψ q) ∂(μ.prod μ)) ≤ ENNReal.ofReal E*(∫⁻ q,H q ∂(μ.prod μ))) ∧
        (∀ q : Phase × Phase, ‖A q.1 q.2‖ ≤ M (ψ q) ∧ ‖U q.1 q.2‖ ≤ M (ψ q))) :
    ∀ l ∈ Icc (0:ℝ) 1,
    let V (i j k : Phase) := g (i.1,i.2+(l/(N:ℝ))•A i k) j (U i k)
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
  have hmixed (F H : Phase → Pos) (hF : Measurable F) (hH : Measurable H)
      (hFb : ∀ x,‖F x‖≤B) (hHb : ∀ x,‖H x‖≤B)
      (hFR : (∫ x,‖F x‖^2 ∂μ)≤R) (hHR : (∫ x,‖H x‖^2 ∂μ)≤R) :
      (∫ x,l*‖F x‖*‖H x‖ ∂μ)≤R := by
    have hI (f : Phase→ℝ) (hm : Measurable f) (hb : ∀ x,‖f x‖≤B^2) : Integrable f μ :=
      (integrable_const (B^2)).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
    have hF2 := hI (fun x=>‖F x‖^2) (hF.norm.pow_const 2) (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; gcongr; exact hFb x)
    have hH2 := hI (fun x=>‖H x‖^2) (hH.norm.pow_const 2) (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; gcongr; exact hHb x)
    have hP := hI (fun x=>l*‖F x‖*‖H x‖) ((measurable_const.mul hF.norm).mul hH.norm) (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [hl.1])]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hl.2) (norm_nonneg _)).trans
        (by rw [pow_two]; exact mul_le_mul (hFb x) (hHb x) (norm_nonneg _) hB))
    have hle (x : Phase) : l*‖F x‖*‖H x‖≤(‖F x‖^2+‖H x‖^2)/2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg (F x)) hl.2) (norm_nonneg (H x))
      nlinarith [sq_nonneg (‖F x‖-‖H x‖)]
    have HH := integral_mono hP ((hF2.add hH2).div_const 2) hle
    rw [integral_div] at HH
    have he := integral_add hF2 hH2
    change (∫ x,‖F x‖^2+‖H x‖^2 ∂μ)=(∫ x,‖F x‖^2 ∂μ)+∫ x,‖H x‖^2 ∂μ at he
    change (∫ x,l*‖F x‖*‖H x‖ ∂μ)≤(∫ x,‖F x‖^2+‖H x‖^2 ∂μ)/2 at HH
    rw [he] at HH
    linarith
  have hAI (k : Phase) : (∫ i,‖A' i k‖*‖U i k‖ ∂μ) ≤ R := by
    have he (i : Phase) : ‖A' i k‖*‖U i k‖ = l*‖A i k‖*‖U i k‖ := by
      unfold A'
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl.1]
    simp_rw [he]
    exact hmixed (fun i=>A i k) (fun i=>U i k)
      (hAm.comp (measurable_id.prodMk measurable_const)) (hUm.comp (measurable_id.prodMk measurable_const))
      (fun i=>hAb i k) (fun i=>hUb i k) (hAi k) (hUi k)
  have hAK (i : Phase) : (∫ k,‖A' i k‖*‖U i k‖ ∂μ) ≤ R := by
    have he (k : Phase) : ‖A' i k‖*‖U i k‖ = l*‖A i k‖*‖U i k‖ := by
      unfold A'
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl.1]
    simp_rw [he]
    exact hmixed (A i) (U i) (hAm.comp (measurable_const.prodMk measurable_id))
      (hUm.comp (measurable_const.prodMk measurable_id)) (hAb i) (hUb i) (hAk i) (hUk i)
  have he (t : ℝ) (i k : Phase) : (t/(N:ℝ))•A' i k = ((t*l)/(N:ℝ))•A i k := by
    unfold A'
    rw [smul_smul]
    congr 1
    ring
  have hscale (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t*l ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ht.1 hl.1,(mul_le_of_le_one_right ht.1 hl.2).trans ht.2⟩
  have Hs := mid_shifted_difference_single_of_rows (μ := μ) g A' U hgd hgm hA'm hUm hDgm
    hN hQ hM₂ hB hR hDb hD2 hA'b hUb hAI hAK
  have Hd := mid_shifted_difference_double_of_majorant (μ := μ) g A' U hgd hgm hA'm hUm hDgm
    hN hQ hB hE hR hM₁ hgb hUb hDb hD1 M hMm hM0 hMrow
    (by intro t ht H hH; simp_rw [he]; exact (hshift (t*l) (hscale t ht)).1 H hH)
    (by
      intro t ht q
      simp_rw [he]
      have h := (hshift (t*l) (hscale t ht)).2 q
      exact (mul_le_mul
        ((show ‖A' q.1 q.2‖ ≤ ‖A q.1 q.2‖ by
          unfold A'
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hl.2).trans h.1)
        h.2 (norm_nonneg _) ((norm_nonneg _).trans h.1)).trans_eq (by ring))
  let δ (i k : Phase) := (l/(N:ℝ)) • A i k
  have hδ : Measurable (Function.uncurry δ) := (measurable_const (a := l/(N:ℝ))).smul hAm
  have hAk' (i : Phase) : (∫ k,‖U i k‖^2 ∂μ) ≤ (Real.sqrt R)^2 := by rw [Real.sq_sqrt hR]; exact hUk i
  obtain ⟨hVm,hVb,hVc,hV2⟩ := mid_translated_derivative_full_moment (μ := μ)
    g U δ hgm hUm hδ hG (Real.sqrt_nonneg _) hB hB hgb hUb hgc hg2 hAk'
  let V₀ (i j k : Phase) := g i j (U i k)
  obtain ⟨hVm₀,hVb₀,_,_⟩ := mid_translated_derivative_full_moment (μ := μ)
    g U (fun _ _ => 0) hgm hUm measurable_const hG (Real.sqrt_nonneg _) hB hB hgb hUb hgc hg2 hAk'
  have hzero : midTranslatedDerivativeKernel g U (fun _ _ => 0) = V₀ := by
    funext i j k
    simp [V₀,midTranslatedDerivativeKernel]
  rw [hzero] at hVm₀ hVb₀
  have hkc (i j : Phase) : midProjK μ V₀ i j = 0 := by
    have hAi' : Integrable (U i) μ := (integrable_const B).mono'
      (hUm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hUb i))
    change (∫ k,g i j (U i k) ∂μ) = 0
    rw [(g i j).integral_comp_comm hAi', hUc, map_zero]
  have he' (i k : Phase) : (N:ℝ)⁻¹•A' i k = (l/(N:ℝ))•A i k := by
    unfold A'
    rw [smul_smul,div_eq_mul_inv,mul_comm]
  simp_rw [he'] at Hs Hd
  have hdiff : (fun i j k => V i j k - V₀ i j k) =
      fun i j k => (g (i.1,i.2+(l/(N:ℝ))•A i k) j - g i j) (U i k) := by
    funext i j k
    simp [V,V₀]
  exact mid_N4_projection_assembly (μ := μ) hN V V₀ hVm hVm₀ (by positivity)
    (by positivity) hI (by positivity) (by positivity) hVb hVb₀ hVc hkc hV2 hi
    (by rw [hdiff]; exact Hs.1) (by rw [hdiff]; exact Hs.2) (by rw [hdiff]; exact Hd)

end RieszChaos.ProofsB
