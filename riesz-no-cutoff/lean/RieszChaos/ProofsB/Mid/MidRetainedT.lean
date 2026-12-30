module

public import RieszChaos.ProofsB.Mid.MidRetainedRow
public import RieszChaos.ProofsB.Mid.MidN4Assembly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- Exact unshifted retained g·R kernel. -/
noncomputable def midTKernel (g : Phase → Phase → (Pos →L[ℝ] ℝ)) (R : Phase → Phase → Pos)
    (i j k : Phase) : ℝ := g i j (R i k)

/-- The N9 retained term is centered in both j and k. Its full
kernel uses the g and R second rows. Only the i projection needs
the velocity integration-by-parts estimate, supplied explicitly. -/
theorem mid_T_norm_of_rows {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N)
    (g : Phase → Phase → (Pos →L[ℝ] ℝ)) (R : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hRm : Measurable (Function.uncurry R))
    {Bg BR G κ P : ℝ} (hBg : 0 ≤ Bg) (hBR : 0 ≤ BR) (hG : 0 ≤ G) (hκ : 0 ≤ κ) (hP : 0 ≤ P)
    (hgb : ∀ i j,‖g i j‖ ≤ Bg) (hRb : ∀ i k,‖R i k‖ ≤ BR)
    (hgc : ∀ i a,∫ j,g i j a ∂μ=0) (hRc : ∀ i,∫ k,R i k ∂μ=0)
    (hg : ∀ i,∫ j,‖g i j‖^2 ∂μ ≤ G^2) (hR : ∀ i,∫ k,‖R i k‖^2 ∂μ ≤ κ^2)
    (hi : ∫ q : Phase×Phase,midProjI μ (midTKernel g R) q.1 q.2^2 ∂(μ.prod μ) ≤ P^2) :
    ∫ Z : Fin N→Phase,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midTKernel g R (Z i) (Z j) (Z k)))^2
      ∂(Measure.pi fun _ : Fin N=>μ) ≤ 240*(P+G*κ/Real.sqrt (N:ℝ))^2 := by
  let V := midTKernel g R
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hVmeas : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) := by
    have hm : Continuous (fun p : (Pos →L[ℝ] ℝ)×Pos=>p.1 p.2) := continuous_fst.clm_apply continuous_snd
    exact hm.measurable.comp ((hgm.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hRm.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hVb (i j k : Phase) : |V i j k| ≤ Bg*BR := by
    rw [←Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hgb i j) (hRb i k) (norm_nonneg _) hBg)
  have hVj (i k : Phase) : ∫ j,V i j k ∂μ=0 := hgc i (R i k)
  have hVk (i j : Phase) : ∫ k,V i j k ∂μ=0 := by
    have hRI : Integrable (fun k=>R i k) μ :=
      (integrable_const BR).mono' (hRm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hRb i))
    change (∫ k,g i j (R i k) ∂μ)=0
    rw [(g i j).integral_comp_comm hRI,hRc,map_zero]
  have hk (i j : Phase) : midProjK μ V i j=0 := hVk i j
  have hj (j : Phase) : midProjIK μ V j=0 := by unfold midProjIK; simp_rw [hk]; simp
  have hbounded {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
      (F : Y→ℝ) (hm : Measurable F) (B : ℝ) (hb : ∀ y,|F y| ≤ B) : Integrable F ρ :=
    (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun y=>by simpa [Real.norm_eq_abs] using hb y)
  have hsq (i j k : Phase) : V i j k^2 ≤ (Bg*BR)^2 := by
    rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hVb i j k) 2
  have hI : Integrable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2^2) (μ.prod (μ.prod μ)) :=
    hbounded _ _ (hVmeas.pow_const 2) ((Bg*BR)^2) (fun q=>by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq _ _ _)
  have hrow (i k : Phase) : (∫ j,V i j k^2 ∂μ) ≤ G^2*‖R i k‖^2 := by
    have hgI : Integrable (fun j=>‖g i j‖^2) μ :=
      hbounded _ _ ((hgm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2) (Bg^2)
        (fun j=>by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hgb i j) 2)
    have hVI : Integrable (fun j=>V i j k^2) μ :=
      hbounded _ _ ((hVmeas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).pow_const 2) _
        (fun j=>by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq i j k)
    have H := integral_mono hVI (hgI.const_mul (‖R i k‖^2)) (fun j=>by
      rw [←sq_abs,←Real.norm_eq_abs]
      exact (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm (g i j) (R i k)) 2).trans_eq (by ring))
    rw [integral_const_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (hg i) (sq_nonneg _)).trans_eq (mul_comm _ _))
  have houter (i : Phase) : (∫ q : Phase×Phase,V i q.1 q.2^2 ∂(μ.prod μ)) ≤ (G*κ)^2 := by
    have hVI : Integrable (fun q : Phase×Phase=>V i q.1 q.2^2) (μ.prod μ) :=
      hbounded _ _ ((hVmeas.comp (measurable_const.prodMk measurable_id)).pow_const 2) _
        (fun q=>by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq i q.1 q.2)
    rw [integral_prod _ hVI,integral_integral_swap hVI]
    have hRI : Integrable (fun k=>‖R i k‖^2) μ :=
      hbounded _ _ ((hRm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2) (BR^2)
        (fun k=>by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hRb i k) 2)
    have H := integral_mono hVI.integral_prod_right (hRI.const_mul (G^2)) (hrow i)
    rw [integral_const_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (hR i) (sq_nonneg _)).trans_eq (by ring))
  have hfull : (∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ))) ≤ (G*κ)^2 := by
    rw [integral_prod _ hI]
    exact (integral_mono hI.integral_prod_left (integrable_const _) houter).trans_eq (by simp)
  have H := mid_projection_raw_moment (μ:=μ) hN hVmeas (by positivity) hVb hVj
  simp only [hk,hj,zero_pow (by norm_num : 2≠0),integral_zero,mul_zero,add_zero] at H
  refine H.trans ?_
  have Hfull := mul_le_mul_of_nonneg_left hfull (inv_nonneg.mpr hn.le)
  refine (mul_le_mul_of_nonneg_left (add_le_add Hfull hi) (by norm_num : (0:ℝ) ≤ 240)).trans ?_
  have he : (N:ℝ)⁻¹*(G*κ)^2=(G*κ/Real.sqrt (N:ℝ))^2 := by
    field_simp
    rw [Real.sq_sqrt hn.le]
    ring
  rw [he]
  have hq : 0 ≤ G*κ/Real.sqrt (N:ℝ) := by positivity
  nlinarith only [mul_nonneg hP hq]

end RieszChaos.ProofsB
