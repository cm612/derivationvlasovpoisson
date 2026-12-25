module

public import ChaosF.Final.Proofs.FluxHesA
public import RepulsiveChaos.Restart.Shell.Taylor.FlowLip

/-! # Part F, flux correction (F5, step A, helpers): flow and derivative bounds for `l = log f`.

Along the reference flow `s ↦ (s, φ s 0 z)`: `a_z(s) = l'(0,(0,e))`, `g_z(s) = l'(0,(e,0))`; `flh_a_hasDeriv`, `flh_g_hasDeriv` give
`a' = -g`, `g' = <score, DE e>`; `flh_g0_lip` bounds `g_z(0) - g_{z'}(0)` by `K ‖e‖ ‖z - z'‖` (mean value on `H(s) = (T-s) g(s) - a(s)`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology

/-- The constant `K = (2 C Λ + T² · 2 C² Λ) / T`, `Λ = exp((1 + C) T)`. -/
noncomputable def flhK (T C : ℝ) : ℝ :=
  (2 * C * Real.exp ((1 + C) * T) + T ^ 2 * (2 * C ^ 2 * Real.exp ((1 + C) * T))) / T

theorem flh_bounds {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    (∀ z : Phase, ‖score f t z‖ ≤ C) ∧ (∀ z : Phase, ‖fderiv ℝ (score f t) z‖ ≤ C) ∧
      (∀ x : Pos, ‖fderiv ℝ (E f t) x‖ ≤ C) ∧ (∀ x : Pos, ‖fderiv ℝ (fderiv ℝ (E f t)) x‖ ≤ C) := by
  refine ⟨fun z => ?_, fun z => ?_, fun x => ?_, fun x => ?_⟩
  · have h := hf.field_score_derivatives t ht z 0 (Nat.zero_le _)
    simp only [norm_iteratedFDeriv_zero] at h
    linarith [norm_nonneg (E f t z.1)]
  · have h := hf.field_score_derivatives t ht z 1 (by norm_num)
    simp only [norm_iteratedFDeriv_one] at h
    linarith [norm_nonneg (fderiv ℝ (E f t) z.1), norm_nonneg (fderiv ℝ (score f t) z)]
  · have h : ‖fderiv ℝ (E f t) x‖ + ‖fderiv ℝ (score f t) (x, 0)‖ ≤ C := by
      have := hf.field_score_derivatives t ht (x, 0) 1 (by norm_num)
      simpa only [norm_iteratedFDeriv_one] using this
    linarith [norm_nonneg (fderiv ℝ (score f t) (x, 0))]
  · have e2 : ‖fderiv ℝ (fderiv ℝ (E f t)) x‖ = ‖iteratedFDeriv ℝ 2 (E f t) x‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rw [e2]
    have h : ‖iteratedFDeriv ℝ 2 (E f t) x‖ + ‖iteratedFDeriv ℝ 2 (score f t) (x, 0)‖ ≤ C := by
      simpa only using hf.field_score_derivatives t ht (x, 0) 2 (by norm_num)
    linarith [norm_nonneg (iteratedFDeriv ℝ 2 (score f t) (x, 0))]

theorem flh_score_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z z' : Phase) : ‖score f t z - score f t z'‖ ≤ C * ‖z - z'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => RepulsiveChaos.shell_score_differentiable hf.toRepulsive ht y)
    (fun y _ => (flh_bounds hf ht).2.1 y) convex_univ (mem_univ _) (mem_univ _)

theorem flh_E_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x x' : Pos) :
    ‖fderiv ℝ (E f t) x - fderiv ℝ (E f t) x'‖ ≤ C * ‖x - x'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ (E f t))
    (fun y _ => (((RepulsiveChaos.field_contDiff_two hf.toRepulsive ht).fderiv_right (m := 1)
      (by norm_num)).differentiable (by norm_num)) y)
    (fun y _ => (flh_bounds hf ht).2.2.2 y) convex_univ (mem_univ _) (mem_univ _)

theorem flh_flow_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ Icc 0 T) (z z' : Phase) :
    ‖φ s 0 z - φ s 0 z'‖ ≤ Real.exp ((1 + C) * T) * ‖z - z'‖ := by
  have h0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hcov : Icc (0:ℝ) (0 + T) ⊆ paddedWindow T pad := fun x hx =>
    ⟨by linarith [hx.1, hf.pad_pos], by linarith [hx.2, hf.pad_pos, hf.T_pos]⟩
  have h := RepulsiveChaos.shell_flow_lip hf.toRepulsive hφ h0 hcov hf.T_pos.le z z' s
    ⟨hs.1, by linarith [hs.2]⟩
  rw [zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left hs.2 (by linarith [hf.C_pos])

theorem flh_a_hasDeriv {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (z : Phase) (e : Pos) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (flhL f) (u, φ u 0 z) (0, (0, e)))
      (-(fderiv ℝ (flhL f) (s, φ s 0 z) (0, (e, 0)))) s := by
  have h0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hγ : HasDerivAt (fun u : ℝ => (u, φ u 0 z)) ((1:ℝ), ((φ s 0 z).2, E f s (φ s 0 z).1)) s :=
    (hasDerivAt_id' s).prodMk (hφ.deriv 0 h0 s hs z)
  have hp : (s, φ s 0 z) ∈ flhW T pad := flhW_mk hs _
  have hD : HasDerivAt (fun u : ℝ => fderiv ℝ (flhL f) (u, φ u 0 z))
      (fderiv ℝ (fderiv ℝ (flhL f)) (s, φ s 0 z) ((1:ℝ), ((φ s 0 z).2, E f s (φ s 0 z).1))) s :=
    (flh_D_hasFDeriv hf hp).comp_hasDerivAt s hγ
  have hA := hD.clm_apply (hasDerivAt_const s ((0:ℝ), ((0:Pos), e)))
  have hL3 := flh_L3 hf hp (1, ((φ s 0 z).2, E f s (φ s 0 z).1)) (0, (0, e))
  have hL2 := flh_L2 hf hp (0, e)
  dsimp only at hL2
  simp only [map_zero] at hL2
  convert hA using 1
  simp only [map_zero, add_zero]
  rw [hL3]
  exact (eq_neg_of_add_eq_zero_left hL2).symm

theorem flh_g_hasDeriv {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (z : Phase) (e : Pos) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (flhL f) (u, φ u 0 z) (0, (e, 0)))
      (inner ℝ (score f s (φ s 0 z)) (fderiv ℝ (E f s) (φ s 0 z).1 e)) s := by
  have h0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hγ : HasDerivAt (fun u : ℝ => (u, φ u 0 z)) ((1:ℝ), ((φ s 0 z).2, E f s (φ s 0 z).1)) s :=
    (hasDerivAt_id' s).prodMk (hφ.deriv 0 h0 s hs z)
  have hp : (s, φ s 0 z) ∈ flhW T pad := flhW_mk hs _
  have hD : HasDerivAt (fun u : ℝ => fderiv ℝ (flhL f) (u, φ u 0 z))
      (fderiv ℝ (fderiv ℝ (flhL f)) (s, φ s 0 z) ((1:ℝ), ((φ s 0 z).2, E f s (φ s 0 z).1))) s :=
    (flh_D_hasFDeriv hf hp).comp_hasDerivAt s hγ
  have hA := hD.clm_apply (hasDerivAt_const s ((0:ℝ), (e, (0:Pos))))
  have hL3 := flh_L3 hf hp (1, ((φ s 0 z).2, E f s (φ s 0 z).1)) (0, (e, 0))
  have hL2 := flh_L2 hf hp (e, 0)
  dsimp only at hL2
  have hv := flh_v hf hp (fderiv ℝ (E f s) (φ s 0 z).1 e)
  dsimp only at hv
  convert hA using 1
  simp only [map_zero, add_zero]
  rw [hL3, eq_neg_of_add_eq_zero_left hL2, hv, neg_neg]

theorem flh_H_hasDeriv {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (z : Phase) (e : Pos) :
    HasDerivAt (fun u : ℝ => (T - u) * fderiv ℝ (flhL f) (u, φ u 0 z) (0, (e, 0))
        - fderiv ℝ (flhL f) (u, φ u 0 z) (0, (0, e)))
      ((T - s) * inner ℝ (score f s (φ s 0 z)) (fderiv ℝ (E f s) (φ s 0 z).1 e)) s := by
  have hG := flh_g_hasDeriv hf hφ hs z e
  have hA := flh_a_hasDeriv hf hφ hs z e
  have hT : HasDerivAt (fun u : ℝ => T - u) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub T
  have key := (hT.mul hG).sub hA
  convert key using 1
  ring

theorem flh_A_diff {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ Icc 0 T) (z z' : Phase)
    (e : Pos) :
    |fderiv ℝ (flhL f) (s, φ s 0 z) (0, (0, e)) - fderiv ℝ (flhL f) (s, φ s 0 z') (0, (0, e))|
      ≤ C * Real.exp ((1 + C) * T) * ‖z - z'‖ * ‖e‖ := by
  have hsw : s ∈ paddedWindow T pad := ⟨by linarith [hs.1, hf.pad_pos], by linarith [hs.2, hf.pad_pos]⟩
  rw [flh_v hf (flhW_mk hsw _), flh_v hf (flhW_mk hsw _)]
  dsimp only
  have hd : -inner ℝ (score f s (φ s 0 z)) e - -inner ℝ (score f s (φ s 0 z')) e
      = -inner ℝ (score f s (φ s 0 z) - score f s (φ s 0 z')) e := by
    rw [inner_sub_left]; ring
  rw [hd, abs_neg]
  have h3 := abs_real_inner_le_norm (score f s (φ s 0 z) - score f s (φ s 0 z')) e
  have h1 := flh_score_lip hf hsw (φ s 0 z) (φ s 0 z')
  have h2 := flh_flow_lip hf hφ hs z z'
  have h4 : ‖score f s (φ s 0 z) - score f s (φ s 0 z')‖ * ‖e‖
      ≤ (C * (Real.exp ((1 + C) * T) * ‖z - z'‖)) * ‖e‖ :=
    mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hf.C_pos.le)) (norm_nonneg _)
  nlinarith [h3, h4]

theorem flh_gdiff {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ Icc 0 T) (z z' : Phase)
    (e : Pos) :
    |inner ℝ (score f s (φ s 0 z)) (fderiv ℝ (E f s) (φ s 0 z).1 e)
      - inner ℝ (score f s (φ s 0 z')) (fderiv ℝ (E f s) (φ s 0 z').1 e)|
      ≤ 2 * C ^ 2 * Real.exp ((1 + C) * T) * ‖e‖ * ‖z - z'‖ := by
  have hsw : s ∈ paddedWindow T pad := ⟨by linarith [hs.1, hf.pad_pos], by linarith [hs.2, hf.pad_pos]⟩
  have hC0 := hf.C_pos.le
  have hΛ0 : 0 ≤ Real.exp ((1 + C) * T) := (Real.exp_pos _).le
  have hX0 : 0 ≤ ‖z - z'‖ := norm_nonneg _
  have hPP : ‖φ s 0 z - φ s 0 z'‖ ≤ Real.exp ((1 + C) * T) * ‖z - z'‖ := flh_flow_lip hf hφ hs z z'
  have hSΔ : ‖score f s (φ s 0 z) - score f s (φ s 0 z')‖
      ≤ C * (Real.exp ((1 + C) * T) * ‖z - z'‖) :=
    (flh_score_lip hf hsw _ _).trans (mul_le_mul_of_nonneg_left hPP hC0)
  have hAe : ‖fderiv ℝ (E f s) (φ s 0 z).1 e‖ ≤ C * ‖e‖ :=
    ((ContinuousLinearMap.le_opNorm _ e).trans
      (mul_le_mul_of_nonneg_right ((flh_bounds hf hsw).2.2.1 (φ s 0 z).1) (norm_nonneg _)))
  have hfst : ‖(φ s 0 z).1 - (φ s 0 z').1‖ ≤ ‖φ s 0 z - φ s 0 z'‖ := by
    rw [← Prod.fst_sub]; exact norm_fst_le _
  have hAA : ‖fderiv ℝ (E f s) (φ s 0 z).1 - fderiv ℝ (E f s) (φ s 0 z').1‖
      ≤ C * (Real.exp ((1 + C) * T) * ‖z - z'‖) :=
    (flh_E_lip hf hsw _ _).trans (mul_le_mul_of_nonneg_left (hfst.trans hPP) hC0)
  have hAA' : ‖(fderiv ℝ (E f s) (φ s 0 z).1 - fderiv ℝ (E f s) (φ s 0 z').1) e‖
      ≤ (C * (Real.exp ((1 + C) * T) * ‖z - z'‖)) * ‖e‖ :=
    (ContinuousLinearMap.le_opNorm _ e).trans (mul_le_mul_of_nonneg_right hAA (norm_nonneg _))
  have hsub : (fderiv ℝ (E f s) (φ s 0 z).1 - fderiv ℝ (E f s) (φ s 0 z').1) e
      = fderiv ℝ (E f s) (φ s 0 z).1 e - fderiv ℝ (E f s) (φ s 0 z').1 e := by simp
  have hdec : inner ℝ (score f s (φ s 0 z)) (fderiv ℝ (E f s) (φ s 0 z).1 e)
      - inner ℝ (score f s (φ s 0 z')) (fderiv ℝ (E f s) (φ s 0 z').1 e)
      = inner ℝ (score f s (φ s 0 z) - score f s (φ s 0 z')) (fderiv ℝ (E f s) (φ s 0 z).1 e)
        + inner ℝ (score f s (φ s 0 z'))
          ((fderiv ℝ (E f s) (φ s 0 z).1 - fderiv ℝ (E f s) (φ s 0 z').1) e) := by
    rw [hsub, inner_sub_left, inner_sub_right]; ring
  rw [hdec]
  have t1 := abs_real_inner_le_norm (score f s (φ s 0 z) - score f s (φ s 0 z'))
    (fderiv ℝ (E f s) (φ s 0 z).1 e)
  have t2 := abs_real_inner_le_norm (score f s (φ s 0 z'))
    ((fderiv ℝ (E f s) (φ s 0 z).1 - fderiv ℝ (E f s) (φ s 0 z').1) e)
  have hs' : ‖score f s (φ s 0 z')‖ ≤ C := (flh_bounds hf hsw).1 _
  have u1 : ‖score f s (φ s 0 z) - score f s (φ s 0 z')‖ * ‖fderiv ℝ (E f s) (φ s 0 z).1 e‖
      ≤ (C * (Real.exp ((1 + C) * T) * ‖z - z'‖)) * (C * ‖e‖) :=
    mul_le_mul hSΔ hAe (norm_nonneg _) (mul_nonneg hC0 (mul_nonneg hΛ0 hX0))
  have u2 : ‖score f s (φ s 0 z')‖
      * ‖(fderiv ℝ (E f s) (φ s 0 z).1 - fderiv ℝ (E f s) (φ s 0 z').1) e‖
      ≤ C * ((C * (Real.exp ((1 + C) * T) * ‖z - z'‖)) * ‖e‖) :=
    mul_le_mul hs' hAA' (norm_nonneg _) hC0
  have u3 : (C * (Real.exp ((1 + C) * T) * ‖z - z'‖)) * (C * ‖e‖)
      + C * ((C * (Real.exp ((1 + C) * T) * ‖z - z'‖)) * ‖e‖)
      = 2 * C ^ 2 * Real.exp ((1 + C) * T) * ‖e‖ * ‖z - z'‖ := by ring
  calc _ ≤ |inner ℝ (score f s (φ s 0 z) - score f s (φ s 0 z')) (fderiv ℝ (E f s) (φ s 0 z).1 e)|
        + |inner ℝ (score f s (φ s 0 z'))
          ((fderiv ℝ (E f s) (φ s 0 z).1 - fderiv ℝ (E f s) (φ s 0 z').1) e)| :=
          abs_add_le _ _
    _ ≤ 2 * C ^ 2 * Real.exp ((1 + C) * T) * ‖e‖ * ‖z - z'‖ := by linarith [t1, t2, u1, u2, u3]

end ChaosF.Proofs
