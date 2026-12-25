module
public import RieszChaos.ProofsB.Mid.MidDominatedProjection
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- The transferred linear i projection: the force's sharp m-row
is integrated before the g j-row. The scalar transfer coefficient
has only a first row in i. -/
theorem mid_N7_i_linear_row {μ : Measure Phase} [IsProbabilityMeasure μ]
    (W : Phase→ℝ) (g : Phase→Phase→Pos) (F : Phase→Phase→Phase→Pos)
    (hmW : Measurable W) (hgm : Measurable (Function.uncurry g))
    (hFm : Measurable (fun p : Phase×Phase×Phase=>F p.1 p.2.1 p.2.2))
    {B C E R G κ : ℝ} (hB : 0≤B) (hC : 0≤C) (hE : 0≤E) (hR : 0≤R) (hG : 0≤G) (hκ : 0≤κ)
    (hWb : ∀ i,|W i|≤B) (hgb : ∀ i j,‖g i j‖≤C) (hFb : ∀ i j m,‖F i j m‖≤E)
    (hWr : ∫ i,|W i| ∂μ≤R) (hgr : ∀ i,∫ j,‖g i j‖^2 ∂μ≤G^2)
    (hFr : ∀ i j,∫ m,‖F i j m‖^2 ∂μ≤κ^2) :
    (∫ q : Phase×Phase,(∫ i,W i*⟪g i q.1,F i q.1 q.2⟫_ℝ ∂μ)^2 ∂(μ.prod μ))≤(R*G*κ)^2 := by
  let Q (i : Phase) (q : Phase×Phase) := ‖g i q.1‖*‖F i q.1 q.2‖
  let V (i : Phase) (q : Phase×Phase) := W i*⟪g i q.1,F i q.1 q.2⟫_ℝ
  have hmap : Measurable (fun p : Phase×Phase×Phase=>(p.1,p.2.1)) := measurable_fst.prodMk measurable_snd.fst
  have hgm' : Measurable (fun p : Phase×Phase×Phase=>g p.1 p.2.1) := hgm.comp hmap
  have hQm : Measurable (Function.uncurry Q) := hgm'.norm.mul hFm.norm
  have hVm : Measurable (Function.uncurry V) := (hmW.comp measurable_fst).mul (hgm'.inner hFm)
  have hQ0 (i : Phase) (q : Phase×Phase) : 0≤Q i q := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hQb (i : Phase) (q : Phase×Phase) : Q i q≤C*E := mul_le_mul (hgb _ _) (hFb _ _ _) (norm_nonneg _) hC
  have hQr (i : Phase) : ∫ q,Q i q^2 ∂(μ.prod μ)≤(G*κ)^2 := by
    have hm : Measurable (Q i) := by
      have hmap : Measurable (fun q : Phase×Phase=>(i,q)) := measurable_const.prodMk measurable_id
      change Measurable (Function.uncurry Q ∘ (fun q : Phase×Phase=>(i,q)))
      exact hQm.comp hmap
    have hi : Integrable (fun q=>Q i q^2) (μ.prod μ) := (integrable_const ((C*E)^2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hQ0 i q) (hQb i q) 2)
    rw [integral_prod _ hi]
    have hg' : Measurable (g i) := hgm.comp (measurable_const.prodMk measurable_id)
    have hgI : Integrable (fun j=>‖g i j‖^2) μ := (integrable_const (C^2)).mono' (hg'.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hgb i q) 2)
    have h := integral_mono hi.integral_prod_left (hgI.mul_const (κ^2)) (fun j=>by
      change (∫ m,(‖g i j‖*‖F i j m‖)^2 ∂μ)≤‖g i j‖^2*κ^2
      simp_rw [mul_pow,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hFr i j) (sq_nonneg _))
    rw [integral_mul_const] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (hgr i) (sq_nonneg _)).trans_eq (by ring))
  have hV (i : Phase) (q : Phase×Phase) : |V i q|≤|W i| * Q i q := by
    unfold V Q
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have hmWa : Measurable (fun i=>|W i|) := by simpa only [Real.norm_eq_abs] using hmW.norm
  have H := mid_dominated_projection_l2 (μ:=μ) (ν:=μ.prod μ) (fun i=>|W i|) Q V hmWa hQm hVm hB (mul_nonneg hC hE) hR (mul_nonneg hG hκ)
    (fun _=>abs_nonneg _) hWb hQ0 hQb hV hWr hQr
  exact H.trans_eq (by ring)
end RieszChaos.ProofsB
