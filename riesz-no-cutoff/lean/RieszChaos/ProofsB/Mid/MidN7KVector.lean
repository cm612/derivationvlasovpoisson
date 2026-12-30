module
public import RieszChaos.ProofsB.Mid.MidN7K
public import RieszChaos.ProofsB.Mid.MidSecondChordBound
public import RieszChaos.ProofsB.Mid.MidChordForceRow
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped InnerProductSpace Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- N7 k-projection for the true shifted vector difference at fixed i.
The linear part cancels against the centered impulse. The exact
Hessian chord controls the remainder, with the force's second row. -/
theorem mid_N7_k_vector {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (x v : Pos) (A : Phase→Pos) (g : Pos→Phase→Pos)
    (F : Phase→Phase→Pos)
    (hAm : Measurable A) (hgm : Measurable (Function.uncurry g)) (hFm : Measurable (Function.uncurry F))
    (hgd : ∀ j,ContDiff ℝ 2 (fun w : Pos=>g w j))
    (hDm : Measurable (fun q : Pos×Phase=>fderiv ℝ (fun w : Pos=>g w q.2) q.1))
    (hD2m : Measurable (fun q : Pos×Phase=>fderiv ℝ (fderiv ℝ (fun w : Pos=>g w q.2)) q.1))
    {B C E R M κ : ℝ} (hB : 0≤B) (hC : 0≤C) (hE : 0≤E) (hR : 0≤R) (hM : 0≤M) (hκ : 0≤κ)
    (hAb : ∀ k,‖A k‖≤B) (hAc : ∫ k,A k ∂μ=0) (hAr : ∫ k,‖A k‖^2 ∂μ≤R^2)
    (hD2b : ∀ w j,‖fderiv ℝ (fderiv ℝ (fun u : Pos=>g u j)) w‖≤C)
    (hD2r : ∀ w,∫ j,‖fderiv ℝ (fderiv ℝ (fun u : Pos=>g u j)) w‖^2 ∂μ≤M^2)
    (hFb : ∀ j m,‖F j m‖≤E) (hFr : ∀ j,∫ m,‖F j m‖^2 ∂μ≤κ^2) :
    (∫ q : Phase×Phase,(∫ k,⟪g (v+(N:ℝ)⁻¹•A k) q.1-g v q.1,F q.1 q.2⟫_ℝ ∂μ)^2 ∂(μ.prod μ))
      ≤(R^2*M*κ/(N:ℝ)^2)^2 := by
  let t (k : Phase) := (N:ℝ)⁻¹•A k
  let D (k : Phase) (l : ℝ) (j : Phase) := ‖fderiv ℝ (fderiv ℝ (fun w : Pos=>g w j)) (v+l•t k)‖
  let Q₀ (k j : Phase) := ∫ l in (0:ℝ)..1,D k l j
  let Q (k : Phase) (y : Phase×Phase) := Q₀ k y.1*‖F y.1 y.2‖
  let V (k : Phase) (y : Phase×Phase) := ⟪g (v+t k) y.1-g v y.1,F y.1 y.2⟫_ℝ
  let RR (k : Phase) (y : Phase×Phase) := ⟪g (v+t k) y.1-g v y.1-fderiv ℝ (fun w : Pos=>g w y.1) v (t k),F y.1 y.2⟫_ℝ
  let L (y : Phase×Phase) : Pos→L[ℝ] ℝ := (N:ℝ)⁻¹ • ((innerSL ℝ (F y.1 y.2)).comp (fderiv ℝ (fun w : Pos=>g w y.1) v))
  have htm : Measurable t := (measurable_const (a:=(N:ℝ)⁻¹)).smul hAm
  have hD'm : Measurable (fun p : ℝ×(Phase×Phase)=>D p.2.1 p.1 p.2.2) := by
    have hmap : Measurable (fun p : ℝ×(Phase×Phase)=>(v+p.1•t p.2.1,p.2.2)) :=
      (measurable_const.add (measurable_fst.smul (htm.comp measurable_snd.fst))).prodMk measurable_snd.snd
    exact (hD2m.comp hmap).norm
  have hQ₀m : Measurable (Function.uncurry Q₀) := by
    unfold Q₀ Function.uncurry
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (hD'm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hQm : Measurable (Function.uncurry Q) := by
    have hmap : Measurable (fun p : Phase×(Phase×Phase)=>(p.1,p.2.1)) := measurable_fst.prodMk measurable_snd.fst
    have h1 : Measurable (fun p : Phase×(Phase×Phase)=>Q₀ p.1 p.2.1) := by
      change Measurable ((Function.uncurry Q₀) ∘ (fun p : Phase×(Phase×Phase)=>(p.1,p.2.1)))
      exact hQ₀m.comp hmap
    exact h1.mul (hFm.norm.comp measurable_snd)
  have hRRm : Measurable (Function.uncurry RR) := by
    have hmap : Measurable (fun p : Phase×(Phase×Phase)=>(v+t p.1,p.2.1)) :=
      (measurable_const.add (htm.comp measurable_fst)).prodMk measurable_snd.fst
    have hmap' : Measurable (fun p : Phase×(Phase×Phase)=>(v,p.2.1)) := measurable_const.prodMk measurable_snd.fst
    have h1 : Measurable (fun p : Phase×(Phase×Phase)=>g (v+t p.1) p.2.1) := hgm.comp hmap
    have h2 : Measurable (fun p : Phase×(Phase×Phase)=>g v p.2.1) := hgm.comp hmap'
    have h3' : Measurable (fun p : Phase×(Phase×Phase)=>fderiv ℝ (fun w : Pos=>g w p.2.1) v) := hDm.comp hmap'
    have h3 : Measurable (fun p : Phase×(Phase×Phase)=>fderiv ℝ (fun w : Pos=>g w p.2.1) v (t p.1)) :=
      (continuous_fst.clm_apply continuous_snd).measurable.comp (h3'.prodMk (htm.comp measurable_fst))
    exact ((h1.sub h2).sub h3).inner (hFm.comp measurable_snd)
  have hQ₀0 (k j : Phase) : 0≤Q₀ k j := by
    unfold Q₀; rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg (fun l=>by unfold D; exact norm_nonneg (fderiv ℝ (fderiv ℝ (fun w : Pos=>g w j)) (v+l•t k)))
  have hQ₀b (k j : Phase) : Q₀ k j≤C := by
    unfold Q₀; rw [intervalIntegral.integral_of_le zero_le_one]
    let τ := volume.restrict (Ioc (0:ℝ) 1)
    haveI : IsProbabilityMeasure τ := ⟨by unfold τ; rw [Measure.restrict_apply_univ,Real.volume_Ioc]; norm_num⟩
    have hmap : Measurable (fun l : ℝ=>(l,k,j)) := measurable_id.prodMk measurable_const
    have hm : Measurable (fun l=>D k l j) := by
      change Measurable ((fun p : ℝ×(Phase×Phase)=>D p.2.1 p.1 p.2.2) ∘ (fun l : ℝ=>(l,k,j)))
      exact hD'm.comp hmap
    have hi : Integrable (fun l=>D k l j) τ := (integrable_const C).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun l=>by rw [Real.norm_eq_abs,abs_of_nonneg (by unfold D; exact norm_nonneg (fderiv ℝ (fderiv ℝ (fun w : Pos=>g w j)) (v+l•t k)))]; exact hD2b _ _)
    exact (integral_mono hi (integrable_const C) (fun l=>hD2b _ _)).trans_eq (by simp)
  have hQr (k : Phase) : ∫ y,Q k y^2 ∂(μ.prod μ)≤(M*κ)^2 := by
    have hm : Measurable (Function.uncurry (D k)) := by
      have hmap : Measurable (fun p : ℝ×Phase=>(p.1,k,p.2)) := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
      change Measurable ((fun p : ℝ×(Phase×Phase)=>D p.2.1 p.1 p.2.2) ∘ (fun p : ℝ×Phase=>(p.1,k,p.2)))
      exact hD'm.comp hmap
    change (∫ y : Phase×Phase,((∫ l in (0:ℝ)..1,D k l y.1)*‖F y.1 y.2‖)^2 ∂(μ.prod μ))≤_
    exact mid_chord_force_row (D k) F hm hFm hC hE hM hκ
        (fun l j=>by unfold D; exact norm_nonneg (fderiv ℝ (fderiv ℝ (fun w : Pos=>g w j)) (v+l•t k))) (fun l j=>hD2b _ _) hFb (fun l=>hD2r _) hFr
  have hr (k : Phase) (y : Phase×Phase) : |RR k y|≤((N:ℝ)⁻¹)^2*‖A k‖^2*Q k y := by
    unfold RR
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hh := mid_second_chord_bound (fun w=>g w y.1) (hgd y.1) v (t k)
    change _ ≤ _
    have hnorm : ‖t k‖^2=((N:ℝ)⁻¹)^2*‖A k‖^2 := by unfold t; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(N:ℝ)⁻¹),mul_pow]
    rw [hnorm] at hh
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq (by unfold Q Q₀ D; ring)
  have he (k : Phase) (y : Phase×Phase) : V k y=L y (A k)+RR k y := by
    have hLval : L y (A k)=(N:ℝ)⁻¹*⟪F y.1 y.2,fderiv ℝ (fun w : Pos=>g w y.1) v (A k)⟫_ℝ := rfl
    rw [hLval,real_inner_comm (fderiv ℝ (fun w : Pos=>g w y.1) v (A k))]
    unfold V RR t
    rw [inner_sub_left (g (v+(N:ℝ)⁻¹•A k) y.1-g v y.1)]
    rw [map_smul,real_inner_smul_left]
    ring
  have H := mid_N7_k (μ:=μ) (ν:=μ.prod μ) A L V RR Q hAm hRRm hQm hN hB (mul_nonneg hC hE) hR (mul_nonneg hM hκ) hAb hAc hAr
    (fun k y=>mul_nonneg (hQ₀0 k y.1) (norm_nonneg _))
    (fun k y=>mul_le_mul (hQ₀b k y.1) (hFb y.1 y.2) (norm_nonneg _) hC) hQr hr he
  exact H.trans_eq (by ring)
end RieszChaos.ProofsB
