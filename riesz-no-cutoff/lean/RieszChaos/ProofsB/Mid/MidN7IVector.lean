module
public import RieszChaos.ProofsB.Mid.MidN7I
public import RieszChaos.ProofsB.Mid.MidSecondChordBound
public import RieszChaos.ProofsB.Mid.MidChordForceRow
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped InnerProductSpace Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- N7 i-column after the exact linear IBP row has been supplied.
The true quadratic shift remainder uses the actual Hessian chord and
outer force row. The integrated mark is i, k is fixed. -/
theorem mid_N7_i_vector {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (A : Phase→Pos) (g : Phase→Phase→Pos)
    (F : Phase→Phase→Phase→Pos)
    (hAm : Measurable A) (hgm : Measurable (Function.uncurry g))
    (hFm : Measurable (fun q : Phase×Phase×Phase=>F q.1 q.2.1 q.2.2))
    (hgd : ∀ x : Pos,∀ j,ContDiff ℝ 2 (fun w : Pos=>g (x,w) j))
    (hDm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun w : Pos=>g (q.1.1,w) q.2) q.1.2))
    (hD2m : Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun w : Pos=>g (q.1.1,w) q.2)) q.1.2))
    {B C E R M κ K P : ℝ} (hB : 0≤B) (hC : 0≤C) (hE : 0≤E) (hR : 0≤R) (hM : 0≤M) (hκ : 0≤κ) (hK : 0≤K) (hP : 0≤P)
    (hAb : ∀ i,‖A i‖≤B) (hAr : ∫ i,‖A i‖^2 ∂μ≤R^2)
    (hDb : ∀ i j : Phase,‖fderiv ℝ (fun w : Pos=>g (i.1,w) j) i.2‖≤K)
    (hD2b : ∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun w : Pos=>g (i.1,w) j)) i.2‖≤C)
    (hD2r : ∀ i : Phase,∫ j,‖fderiv ℝ (fderiv ℝ (fun w : Pos=>g (i.1,w) j)) i.2‖^2 ∂μ≤M^2)
    (hFb : ∀ i j m,‖F i j m‖≤E) (hFr : ∀ i j,∫ m,‖F i j m‖^2 ∂μ≤κ^2)
    (hLin : (∫ q : Phase×Phase,(∫ i,⟪fderiv ℝ (fun w : Pos=>g (i.1,w) q.1) i.2 (A i),F i q.1 q.2⟫_ℝ ∂μ)^2 ∂(μ.prod μ))≤P^2) :
    (∫ q : Phase×Phase,(∫ i,⟪g (i.1,i.2+(N:ℝ)⁻¹•A i) q.1-g i q.1,F i q.1 q.2⟫_ℝ ∂μ)^2 ∂(μ.prod μ))
      ≤2*(P/(N:ℝ)+R^2*M*κ/(N:ℝ)^2)^2 := by
  let t (k : Phase) := (N:ℝ)⁻¹•A k
  let D (k : Phase) (l : ℝ) (j : Phase) := ‖fderiv ℝ (fderiv ℝ (fun w : Pos=>g (k.1,w) j)) (k.2+l•t k)‖
  let Q₀ (k j : Phase) := ∫ l in (0:ℝ)..1,D k l j
  let Q (k : Phase) (y : Phase×Phase) := Q₀ k y.1*‖F k y.1 y.2‖
  let V (k : Phase) (y : Phase×Phase) := ⟪g (k.1,k.2+t k) y.1-g k y.1,F k y.1 y.2⟫_ℝ
  let RR (k : Phase) (y : Phase×Phase) := ⟪g (k.1,k.2+t k) y.1-g k y.1-fderiv ℝ (fun w : Pos=>g (k.1,w) y.1) k.2 (t k),F k y.1 y.2⟫_ℝ
  let LL (k : Phase) (y : Phase×Phase) := (N:ℝ)⁻¹*⟪fderiv ℝ (fun w : Pos=>g (k.1,w) y.1) k.2 (A k),F k y.1 y.2⟫_ℝ
  have htm : Measurable t := (measurable_const (a:=(N:ℝ)⁻¹)).smul hAm
  have hD'm : Measurable (fun p : ℝ×(Phase×Phase)=>D p.2.1 p.1 p.2.2) := by
    have hmap : Measurable (fun p : ℝ×(Phase×Phase)=>((p.2.1.1,p.2.1.2+p.1•t p.2.1),p.2.2)) :=
      (measurable_snd.fst.fst.prodMk (measurable_snd.fst.snd.add (measurable_fst.smul (htm.comp measurable_snd.fst)))).prodMk measurable_snd.snd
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
    exact h1.mul hFm.norm
  have hRRm : Measurable (Function.uncurry RR) := by
    have hmap : Measurable (fun p : Phase×(Phase×Phase)=>((p.1.1,p.1.2+t p.1),p.2.1)) :=
      (measurable_fst.fst.prodMk (measurable_fst.snd.add (htm.comp measurable_fst))).prodMk measurable_snd.fst
    have hmap' : Measurable (fun p : Phase×(Phase×Phase)=>(p.1,p.2.1)) := measurable_fst.prodMk measurable_snd.fst
    have h1 : Measurable (fun p : Phase×(Phase×Phase)=>g (p.1.1,p.1.2+t p.1) p.2.1) := hgm.comp hmap
    have h2 : Measurable (fun p : Phase×(Phase×Phase)=>g p.1 p.2.1) := hgm.comp hmap'
    have h3' : Measurable (fun p : Phase×(Phase×Phase)=>fderiv ℝ (fun w : Pos=>g (p.1.1,w) p.2.1) p.1.2) := hDm.comp hmap'
    have h3 : Measurable (fun p : Phase×(Phase×Phase)=>fderiv ℝ (fun w : Pos=>g (p.1.1,w) p.2.1) p.1.2 (t p.1)) :=
      (continuous_fst.clm_apply continuous_snd).measurable.comp (h3'.prodMk (htm.comp measurable_fst))
    exact ((h1.sub h2).sub h3).inner hFm
  have hD0 (k : Phase) (l : ℝ) (j : Phase) : 0≤D k l j := by
    unfold D
    exact norm_nonneg (fderiv ℝ (fderiv ℝ (fun w : Pos=>g (k.1,w) j)) (k.2+l•t k))
  have hDb' (k : Phase) (l : ℝ) (j : Phase) : D k l j≤C := hD2b (k.1,k.2+l•t k) j
  have hDr' (k : Phase) (l : ℝ) : ∫ j,D k l j^2 ∂μ≤M^2 := hD2r (k.1,k.2+l•t k)
  have hQ₀0 (k j : Phase) : 0≤Q₀ k j := by
    unfold Q₀; rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg (fun l=>hD0 k l j)
  have hQ₀b (k j : Phase) : Q₀ k j≤C := by
    unfold Q₀; rw [intervalIntegral.integral_of_le zero_le_one]
    let τ := volume.restrict (Ioc (0:ℝ) 1)
    haveI : IsProbabilityMeasure τ := ⟨by unfold τ; rw [Measure.restrict_apply_univ,Real.volume_Ioc]; norm_num⟩
    have hmap : Measurable (fun l : ℝ=>(l,k,j)) := measurable_id.prodMk measurable_const
    have hm : Measurable (fun l=>D k l j) := by
      change Measurable ((fun p : ℝ×(Phase×Phase)=>D p.2.1 p.1 p.2.2) ∘ (fun l : ℝ=>(l,k,j)))
      exact hD'm.comp hmap
    have hi : Integrable (fun l=>D k l j) τ := (integrable_const C).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun l=>by rw [Real.norm_eq_abs,abs_of_nonneg (hD0 k l j)]; exact hDb' k l j)
    exact (integral_mono hi (integrable_const C) (fun l=>hDb' k l j)).trans_eq (by simp)
  have hQr (k : Phase) : ∫ y,Q k y^2 ∂(μ.prod μ)≤(M*κ)^2 := by
    have hm : Measurable (Function.uncurry (D k)) := by
      have hmap : Measurable (fun p : ℝ×Phase=>(p.1,k,p.2)) := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
      change Measurable ((fun p : ℝ×(Phase×Phase)=>D p.2.1 p.1 p.2.2) ∘ (fun p : ℝ×Phase=>(p.1,k,p.2)))
      exact hD'm.comp hmap
    change (∫ y : Phase×Phase,((∫ l in (0:ℝ)..1,D k l y.1)*‖F k y.1 y.2‖)^2 ∂(μ.prod μ))≤_
    have hFkm : Measurable (Function.uncurry (F k)) := by
      have hmap : Measurable (fun p : Phase×Phase=>(k,p)) := measurable_const.prodMk measurable_id
      change Measurable ((fun p : Phase×Phase×Phase=>F p.1 p.2.1 p.2.2) ∘ (fun p : Phase×Phase=>(k,p)))
      exact hFm.comp hmap
    change (∫ y : Phase×Phase,((∫ l in (0:ℝ)..1,D k l y.1)*‖F k y.1 y.2‖)^2 ∂(μ.prod μ))≤_
    exact mid_chord_force_row (D k) (F k) hm hFkm hC hE hM hκ
        (hD0 k) (hDb' k) (hFb k) (hDr' k) (hFr k)
  have hr (k : Phase) (y : Phase×Phase) : |RR k y|≤((N:ℝ)⁻¹)^2*‖A k‖^2*Q k y := by
    unfold RR
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hh := mid_second_chord_bound (fun w=>g (k.1,w) y.1) (hgd k.1 y.1) k.2 (t k)
    change _ ≤ _
    have hnorm : ‖t k‖^2=((N:ℝ)⁻¹)^2*‖A k‖^2 := by unfold t; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(N:ℝ)⁻¹),mul_pow]
    rw [hnorm] at hh
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq (by unfold Q Q₀ D; ring)
  have he (k : Phase) (y : Phase×Phase) : V k y=LL k y+RR k y := by
    unfold V LL RR t
    rw [inner_sub_left (g (k.1,k.2+(N:ℝ)⁻¹•A k) y.1-g k y.1)]
    rw [map_smul,real_inner_smul_left]
    ring
  have hLLm : Measurable (Function.uncurry LL) := by
    have hmap' : Measurable (fun p : Phase×(Phase×Phase)=>(p.1,p.2.1)) := measurable_fst.prodMk measurable_snd.fst
    have h3' : Measurable (fun p : Phase×(Phase×Phase)=>fderiv ℝ (fun w : Pos=>g (p.1.1,w) p.2.1) p.1.2) := hDm.comp hmap'
    have h3 : Measurable (fun p : Phase×(Phase×Phase)=>fderiv ℝ (fun w : Pos=>g (p.1.1,w) p.2.1) p.1.2 (A p.1)) :=
      (continuous_fst.clm_apply continuous_snd).measurable.comp (h3'.prodMk (hAm.comp measurable_fst))
    exact (h3.inner hFm).const_mul _
  have hLLb (k : Phase) (y : Phase×Phase) : |LL k y|≤(N:ℝ)⁻¹*K*B*E := by
    unfold LL
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(N:ℝ)⁻¹)]
    have h1 := (abs_real_inner_le_norm (fderiv ℝ (fun w : Pos=>g (k.1,w) y.1) k.2 (A k)) (F k y.1 y.2)).trans (mul_le_mul_of_nonneg_right ((fderiv ℝ (fun w : Pos=>g (k.1,w) y.1) k.2).le_opNorm (A k)) (norm_nonneg (F k y.1 y.2)))
    have h2 := (mul_le_mul (hDb k y.1) (hAb k) (norm_nonneg _) hK)
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul h2 (hFb k y.1 y.2) (norm_nonneg _) (by positivity))) (by positivity)).trans_eq (by ring)
  have hLin' : ∫ y,(∫ i,LL i y ∂μ)^2 ∂(μ.prod μ)≤(P/(N:ℝ))^2 := by
    unfold LL
    simp_rw [integral_const_mul,mul_pow]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hLin (sq_nonneg ((N:ℝ)⁻¹))).trans_eq (by ring)
  have H := mid_N7_i (μ:=μ) (ν:=μ.prod μ) A V LL RR Q hAm hLLm hRRm hQm hN hB (mul_nonneg hC hE) hR (mul_nonneg hM hκ) (by positivity : 0≤P/(N:ℝ)) hAb hAr hLLb
    (fun k y=>mul_nonneg (hQ₀0 k y.1) (norm_nonneg _))
    (fun k y=>mul_le_mul (hQ₀b k y.1) (hFb k y.1 y.2) (norm_nonneg _) hC) hQr hr he hLin'
  exact H.trans_eq (by ring)
end RieszChaos.ProofsB
