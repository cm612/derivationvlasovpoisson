module
public import RieszChaos.ProofsB.Mid.MidIKWeightedProjection
public import RieszChaos.ProofsB.Mid.MidSecondChordBound
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- True vector ik-column at fixed j. Centering cancels the linear
response; the common-shift transfer and m-row control its remainder
by the first Hessian row in i. No loss of N or shift smallness
relative to the primitive's shell. -/
theorem mid_N7_ik_vector {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ}
    (A : Phase→Phase→Pos) (M : Phase×Phase→ℝ) (g : Phase→Pos)
    (F : Phase→Phase→Pos)
    (hAm : Measurable (Function.uncurry A)) (hMm : Measurable M)
    (hgm : Measurable g) (hFm : Measurable (Function.uncurry F))
    (hgd : ∀ x : Pos,ContDiff ℝ 2 (fun v : Pos=>g (x,v)))
    (hDgm : Measurable (fun i : Phase=>fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2))
    (hD2gm : Measurable (fun i : Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2))
    {BA BM BG K H J E C₂ R κ : ℝ}
    (hBA : 0≤BA) (hBM : 0≤BM) (hBG : 0≤BG) (hK : 0≤K) (hH : 0≤H) (hJ : 0≤J)
    (hE : 0≤E) (hC₂ : 0≤C₂) (hR : 0≤R) (hκ : 0≤κ)
    (hAb : ∀ i k,‖A i k‖≤BA) (hAc : ∀ i,∫ k,A i k ∂μ=0)
    (hMb : ∀ q,|M q|≤BM) (hMr : ∀ i,∫ k,M (i,k)^2 ∂μ≤C₂^2)
    (hgb : ∀ i,‖g i‖≤BG)
    (hDgb : ∀ i : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2‖≤K)
    (hD2gb : ∀ i : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2‖≤H)
    (hD2r : ∫ i : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2‖ ∂μ≤R)
    (hFb : ∀ i m,‖F i m‖≤J) (hFr : ∀ i,∫ m,‖F i m‖^2 ∂μ≤κ^2)
    (hFv : ∀ x v w : Pos,∀ m,F (x,v) m=F (x,w) m)
    (hcost : ∀ l∈Ioc (0:ℝ) 1,∀ H' : Phase×Phase→ℝ≥0∞,Measurable H'→
      (∫⁻ q,H' ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)) ∂(μ.prod μ))≤
        ENNReal.ofReal E*(∫⁻ q,H' q ∂(μ.prod μ)))
    (hmajor : ∀ l∈Ioc (0:ℝ) 1,∀ q : Phase×Phase,
      ‖A q.1 q.2‖^2≤(M ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)))^2) :
    (∫ m,(∫ q : Phase×Phase,⟪g (q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2)-g q.1,F q.1 m⟫_ℝ ∂(μ.prod μ))^2 ∂μ)
      ≤(E*C₂^2*R*κ/(N:ℝ)^2)^2 := by
  let t (q : Phase×Phase) := (N:ℝ)⁻¹•A q.1 q.2
  let D (i : Phase) := ‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2‖
  let V₀ (q : Phase×Phase) := g (q.1.1,q.1.2+t q)-g q.1
  let R₀ (q : Phase×Phase) := V₀ q-fderiv ℝ (fun v : Pos=>g (q.1.1,v)) q.1.2 (t q)
  let V (q : Phase×Phase) (m : Phase) := ⟪V₀ q,F q.1 m⟫_ℝ
  let RR (q : Phase×Phase) (m : Phase) := ⟪R₀ q,F q.1 m⟫_ℝ
  have htm : Measurable t := (measurable_const (a:=(N:ℝ)⁻¹)).smul hAm
  have hshift : Measurable (fun q : Phase×Phase=>(q.1.1,q.1.2+t q)) := measurable_fst.fst.prodMk (measurable_fst.snd.add htm)
  have hV₀m : Measurable V₀ := (hgm.comp hshift).sub (hgm.comp measurable_fst)
  have hR₀m : Measurable R₀ := hV₀m.sub ((continuous_fst.clm_apply continuous_snd).measurable.comp ((hDgm.comp measurable_fst).prodMk htm))
  have hmapF : Measurable (fun q : (Phase×Phase)×Phase=>(q.1.1,q.2)) := measurable_fst.fst.prodMk measurable_snd
  have hFm' : Measurable (fun q : (Phase×Phase)×Phase=>F q.1.1 q.2) := hFm.comp hmapF
  have hVm : Measurable (Function.uncurry V) := (hV₀m.comp measurable_fst).inner hFm'
  have hRRm : Measurable (Function.uncurry RR) := (hR₀m.comp measurable_fst).inner hFm'
  let BR := (2*BG+K*((N:ℝ)⁻¹*BA))*J
  have hBR : 0≤BR := by unfold BR; positivity
  have htb (q : Phase×Phase) : ‖t q‖≤(N:ℝ)⁻¹*BA := by unfold t; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(N:ℝ)⁻¹)]; exact mul_le_mul_of_nonneg_left (hAb _ _) (by positivity)
  have hV₀b (q : Phase×Phase) : ‖V₀ q‖≤2*BG := (norm_sub_le _ _).trans (by linarith [hgb (q.1.1,q.1.2+t q),hgb q.1])
  have hRRb (q : Phase×Phase) (m : Phase) : |RR q m|≤BR := by
    have hR₀b : ‖R₀ q‖≤2*BG+K*((N:ℝ)⁻¹*BA) := (norm_sub_le _ _).trans (add_le_add (hV₀b q)
      (((fderiv ℝ (fun v : Pos=>g (q.1.1,v)) q.1.2).le_opNorm (t q)).trans (mul_le_mul (hDgb q.1) (htb q) (norm_nonneg _) hK)))
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hR₀b (hFb q.1 m) (norm_nonneg _) (by positivity))
  have htrans (m : Phase) : (∫⁻ q,ENNReal.ofReal |RR q m| ∂(μ.prod μ))≤
      ENNReal.ofReal (((N:ℝ)⁻¹)^2*E)*(∫⁻ q,ENNReal.ofReal (M q^2*‖F q.1 m‖*D q.1) ∂(μ.prod μ)) := by
    have hmap : Measurable (fun i : Phase=>(i,m)) := measurable_id.prodMk measurable_const
    have hm : Measurable (fun i=>‖F i m‖) := by
      change Measurable ((fun q : Phase×Phase=>‖F q.1 q.2‖) ∘ (fun i : Phase=>(i,m)))
      exact hFm.norm.comp hmap
    refine mid_ik_chord_transfer A M D (fun i=>‖F i m‖) (fun q=>RR q m) hAm hMm hD2gm.norm hm
      (fun i=>by unfold D; exact norm_nonneg (fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2))
      (fun _=>norm_nonneg _) hH hE hD2gb (fun x v w=>by rw [hFv x v w m]) hcost hmajor (fun q=>?_)
    have hR := mid_second_chord_bound (fun v=>g (q.1.1,v)) (hgd q.1.1) q.1.2 (t q)
    have ht (l : ℝ) : l•t q=(l/(N:ℝ))•A q.1 q.2 := by unfold t; rw [smul_smul,div_eq_mul_inv]
    have hnorm : ‖t q‖^2=((N:ℝ)⁻¹)^2*‖A q.1 q.2‖^2 := by unfold t; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(N:ℝ)⁻¹),mul_pow]
    rw [hnorm] at hR
    simp_rw [ht] at hR
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hR (norm_nonneg _)).trans_eq (by unfold D; ring))
  have HR := mid_ik_weighted_projection M D F RR hMm hD2gm.norm hFm hRRm hBM hH hJ hE hC₂ hR hκ hBR hMb
    (fun i=>by unfold D; exact norm_nonneg (fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2))
    hD2gb hFb hRRb hMr hD2r hFr htrans
  have hVi (m : Phase) : Integrable (fun q : Phase×Phase=>V q m) (μ.prod μ) := by
    have hm : Measurable (fun q : Phase×Phase=>V q m) := by
      have hmap : Measurable (fun q : Phase×Phase=>(q,m)) := measurable_id.prodMk measurable_const
      change Measurable (Function.uncurry V ∘ (fun q : Phase×Phase=>(q,m)))
      exact hVm.comp hmap
    exact (integrable_const (2*BG*J)).mono' hm.aestronglyMeasurable (ae_of_all _ fun q=>by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hV₀b q) (hFb q.1 m) (norm_nonneg _) (by positivity)))
  have hRi (m : Phase) : Integrable (fun q : Phase×Phase=>RR q m) (μ.prod μ) := by
    have hm : Measurable (fun q : Phase×Phase=>RR q m) := by
      have hmap : Measurable (fun q : Phase×Phase=>(q,m)) := measurable_id.prodMk measurable_const
      change Measurable (Function.uncurry RR ∘ (fun q : Phase×Phase=>(q,m)))
      exact hRRm.comp hmap
    exact (integrable_const BR).mono' hm.aestronglyMeasurable (ae_of_all _ fun q=>by rw [Real.norm_eq_abs]; exact hRRb q m)
  have hAi (i : Phase) : Integrable (A i) μ := (integrable_const BA).mono' (hAm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hAb i))
  have hc (m : Phase) : (∫ q,V q m ∂(μ.prod μ))=∫ q,RR q m ∂(μ.prod μ) := by
    rw [integral_prod _ (hVi m),integral_prod _ (hRi m)]
    apply integral_congr_ae
    filter_upwards [(hVi m).prod_right_ae,(hRi m).prod_right_ae] with i hVi' hRi'
    let ℓ : Pos→L[ℝ] ℝ := (N:ℝ)⁻¹•((innerSL ℝ (F i m)).comp (fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2))
    have he (k : Phase) : V (i,k) m-RR (i,k) m=ℓ (A i k) := by
      unfold V RR R₀
      have hL : ℓ (A i k)=(N:ℝ)⁻¹*⟪F i m,fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2 (A i k)⟫_ℝ := rfl
      rw [hL,real_inner_comm (fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2 (A i k)),inner_sub_left]
      unfold V₀ t
      simp only [Prod.fst,Prod.snd,map_smul,inner_sub_left,real_inner_smul_left]
      ring
    have H : (∫ k,V (i,k) m ∂μ)-(∫ k,RR (i,k) m ∂μ)=0 := by
      rw [←integral_sub hVi' hRi']
      simp_rw [he,ℓ.integral_comp_comm (hAi i),hAc,map_zero]
    linarith
  change (∫ m,(∫ q,V q m ∂(μ.prod μ))^2 ∂μ)≤_
  simp_rw [hc]
  exact HR
end RieszChaos.ProofsB
