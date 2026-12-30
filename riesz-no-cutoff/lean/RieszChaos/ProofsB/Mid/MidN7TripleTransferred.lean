module
public import RieszChaos.ProofsB.Mid.MidN7IJK
public import RieszChaos.ProofsB.Mid.MidScalarRemainderRow
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- At fixed first mark, after j-velocity IBP the scalar linear
response cancels in k. The remaining scalar quadratic remainder
costs the squared impulse and its Hessian first row. -/
theorem mid_N7_triple_transferred {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (i : Phase)
    (A : Phase→Pos) (p : Phase→Phase→ℝ) (ψ : Phase→Pos) (F : Phase→Phase→Pos)
    (hAm : Measurable A) (hpm : Measurable (Function.uncurry p)) (hψm : Measurable ψ) (hFm : Measurable (Function.uncurry F))
    (hpd : ∀ j,ContDiff ℝ 2 (fun v : Pos=>p (i.1,v) j))
    (hD1m : Measurable (fun j=>fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2))
    (hD2m : Measurable (fun q : Pos×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>p (i.1,v) q.2)) q.1))
    {B K H BA S E C₂ M κ : ℝ} (hB : 0≤B) (hK : 0≤K) (hH : 0≤H) (hBA : 0≤BA) (hS : 0≤S)
    (hE : 0≤E) (hC₂ : 0≤C₂) (hM : 0≤M) (hκ : 0≤κ)
    (hpb : ∀ z j,|p z j|≤B)
    (hD1b : ∀ j,‖fderiv ℝ (fun w : Pos=>p (i.1,w) j) i.2‖≤K)
    (hD2b : ∀ v j,‖fderiv ℝ (fderiv ℝ (fun w : Pos=>p (i.1,w) j)) v‖≤H)
    (hD2r : ∀ v,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (fun w : Pos=>p (i.1,w) j)) v‖ ∂μ≤ENNReal.ofReal M)
    (hAb : ∀ k,‖A k‖≤BA) (hAc : ∫ k,A k ∂μ=0) (hAr : ∫ k,‖A k‖^2 ∂μ≤C₂^2)
    (hψb : ∀ j,‖ψ j‖≤S) (hFb : ∀ j m,‖F j m‖≤E) (hFr : ∀ j,∫ m,‖F j m‖^2 ∂μ≤κ^2) :
    (∫ m,(∫ q : Phase×Phase,-(p (i.1,i.2+(N:ℝ)⁻¹•A q.1) q.2-p i q.2)*⟪ψ q.2,F q.2 m⟫_ℝ ∂(μ.prod μ))^2 ∂μ)
      ≤(S*κ*C₂^2*M/(N:ℝ)^2)^2 := by
  let t (k : Phase) := (N:ℝ)⁻¹•A k
  let D (j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let V₀ (k j : Phase) := p (i.1,i.2+t k) j-p i j
  let R₀ (k j : Phase) := V₀ k j-D j (t k)
  let a (k j : Phase) := |R₀ k j|
  let F' (q : Phase×Phase) (m : Phase) := ‖ψ q.2‖*‖F q.2 m‖
  let V (q : Phase×Phase) (m : Phase) := -V₀ q.1 q.2*⟪ψ q.2,F q.2 m⟫_ℝ
  let R (q : Phase×Phase) (m : Phase) := -R₀ q.1 q.2*⟪ψ q.2,F q.2 m⟫_ℝ
  have htm : Measurable t := (measurable_const (a:=(N:ℝ)⁻¹)).smul hAm
  have hmap : Measurable (fun q : Phase×Phase=>((i.1,i.2+t q.1),q.2)) :=
    (measurable_const.prodMk (measurable_const.add (htm.comp measurable_fst))).prodMk measurable_snd
  have hmap' : Measurable (fun q : Phase×Phase=>(i,q.2)) := measurable_const.prodMk measurable_snd
  have hVm₀ : Measurable (Function.uncurry V₀) := (hpm.comp hmap).sub (hpm.comp hmap')
  have hLin : Measurable (fun q : Phase×Phase=>D q.2 (t q.1)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hD1m.comp measurable_snd).prodMk (htm.comp measurable_fst))
  have hRm₀ : Measurable (Function.uncurry R₀) := hVm₀.sub hLin
  have ham : Measurable (Function.uncurry a) := hRm₀.abs
  have hmapF : Measurable (fun q : (Phase×Phase)×Phase=>(q.1.2,q.2)) := measurable_fst.snd.prodMk measurable_snd
  have hFm' : Measurable (fun q : (Phase×Phase)×Phase=>F q.1.2 q.2) := hFm.comp hmapF
  have hψm' : Measurable (fun q : (Phase×Phase)×Phase=>ψ q.1.2) := hψm.comp measurable_fst.snd
  have hF'm : Measurable (Function.uncurry F') := hψm'.norm.mul hFm'.norm
  have hVm : Measurable (Function.uncurry V) := (hVm₀.neg.comp measurable_fst).mul (hψm'.inner hFm')
  have hRm : Measurable (Function.uncurry R) := (hRm₀.neg.comp measurable_fst).mul (hψm'.inner hFm')
  let BR := 2*B+K*((N:ℝ)⁻¹*BA)
  have hBR : 0≤BR := by unfold BR; positivity
  have htb (k : Phase) : ‖t k‖≤(N:ℝ)⁻¹*BA := by
    unfold t; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(N:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hAb k) (by positivity)
  have hVb (k j : Phase) : |V₀ k j|≤2*B := (abs_sub _ _).trans (by linarith [hpb (i.1,i.2+t k) j,hpb i j])
  have haB (k j : Phase) : a k j≤BR := by
    unfold a R₀ BR
    refine (abs_sub _ _).trans (add_le_add (hVb k j) ?_)
    rw [←Real.norm_eq_abs]
    exact ((D j).le_opNorm (t k)).trans (mul_le_mul (hD1b j) (htb k) (norm_nonneg _) hK)
  have har (k : Phase) : ∫ j,a k j ∂μ≤‖A k‖^2*M/(N:ℝ)^2 := by
    have hm : Measurable (fun q : ℝ×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>p (i.1,v) q.2)) (i.2+q.1•t k)) := by
      have hmap : Measurable (fun q : ℝ×Phase=>(i.2+q.1•t k,q.2)) :=
        (measurable_const.add (measurable_fst.smul measurable_const)).prodMk measurable_snd
      exact hD2m.comp hmap
    have HH := mid_scalar_remainder_row (μ:=μ) p i.1 i.2 (t k) hpd hm hH hM hD2b hD2r
    have hma : Measurable (a k) := by
      have hmap : Measurable (fun j : Phase=>(k,j)) := measurable_const.prodMk measurable_id
      change Measurable (Function.uncurry a ∘ (fun j : Phase=>(k,j)))
      exact ham.comp hmap
    have hi : Integrable (a k) μ := (integrable_const BR).mono' hma.aestronglyMeasurable
      (ae_of_all _ fun j=>by rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _)]; exact haB k j)
    have hh : ∫⁻ j,ENNReal.ofReal (a k j) ∂μ≤ENNReal.ofReal (‖t k‖^2*M) := by simpa only [a,R₀,V₀,D,Real.norm_eq_abs] using HH
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>abs_nonneg _)] at hh
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh).trans_eq ?_
    unfold t; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(N:ℝ)⁻¹)]
    ring
  have hF'r (q : Phase×Phase) : ∫ m,F' q m^2 ∂μ≤(S*κ)^2 := by
    simp_rw [F',mul_pow,integral_const_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hψb _) 2) (hFr _) (integral_nonneg (fun _=>sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
  have hR (q : Phase×Phase) (m : Phase) : |R q m|≤a q.1 q.2*F' q m := by
    unfold R a F'
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  have hVi (m : Phase) : Integrable (fun q : Phase×Phase=>V q m) (μ.prod μ) := by
    have hm : Measurable (fun q : Phase×Phase=>V q m) := by
      have hmap : Measurable (fun q : Phase×Phase=>(q,m)) := measurable_id.prodMk measurable_const
      change Measurable (Function.uncurry V ∘ (fun q : Phase×Phase=>(q,m)))
      exact hVm.comp hmap
    refine (integrable_const (2*B*(S*E))).mono' hm.aestronglyMeasurable (ae_of_all _ fun q=>?_)
    rw [Real.norm_eq_abs]; unfold V; rw [abs_mul,abs_neg]
    exact mul_le_mul (hVb _ _) ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb _) (hFb _ _) (norm_nonneg _) hS)) (abs_nonneg _) (by positivity)
  have hRi (m : Phase) : Integrable (fun q : Phase×Phase=>R q m) (μ.prod μ) := by
    have hm : Measurable (fun q : Phase×Phase=>R q m) := by
      have hmap : Measurable (fun q : Phase×Phase=>(q,m)) := measurable_id.prodMk measurable_const
      change Measurable (Function.uncurry R ∘ (fun q : Phase×Phase=>(q,m)))
      exact hRm.comp hmap
    refine (integrable_const (BR*(S*E))).mono' hm.aestronglyMeasurable (ae_of_all _ fun q=>?_)
    rw [Real.norm_eq_abs]
    exact (hR q m).trans (mul_le_mul (haB _ _) (mul_le_mul (hψb _) (hFb _ _) (norm_nonneg _) hS) (by unfold F'; positivity) hBR)
  have hAi : Integrable A μ := (integrable_const BA).mono' hAm.aestronglyMeasurable (ae_of_all _ hAb)
  have hcancel (m : Phase) : (∫ q,V q m ∂(μ.prod μ))=∫ q,R q m ∂(μ.prod μ) := by
    rw [integral_prod_symm _ (hVi m),integral_prod_symm _ (hRi m)]
    apply integral_congr_ae
    filter_upwards [(hVi m).prod_left_ae,(hRi m).prod_left_ae] with j hVj hRj
    have he (k : Phase) : V (k,j) m-R (k,j) m=-(N:ℝ)⁻¹*(D j (A k))*⟪ψ j,F j m⟫_ℝ := by
      unfold V R R₀ t
      rw [map_smul,smul_eq_mul]
      ring
    have H : (∫ k,V (k,j) m ∂μ)-(∫ k,R (k,j) m ∂μ)=0 := by
      rw [←integral_sub hVj hRj]
      simp_rw [he,integral_mul_const,integral_const_mul,(D j).integral_comp_comm hAi,hAc,map_zero,mul_zero,zero_mul]
    linarith
  have H := mid_N7_ijk (μ:=μ) (ν:=μ) (ρ:=μ) a A F' V R ham hAm hF'm hRm hN hBR hBA (mul_nonneg hS hE) hC₂ hM (mul_nonneg hS hκ)
    (fun _ _=>abs_nonneg _) haB hAb hAr har (fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun q m=>mul_le_mul (hψb q.2) (hFb q.2 m) (norm_nonneg _) hS) hF'r hR hcancel
  exact H.trans_eq (by ring)
end RieszChaos.ProofsB
