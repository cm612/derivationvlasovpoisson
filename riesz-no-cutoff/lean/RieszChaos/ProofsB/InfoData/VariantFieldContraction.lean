module
public import RieszChaos.ProofsB.InfoData.VariantWeightedKernel
public import RieszChaos.ProofsB.InfoData.VariantJointFieldJets
public import RieszChaos.ProofsB.InfoData.PerturbPhaseHolderWeight

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Metric
open scoped ContDiff

/-- Weighted initial-data difference for two nearby inverse maps.
The velocity integration can preserve the complete phase weight. -/
theorem w1_weighted_inverse_difference (f : Phase→ℝ) (hf : Differentiable ℝ f)
    (A B δ : ℝ) (hA : 0≤A) (hB : 0≤B) (hδ0 : 0≤δ) (hδ : δ≤1)
    (hb : ∀ z,‖fderiv ℝ f z‖≤A*w1PhaseWeight z)
    (φ ψ : Phase→Phase) (hφ : ∀ z,w1PhaseWeight (φ z)≤B*w1PhaseWeight z)
    (hnear : ∀ z,‖φ z-ψ z‖≤δ) :
    ∀ z,|f (φ z)-f (ψ z)|≤(A*3^10*B*δ)*w1PhaseWeight z := by
  intro z
  let x := φ z
  let y := ψ z
  have hy : y∈closedBall x 1 := by
    rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
    exact (hnear z).trans hδ
  have hder (u : Phase) (hu : u∈closedBall x 1) :
      ‖fderiv ℝ f u‖≤A*(3^10*w1PhaseWeight x) := by
    have H : ‖x-u‖≤1 := by simpa [mem_closedBall,dist_eq_norm,norm_sub_rev] using hu
    have hw := w1_phase_weight_slow.2
    obtain ⟨_,hslow⟩ := hw
    -- use the explicit slow-weight comparison, with the numerical 3^10
    have hj : japaneseBracket x≤3*japaneseBracket u := by
      have hd : ‖japaneseBracket x-japaneseBracket u‖≤2*‖x-u‖ :=
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun x _=>w1_jb_smooth.differentiable (by simp) x)
          (fun x _=>w1_jb_fderiv_bound x) (mem_univ _) (mem_univ _)
      rw [Real.norm_eq_abs] at hd
      have h1 : 1≤japaneseBracket u := (le_max_left _ _).trans (w1_jb_norm_comparison u).1
      linarith [le_abs_self (japaneseBracket x-japaneseBracket u)]
    have hpow := pow_le_pow_left₀ (japaneseBracket_pos x).le hj 10
    have hwt : w1PhaseWeight u≤3^10*w1PhaseWeight x := by
      unfold w1PhaseWeight
      rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀
        (pow_pos (japaneseBracket_pos u) _) (pow_pos (japaneseBracket_pos x) _),one_mul]
      simpa only [mul_pow] using hpow
    exact (hb u).trans (mul_le_mul_of_nonneg_left hwt hA)
  have H := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun u _=>hf u) hder (mem_closedBall_self zero_le_one) hy
  rw [Real.norm_eq_abs,abs_sub_comm (f y) (f x),norm_sub_rev y x] at H
  calc
    _≤A*(3^10*w1PhaseWeight x)*‖x-y‖ := H
    _≤A*(3^10*(B*w1PhaseWeight z))*δ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφ z) (by norm_num)) hA)
        (hnear z) (norm_nonneg _) (by unfold w1PhaseWeight; positivity)
    _=_ := by ring

/-- The force difference for two weighted densities is bounded in
sup norm, uniformly over the actual variant kernels. This supplies
the contraction/Volterra source without differentiating the kernel. -/
theorem w1_variant_weighted_field_difference :
    ∃ C : ℝ,0≤C ∧ ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
      ∀ (f g : Phase→ℝ) (A₁ A₂ δ : ℝ),0≤A₁→0≤A₂→0≤δ→
      Continuous f→Continuous g→
      (∀ z,‖f z‖≤A₁*w1PhaseWeight z)→(∀ z,‖g z‖≤A₂*w1PhaseWeight z)→
      (∀ z,‖f z-g z‖≤δ*w1PhaseWeight z)→
      ∀ x : Pos,‖variantRieszField α ρ χ (fun _=>f) 0 x-
        variantRieszField α ρ χ (fun _=>g) 0 x‖≤C*δ := by
  obtain ⟨K,hK,hKint⟩ := w1_variant_weighted_kernel_integral
  let D := 256*(∫ v : Pos,w1PosWeight v)
  have hD : 0≤D := mul_nonneg (by norm_num) (integral_nonneg w1_pos_weight_nonneg)
  refine ⟨K*D,mul_nonneg hK hD,?_⟩
  intro α ρ χ hχ hα hρ f g A₁ A₂ δ hA₁ hA₂ hδ hf hg hfB hgB hdiff x
  have hKmeas := w1_variant_kernel_measurable α ρ χ hχ hα.1 hρ
  let marg := fun (h : Phase→ℝ) (x : Pos)=>∫ v : Pos,h (x,v)
  have hs (h : Phase→ℝ) (A : ℝ) (hA : 0≤A) (hc : Continuous h)
      (hb : ∀ z,‖h z‖≤A*w1PhaseWeight z) (x : Pos) :
      Integrable (fun v : Pos=>h (x,v)) ∧ ‖marg h x‖≤D*A*w1PosWeight x := by
    have H (v : Pos) : ‖h (x,v)‖≤256*A*w1PosWeight x*w1PosWeight v := by
      exact (hb (x,v)).trans ((mul_le_mul_of_nonneg_left (w1_phase_weight_product x v) hA).trans_eq (by ring))
    have hi : Integrable (fun v : Pos=>h (x,v)) := (w1_pos_weight_integrable.const_mul _).mono'
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (ae_of_all _ H)
    refine ⟨hi,?_⟩
    calc
      _≤∫ v : Pos,‖h (x,v)‖ := norm_integral_le_integral_norm _
      _≤∫ v : Pos,256*A*w1PosWeight x*w1PosWeight v :=
        integral_mono hi.norm (w1_pos_weight_integrable.const_mul _) H
      _=_ := by rw [integral_const_mul]; unfold D; ring
  have hfM := hs f A₁ hA₁ hf hfB
  have hgM := hs g A₂ hA₂ hg hgB
  have hsubM := hs (fun z=>f z-g z) δ hδ (hf.sub hg) hdiff
  have hMdiff (y : Pos) : ‖marg f y-marg g y‖≤D*δ*w1PosWeight y := by
    rw [←integral_sub (hfM y).1 (hgM y).1]
    exact (hsubM y).2
  have hmeas (h : Phase→ℝ) (hc : Continuous h) : Measurable (marg h) :=
    ((hc.measurable.stronglyMeasurable).integral_prod_right' (ν:=volume)).measurable
  have hi (h : Phase→ℝ) (A : ℝ) (hA : 0≤A) (hc : Continuous h)
      (hm : ∀ y,‖marg h y‖≤D*A*w1PosWeight y) :
      Integrable (fun y : Pos=>marg h (x-y) • variantKernel α ρ χ y) := by
    apply ((hKint α ρ χ hχ hα hρ x).1.const_mul (D*A)).mono'
      (((hmeas h hc).comp (continuous_const.sub continuous_id).measurable).smul hKmeas).aestronglyMeasurable
    exact ae_of_all _ fun y=>by
      change ‖marg h (x-y) • variantKernel α ρ χ y‖ ≤ _
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hm (x-y)) (norm_nonneg _)).trans_eq (by ring)
  have hfi := hi f A₁ hA₁ hf (fun y=>(hfM y).2)
  have hgi := hi g A₂ hA₂ hg (fun y=>(hgM y).2)
  have he (h : Phase→ℝ) : variantRieszField α ρ χ (fun _=>h) 0 x=
      ∫ y : Pos,marg h (x-y) • variantKernel α ρ χ y := by
    unfold variantRieszField RieszChaos.spatialDensity marg
    rw [←integral_sub_left_eq_self (fun y : Pos=>(∫ v : Pos,h (y,v)) • variantKernel α ρ χ (x-y)) volume x]
    simp only [sub_sub_cancel]
  rw [he,he,←integral_sub hfi hgi]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _≤∫ y : Pos,(D*δ)*(‖variantKernel α ρ χ y‖*w1PosWeight (x-y)) := by
      apply integral_mono (hfi.sub hgi).norm ((hKint α ρ χ hχ hα hρ x).1.const_mul _)
      intro y
      change ‖marg f (x-y) • variantKernel α ρ χ y-marg g (x-y) • variantKernel α ρ χ y‖≤_
      rw [←sub_smul,norm_smul]
      exact (mul_le_mul_of_nonneg_right (hMdiff (x-y)) (norm_nonneg _)).trans_eq (by ring)
    _=(D*δ)*(∫ y : Pos,‖variantKernel α ρ χ y‖*w1PosWeight (x-y)) := integral_const_mul _ _
    _≤_ := (mul_le_mul_of_nonneg_left (hKint α ρ χ hχ hα hρ x).2 (mul_nonneg hD hδ)).trans_eq (by ring)

end RieszChaos.ProofsB
