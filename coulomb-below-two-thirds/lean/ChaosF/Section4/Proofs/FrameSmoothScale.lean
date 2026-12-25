module
public import ChaosF.Section4.Proofs.FrameSmoothUnit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped RealInnerProductSpace

noncomputable def frameSmoothScale (ρ : ℝ) (G : Pos→Pos) : Pos→Pos :=
  fun x=>(ρ^2)⁻¹ • G (ρ⁻¹ • x)

/-- The actual soft Coulomb kernel has this exact scale covariance. -/
theorem frame_core_rescale (ζ : ℝ→ℝ) {ε ρ : ℝ} (hε : 0<ε) (hρ : 0<ρ) (x : Pos) :
    coreForce ζ ε x=frameSmoothScale ρ (coreForce ζ (ε/ρ)) x := by
  by_cases hx : x=0
  · subst x
    simp [coreForce,frameSmoothScale]
  have hxr : ρ⁻¹ • x≠0 := smul_ne_zero (inv_ne_zero hρ.ne') hx
  have hR := norm_ne_zero_iff.2 hx
  have he : ‖ρ⁻¹ • x‖/(ε/ρ)=‖x‖/ε := by rw [tr_norm_scale ρ hρ]; field_simp
  rw [frameSmoothScale,coreForce,coreForce,if_neg hx,if_neg hxr,he,tr_norm_scale ρ hρ]
  rw [xt_rpow_neg_two hε,xt_rpow_neg_two (div_pos hε hρ)]
  simp only [smul_smul]
  congr 1
  field_simp

/-- Homogeneity of the derivative bounds under the unit-scale dilation. -/
theorem frame_smooth_scale_bounds {G : Pos→Pos} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (B : ℕ→ℝ) (hB : ∀ j x,‖iteratedFDeriv ℝ j G x‖≤B j*(1+‖x‖)^(-(2+(j:ℝ))))
    {ρ : ℝ} (hρ : 0<ρ) (j : ℕ) (x : Pos) :
    ‖iteratedFDeriv ℝ j (frameSmoothScale ρ G) x‖≤B j*(ρ+‖x‖)^(-(2+(j:ℝ))) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos=>G (ρ⁻¹ • x)) := hG.comp (tr_scale_smooth ρ)
  have h1 : iteratedFDeriv ℝ j (fun x=>(ρ^2)⁻¹ • G (ρ⁻¹ • x)) x =
      (ρ^2)⁻¹ • iteratedFDeriv ℝ j (fun x=>G (ρ⁻¹ • x)) x :=
    iteratedFDeriv_const_smul_apply' (hc.contDiffAt.of_le (by simp))
  have h2 : iteratedFDeriv ℝ j (fun x : Pos=>G (ρ⁻¹ • x)) =
      fun x=>(ρ⁻¹)^j • iteratedFDeriv ℝ j G (ρ⁻¹ • x) :=
    iteratedFDeriv_comp_const_smul (ρ⁻¹) (hG.of_le (by simp))
  change ‖iteratedFDeriv ℝ j (fun x : Pos=>(ρ^2)⁻¹ • G (ρ⁻¹ • x)) x‖≤_
  rw [h1,h2,norm_smul,norm_smul,norm_pow,norm_inv,
    Real.norm_of_nonneg (by positivity : 0≤ρ^2),Real.norm_of_nonneg (by positivity : 0≤ρ⁻¹),
    tr_pow_nat (ρ+‖x‖) (by positivity)]
  have hb := hB j (ρ⁻¹ • x)
  rw [tr_norm_scale ρ hρ,tr_pow_nat (1+‖x‖/ρ) (by positivity)] at hb
  calc _ ≤ (ρ^2)⁻¹*((ρ⁻¹)^j*(B j*((1+‖x‖/ρ)^(2+j))⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
    _ = _ := tr_scale_alg ρ ‖x‖ (B j) j hρ (norm_nonneg x)

/-- The vanishing moment identities are invariant under simultaneous
dilation of the core and of the smoothed force. -/
theorem frame_smooth_scale_moments {D : Pos→Pos} {ρ : ℝ} (hρ : 0<ρ)
    (j : ℕ) (w : Fin j→Pos) (h : (∫ x,(∏ i,inner ℝ (w i) x) • D x)=0) :
    (∫ x,(∏ i,inner ℝ (w i) x) • frameSmoothScale ρ D x)=0 := by
  let F := fun x=>(∏ i,inner ℝ (w i) x) • D x
  have he (x : Pos) : (∏ i,inner ℝ (w i) x) • frameSmoothScale ρ D x =
      (ρ^j*(ρ^2)⁻¹) • F (ρ⁻¹ • x) := by
    simp only [frameSmoothScale,F,real_inner_smul_right,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,smul_smul]
    congr 1
    have hz : ρ^j*(ρ⁻¹)^j=1 := by rw [←mul_pow,mul_inv_cancel₀ hρ.ne',one_pow]
    calc _ = (∏ i,inner ℝ (w i) x)*(ρ^2)⁻¹ := rfl
      _ = _ := by rw [←one_mul ((∏ i,inner ℝ (w i) x)*(ρ^2)⁻¹),←hz]; ring
  simp_rw [he]
  rw [integral_smul,Measure.integral_comp_smul,show (∫ x,F x)=0 from h,smul_zero,smul_zero]

/-- The unit construction gives the full smoothed force at every
positive radius at least as large as the core radius. -/
theorem frame_smoothed_scale {ζ : ℝ→ℝ} {ε ρ : ℝ} (hε : 0<ε) (hρ : 0<ρ)
    {B : ℕ→ℝ} {G : Pos→Pos} (hG : IsSmoothed B (coreForce ζ (ε/ρ)) 1 G) :
    IsSmoothed B (coreForce ζ ε) ρ (frameSmoothScale ρ G) := by
  refine ⟨(hG.smooth.comp (tr_scale_smooth ρ)).const_smul _,?_,?_,
    frame_smooth_scale_bounds hG.smooth B hG.bounds hρ,?_⟩
  · obtain ⟨g,hg⟩ := hG.radial
    refine ⟨fun r=>(ρ^2)⁻¹*g (r/ρ)*ρ⁻¹,fun x=>?_⟩
    rw [frameSmoothScale,hg,tr_norm_scale ρ hρ,smul_smul,smul_smul]
  · intro x hx
    have hm : 1≤‖ρ⁻¹ • x‖ := by rw [tr_norm_scale ρ hρ,le_div_iff₀ hρ,one_mul]; exact hx
    have hx0 : x≠0 := by intro he; rw [he,norm_zero] at hx; linarith
    rw [frameSmoothScale,hG.outside _ hm]
    change (ρ^2)⁻¹ • trT (ρ⁻¹ • x)=trT x
    rw [trT_smul (ρ⁻¹) (inv_pos.mpr hρ) x hx0,smul_smul]
    simp [inv_pow,hρ.ne']
  · intro j hj w
    have he (x : Pos) : coreForce ζ ε x-frameSmoothScale ρ G x=
      frameSmoothScale ρ (fun y=>coreForce ζ (ε/ρ) y-G y) x := by
      rw [frame_core_rescale ζ hε hρ x]
      unfold frameSmoothScale
      rw [smul_sub]
    simp_rw [he]
    exact frame_smooth_scale_moments hρ j w (hG.moments j hj w)

theorem frame_smoothed_exists_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) :
    ∃ (Bs : ℕ → ℝ) (N₀ : ℕ), ∀ β, BetaRange β → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∃ Kt : Pos → Pos, IsSmoothed Bs (coreForce ζ (coreRadius β N)) (scRho N) Kt := by
  obtain ⟨B,hB,hunit⟩ := frame_smooth_unit
  refine ⟨B,2,fun β hβ N _ hN=>?_⟩
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hn0 : 0<(N:ℝ) := by linarith
  have hε : 0<coreRadius β N := Real.rpow_pos_of_pos hn0 _
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn0 _
  have hεR : coreRadius β N≤scRho N := by
    unfold coreRadius scRho powScale
    apply Real.rpow_le_rpow_of_exponent_le hn
    have hb := hβ.1
    norm_num [eta] at *
    linarith
  obtain ⟨G,hG⟩ := hunit ζ hζ (coreRadius β N/scRho N) (div_pos hε hρ) ((div_le_one hρ).mpr hεR)
  exact ⟨frameSmoothScale (scRho N) G,frame_smoothed_scale hε hρ hG⟩

end ChaosF.Proofs
