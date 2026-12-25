module

public import RieszChaos.ProofsB.VariantSub.WeightedVariantKernel

/-! # Uniform convergence of the force on a bounded set of phase profiles -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set Metric MeasureTheory CoulombCutoff
open scoped Topology

set_option maxHeartbeats 800000 in
theorem variant_fixed_profile_kernel_stability (a r : ℕ→ℝ) {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (ha : Tendsto a atTop (𝓝 2)) (hr : Tendsto r atTop (𝓝 0))
    (ha₂ : ∀ᶠ n in atTop,1<a n ∧ a n ≤ 2) (hr₀ : ∀ᶠ n in atTop,0 ≤ r n) :
    ∃ ε : ℕ→ℝ,Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ (f : Phase→ℝ),Continuous f →
        ∀ A : ℝ,0≤A→(∀ z,‖f z‖≤A*(japaneseBracket z^10)⁻¹) →
        ∀ x : Pos,‖variantRieszField (a n) (r n) χ (fun _=>f) 0 x-
          rieszField 2 (fun _=>f) 0 x‖≤A*ε n := by
  let I := ∫ v : Pos,w1PosWeight v
  have hI : 0≤I := integral_nonneg w1_pos_weight_nonneg
  let e (n : ℕ) := ∫ z in ball (0:Pos) 1,‖variantKernel (a n) (r n) χ z-rieszKernel 2 z‖
  let ε (n : ℕ) := (256*I)*e n+(256*I^2)*(2-a n)
  refine ⟨ε,?_,?_⟩
  · simpa only [ε,e,mul_zero,sub_self,add_zero] using
      ((variant_kernel_local_convergence a r hχ ha hr ha₂ hr₀).const_mul (256*I)).add
        (((tendsto_const_nhds (x:=(2:ℝ))).sub ha).const_mul (256*I^2))
  obtain ⟨C,hC,hK⟩ := variant_weighted_kernel_integral
  obtain ⟨C₀,hC₀,hCoul⟩ := w1_weighted_kernel_integral
  filter_upwards [ha₂,hr₀,hr.eventually (eventually_lt_nhds (by norm_num : 0<(1:ℝ)/2))]
    with n hn hnr hnr'
  intro f hf A hA hfb x
  let g (y : Pos) := spatialDensity (fun _=>f) 0 (x-y)
  have hgBd (y : Pos) : ‖g y‖≤(256*A*I)*w1PosWeight (x-y) := by
    have he (v : Pos) : ‖f (x-y,v)‖≤(256*A*w1PosWeight (x-y))*w1PosWeight v :=
      (hfb (x-y,v)).trans ((mul_le_mul_of_nonneg_left (w1_phase_weight_product (x-y) v) hA).trans_eq (by ring))
    change ‖∫ v : Pos,f (x-y,v)‖≤_
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _=>norm_nonneg _) (w1_pos_weight_integrable.const_mul _) (ae_of_all _ he)).trans_eq
      (by rw [integral_const_mul]; dsimp [I]; ring))
  have hgc : Continuous g := by
    apply continuous_of_dominated (bound:=fun v=>256*A*w1PosWeight v)
    · exact fun y=>(hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro y
      exact ae_of_all _ fun v=> (hfb (x-y,v)).trans (by
        have h := mul_le_mul_of_nonneg_left (w1_phase_weight_product (x-y) v) hA
        calc
          _ ≤ _ := h
          _ = 256*A*w1PosWeight (x-y)*w1PosWeight v := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (by positivity) (w1_pos_weight_le_one _)) (w1_pos_weight_nonneg _))
    · exact w1_pos_weight_integrable.const_mul _
    · exact ae_of_all _ fun v=>hf.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
  have hWi := w1_pos_weight_integrable.comp_sub_left x
  have hgi : Integrable g := (hWi.const_mul (256*A*I)).mono' hgc.aestronglyMeasurable (ae_of_all _ hgBd)
  have hGint : (∫ y,‖g y‖)≤256*I^2*A := by
    calc
      _ ≤ ∫ y : Pos,(256*A*I)*w1PosWeight (x-y) :=
        integral_mono hgi.norm (hWi.const_mul _) hgBd
      _ = _ := by rw [integral_const_mul,integral_sub_left_eq_self]; dsimp [I]; ring
  have hB : ∀ y,‖g y‖≤256*A*I :=
    fun y=>(hgBd y).trans (mul_le_of_le_one_right (by positivity) (w1_pos_weight_le_one _))
  have hE := variant_weighted_convolution_error hχ hn.1 hn.2 hnr hnr'.le
    (show 0≤256*A*I by positivity) g hgi hB
  obtain ⟨hKm,hkb⟩ := hK hχ hn.1 hn.2 hnr
  have hVi : Integrable (fun y=>g y • variantKernel (a n) (r n) χ y) :=
    ((hkb x).1.const_mul (256*A*I)).mono' (hgc.aestronglyMeasurable.smul hKm.aestronglyMeasurable)
      (ae_of_all _ fun y=>by
        change ‖g y • variantKernel (a n) (r n) χ y‖≤_
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_right (hgBd y) (norm_nonneg _)).trans_eq (by ring))
  have hEq (y : Pos) : rieszKernel 2 y=CoulombCutoff.coulombKernel 1 y := by
    rw [show rieszKernel 2 y=RieszChaos.coulombKernel y from rfl,coulombKernel_eq_inv_cube]
    simp [CoulombCutoff.coulombKernel]
  have hCi : Integrable (fun y=>g y • rieszKernel 2 y) :=
    ((hCoul x).1.const_mul (256*A*I)).mono'
      (hgc.aestronglyMeasurable.smul (measurable_rieszKernel 2).aestronglyMeasurable)
      (ae_of_all _ fun y=>by
        change ‖g y • rieszKernel 2 y‖≤_
        rw [norm_smul,hEq]
        exact (mul_le_mul_of_nonneg_right (hgBd y) (norm_nonneg _)).trans_eq (by ring))
  have hV : variantRieszField (a n) (r n) χ (fun _=>f) 0 x =
      ∫ y : Pos,g y • variantKernel (a n) (r n) χ y := by
    unfold variantRieszField
    rw [←integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_cancel]
    rfl
  have hR : rieszField 2 (fun _=>f) 0 x = ∫ y : Pos,g y • rieszKernel 2 y := by
    unfold rieszField
    rw [←integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_cancel]
    rfl
  rw [hV,hR,←integral_sub hVi hCi]
  simp_rw [←smul_sub]
  refine hE.trans ?_
  change (256*A*I)*e n+(2-a n)*∫ y,‖g y‖ ≤ A*ε n
  have hle := mul_le_mul_of_nonneg_left hGint (sub_nonneg.mpr hn.2)
  exact (add_le_add le_rfl hle).trans_eq (by dsimp [ε] <;> ring)

end RieszChaos.ProofsB
