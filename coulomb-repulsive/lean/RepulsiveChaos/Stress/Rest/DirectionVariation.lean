module
public import RepulsiveChaos.Stress.Rest.RetainedSplit

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal
open StressChord

theorem direction_dist_nonneg_inner (v w : Pos) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hi : 0 ≤ inner ℝ v w) : ‖v-w‖ ≤ 2*crossNorm v w := by
  have hinner : inner ℝ v w ≤ 1 := by
    have h := real_inner_le_norm v w
    simpa [hv,hw] using h
  have he := norm_sub_sq_real v w
  rw [hv,hw] at he
  have hs : 0 ≤ 1-(inner ℝ v w)^2 := by nlinarith [mul_nonneg hi (sub_nonneg.mpr hinner)]
  have hx : (crossNorm v w)^2 = 1-(inner ℝ v w)^2 := by
    unfold crossNorm
    simp only [hv,hw,one_pow,one_mul]
    exact Real.sq_sqrt hs
  have hx0 : 0 ≤ crossNorm v w := Real.sqrt_nonneg _
  have hle : ‖v-w‖^2 ≤ (2*crossNorm v w)^2 := by nlinarith [mul_nonneg hi (sub_nonneg.mpr hinner)]
  nlinarith [norm_nonneg (v-w)]

theorem crossNorm_neg_right (v w : Pos) : crossNorm v (-w) = crossNorm v w := by
  unfold crossNorm
  rw [norm_neg,inner_neg_right]
  ring_nf

/-- General quadratic variation in a unit direction, modulo reversal of its sign. -/
theorem bilinear_direction_variation (B : Pos →L[ℝ] Pos →L[ℝ] ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hB : ∀ y x : Pos, |B y x| ≤ K*‖y‖*‖x‖)
    (v w : Pos) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |B v v-B w w| ≤ 4*K*crossNorm v w := by
  have hp (x : Pos) (hx : ‖x‖ = 1) (hi : 0 ≤ inner ℝ v x) : |B v v-B x x| ≤ 4*K*crossNorm v x := by
    have he : B v v-B x x = B v (v-x)+B (v-x) x := by
      rw [map_sub, map_sub]
      change B v v - B x x = (B v v - B v x) + (B v x - B x x)
      ring
    rw [he]
    have h1 := hB v (v-x)
    have h2 := hB (v-x) x
    rw [hv, mul_one] at h1
    rw [hx,mul_one] at h2
    have hh := direction_dist_nonneg_inner v x hv hx hi
    calc
      _ ≤ |B v (v-x)|+|B (v-x) x| := abs_add_le _ _
      _ ≤ 2*K*‖v-x‖ := by linarith
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hh hK]
  by_cases h : 0 ≤ inner ℝ v w
  · exact hp w hw h
  · have h' : 0 ≤ inner ℝ v (-w) := by rw [inner_neg_right]; linarith
    have hh := hp (-w) (by simpa using hw) h'
    simpa [crossNorm_neg_right] using hh

theorem i1Core_direction_variation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (c : FrameTests d),
      c.Valid → ∀ (i j : Fin n) (v w : Pos), ‖v‖ = 1 → ‖w‖ = 1 →
      ∑ b ∈ c.frames, |i1Core a P H τ (c.test b) b i j v-i1Core a P H τ (c.test b) b i j w| ≤
        C*crossNorm v w := by
  obtain ⟨K,hK,hvw⟩ := vw_const
  obtain ⟨C,hC,hframe⟩ := theta_frame_sum
  refine ⟨4*K*C,by positivity,?_⟩
  intro n d a P H τ c hc i j v w hv hw
  have hcross : 0 ≤ crossNorm v w := Real.sqrt_nonneg _
  have hp (b : Frame) (hb : b ∈ c.frames) : |i1Core a P H τ (c.test b) b i j v-i1Core a P H τ (c.test b) b i j w| ≤
      4*K*crossNorm v w*thetaW a H b i j τ := by
    let V := fun u => Vu a H τ i j u-frameVec b
    let U := fun u => Hu a P H τ b i j u
    let Z := fun u => Zu a P H τ b i j u
    let Θ := fun u => velocityWeight (V u)*(1+‖V u‖)
    let D := fun u => fderiv ℝ (fderiv ℝ velocityWeight) (V u)
    let G := fun u => inner ℝ (U u) (gradient (c.test b) (Z u))
    let f := fun u => D u v v*G u
    let g := fun u => D u w w*G u
    have hVc : Continuous V := by unfold V Vu chord; fun_prop
    have hUc : Continuous U := by unfold U Hu chord; fun_prop
    have hZc : Continuous Z := by unfold Z Zu chord; fun_prop
    have hΘc : Continuous Θ := (velocityWeight_continuous.comp hVc).mul (continuous_const.add hVc.norm)
    have hDc : Continuous D := vw_cd2.continuous.comp hVc
    have hGc : Continuous G := hUc.inner ((gradient_differentiable_of_contDiff (hc b hb).2.1).continuous.comp hZc)
    have hf : Continuous f := ((hDc.clm_apply continuous_const).clm_apply continuous_const).mul hGc
    have hg : Continuous g := ((hDc.clm_apply continuous_const).clm_apply continuous_const).mul hGc
    have hψ := (stressPsi_facts.2.1 (scaledW a H τ i j))
    change |stressPsi (scaledW a H τ i j)*(∫ u in Icc (0:ℝ) 1,f u) -
      stressPsi (scaledW a H τ i j)*(∫ u in Icc (0:ℝ) 1,g u)| ≤ _
    rw [← mul_sub,← integral_sub hf.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc,abs_mul,abs_of_nonneg hψ.1]
    have hbnd : ∀ u : ℝ, ‖f u-g u‖ ≤ 4*K*crossNorm v w*Θ u := by
      intro u
      have h := bilinear_direction_variation (D u) (K*velocityWeight (V u))
        (mul_nonneg hK (velocityWeight_nonneg _)) (fun x y => by simpa [D,Real.norm_eq_abs] using (hvw (V u)).1 x y)
        v w hv hw
      have hG := (abs_real_inner_le_norm (U u) (gradient (c.test b) (Z u))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_gradient_le (hc b hb) (Z u)))
      have hU : ‖U u‖ ≤ 1+‖V u‖ := by unfold U V; rw [Hu_eq]; simpa using (projection_norms P (Vu a H τ i j u-frameVec b) 1).2.2
      rw [Real.norm_eq_abs]
      change |D u v v*G u-D u w w*G u| ≤ _
      rw [← sub_mul,abs_mul]
      exact (mul_le_mul h (hG.trans hU) (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg hK (velocityWeight_nonneg _))) hcross)).trans_eq (by unfold Θ; ring)
    have hint : IntegrableOn Θ (Icc (0:ℝ) 1) volume := hΘc.continuousOn.integrableOn_Icc
    have hI := norm_integral_le_of_norm_le (hint.const_mul (4*K*crossNorm v w))
      (Eventually.of_forall hbnd)
    rw [integral_const_mul,Real.norm_eq_abs] at hI
    exact (mul_le_of_le_one_left (abs_nonneg _) hψ.2).trans hI
  calc
    _ ≤ ∑ b ∈ c.frames,4*K*crossNorm v w*thetaW a H b i j τ := Finset.sum_le_sum hp
    _ = 4*K*crossNorm v w*∑ b ∈ c.frames,thetaW a H b i j τ := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hframe a H c.frames i j τ).1 (by positivity)).trans_eq (by ring)

/-- B9b reduced to the FTC for the frozen-direction chord functional. -/
theorem retained_i1_variation_of_ftc :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s rho : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ (P : CoordinateProj d) (c : FrameTests d), c.Valid →
      ∀ (i j : Fin n), i ≠ j → ∀ e : ℝ × ℝ, retainedExcursion a H s rho i j e →
      (∀ b ∈ c.frames, |i1Core a P H e.2 (c.test b) b i j (scaledN a H e.1 i j) -
          i1Core a P H e.1 (c.test b) b i j (scaledN a H e.1 i j)| ≤
          ∫ τ in Icc e.1 e.2, |i1CoreDeriv p a P H τ (c.test b) b i j (scaledN a H e.1 i j)|) →
      ∑ b ∈ c.frames, |i1Core a P H e.2 (c.test b) b i j (scaledN a H e.2 i j) -
          i1Core a P H e.1 (c.test b) b i j (scaledN a H e.1 i j)| ≤
        C₁ * excursionDirection a H i j e +
          ∑ b ∈ c.frames, ∫ τ in Icc e.1 e.2, |i1CoreDeriv p a P H τ (c.test b) b i j (scaledN a H e.1 i j)| := by
  obtain ⟨C,hC,hdir⟩ := i1Core_direction_variation
  refine ⟨C+1,by linarith,?_⟩
  intro n d p a ha H s rho hH hs P c hc i j hij e he hFTC
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  have he1 : e.1 ∈ Icc 0 (H*s) := ⟨he.1.1,he.1.2.1.le.trans he.1.2.2.1⟩
  have he2 : e.2 ∈ Icc 0 (H*s) := ⟨he.1.1.trans he.1.2.1.le,he.1.2.2.1⟩
  have hunit (t : ℝ) (ht : t ∈ Icc 0 (H*s)) : ‖scaledN a H t i j‖ = 1 :=
    norm_relN_eq_one a (t/H) i j (ha.distinct _ (map_time_mem hH1 hs ht) i j hij).ne'
  have hh := hdir a P H e.2 c hc i j (scaledN a H e.2 i j) (scaledN a H e.1 i j) (hunit _ he2) (hunit _ he1)
  have hsym : crossNorm (scaledN a H e.2 i j) (scaledN a H e.1 i j) = excursionDirection a H i j e := by
    unfold crossNorm excursionDirection
    congr 1
    rw [real_inner_comm]
    ring
  rw [hsym] at hh
  have hD0 : 0 ≤ excursionDirection a H i j e := Real.sqrt_nonneg _
  calc
    _ ≤ ∑ b ∈ c.frames, (|i1Core a P H e.2 (c.test b) b i j (scaledN a H e.2 i j) -
        i1Core a P H e.2 (c.test b) b i j (scaledN a H e.1 i j)| +
        |i1Core a P H e.2 (c.test b) b i j (scaledN a H e.1 i j) -
        i1Core a P H e.1 (c.test b) b i j (scaledN a H e.1 i j)|) := by
      exact Finset.sum_le_sum (fun b _ => abs_sub_le _ _ _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hh.trans (mul_le_mul_of_nonneg_right (by linarith) hD0)) (Finset.sum_le_sum hFTC)

end RepulsiveChaos.StressRest
