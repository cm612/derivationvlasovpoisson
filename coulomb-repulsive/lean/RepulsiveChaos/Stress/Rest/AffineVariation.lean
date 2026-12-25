module
public import RepulsiveChaos.Stress.Rest.CorrectionFTC
public import RepulsiveChaos.Stress.Rest.RetainedSplit
public import RepulsiveChaos.Fast.Count.Basic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal
open StressChord

/-- The evaluation of the velocity coefficient against a fixed chord vector. -/
noncomputable def frozenAffine {n : ℕ} (a : StressPaths n) (H τ : ℝ) (b : Frame) (i j : Fin n)
    (E : ℝ → Pos) : ℝ :=
  stressPsi (scaledW a H τ i j) * ∫ u in Icc (0:ℝ) 1,
    fderiv ℝ velocityWeight (Vu a H τ i j u-frameVec b) (E u)

noncomputable def frozenAffineDeriv {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ)
    (b : Frame) (i j : Fin n) (E : ℝ → Pos) : ℝ :=
  fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i-scaledAccel p a H τ j) *
      (∫ u in Icc (0:ℝ) 1, fderiv ℝ velocityWeight (Vu a H τ i j u-frameVec b) (E u)) +
    stressPsi (scaledW a H τ i j) * ∫ u in Icc (0:ℝ) 1,
      fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u-frameVec b)
        (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)) (E u)

noncomputable def affineStateInner (b : Frame) (E : ℝ → Pos) (q : (Pos × Pos) × ℝ) : ℝ :=
  fderiv ℝ velocityWeight (chord q.2 q.1.1 q.1.2-frameVec b) (E q.2)

theorem affineStateInner_smooth (b : Frame) {E : ℝ → Pos} (hE : ContDiff ℝ 1 E) :
    ContDiff ℝ 1 (affineStateInner b E) := by
  have hχ : ContDiff ℝ 1 (fderiv ℝ velocityWeight) := vw_cd1.of_le (by simp)
  have hV : ContDiff ℝ 1 (fun q : (Pos × Pos) × ℝ => chord q.2 q.1.1 q.1.2-frameVec b) := by
    unfold chord; fun_prop
  exact (hχ.comp hV).clm_apply (hE.comp contDiff_snd)

theorem affineStateInner_directional (b : Frame) {E : ℝ → Pos} (hE : ContDiff ℝ 1 E)
    (vi vj ai aj : Pos) (u : ℝ) :
    fderiv ℝ (fun z : Pos × Pos => affineStateInner b E (z,u)) (vi,vj) (ai,aj) =
      fderiv ℝ (fderiv ℝ velocityWeight) (chord u vi vj-frameVec b) (chord u ai aj) (E u) := by
  let z : ℝ → Pos × Pos := fun t => (vi+t • ai,vj+t • aj)
  have hvi : HasDerivAt (fun t : ℝ => vi+t • ai) ai 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const ai).const_add vi
  have hvj : HasDerivAt (fun t : ℝ => vj+t • aj) aj 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const aj).const_add vj
  have hz : HasDerivAt z (ai,aj) 0 := hvi.prodMk hvj
  have hf : ContDiff ℝ 1 (fun z : Pos × Pos => affineStateInner b E (z,u)) :=
    (affineStateInner_smooth b hE).comp (contDiff_prodMk_left u)
  have h1 := ((hf.differentiable (by simp) (z 0)).hasFDerivAt).comp_hasDerivAt 0 hz
  have hV : HasDerivAt (fun t => chord u (z t).1 (z t).2-frameVec b) (chord u ai aj) 0 := by
    unfold z chord
    exact ((hvj.const_smul (1-u)).add (hvi.const_smul u)).sub_const _
  have hC := (fderiv_vw_hasFDerivAt (chord u (z 0).1 (z 0).2-frameVec b)).comp_hasDerivAt 0 hV
  have h2 := hC.clm_apply (hasDerivAt_const (0:ℝ) (E u))
  have he := h1.unique h2
  simpa [z,affineStateInner] using he

theorem frozenAffine_ac_deriv {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (b : Frame) (i j : Fin n) {E : ℝ → Pos}
    (hE : ContDiff ℝ 1 E) :
    AbsolutelyContinuousOnInterval (fun τ => frozenAffine a H τ b i j E) 0 (H*s) ∧
      ∀ᵐ τ, τ ∈ Ioo 0 (H*s) → HasDerivAt (fun τ => frozenAffine a H τ b i j E)
        (frozenAffineDeriv p a H τ b i j E) τ := by
  have ht := mul_nonneg (speedScale_pos hH).le hs.1
  obtain ⟨hi,hi',_,_,_⟩ := path_regularity p a ha hH hs i
  obtain ⟨hj,hj',_,_,_⟩ := path_regularity p a ha hH hs j
  have hz := ac_prod ht hi hj
  have hIntAC := ac_parametric_integral (affineStateInner_smooth b hE) ht hz
  have hψ : ContDiff ℝ 1 stressPsi := stressPsi_facts.1.of_le (by simp)
  have hψAC := ac_comp_contDiffOn isOpen_univ hψ.contDiffOn ht (hi.sub hj) (fun _ _ => mem_univ _)
  constructor
  · exact hψAC.mul hIntAC
  · filter_upwards [hi',hj'] with τ hvi hvj hτ
    have hd : HasDerivAt (fun t => (scaledV a H t i, scaledV a H t j)) (scaledAccel p a H τ i, scaledAccel p a H τ j) τ :=
      (hvi hτ).prodMk (hvj hτ)
    have hW' := (hvi hτ).sub (hvj hτ)
    have hψ' := ((stressPsi_facts.1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt τ hW'
    have hInt := hasDerivAt_parametric_integral (affineStateInner_smooth b hE) hd
    simp_rw [affineStateInner_directional b hE] at hInt
    exact hψ'.mul hInt

theorem frozenAffineDeriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (b : Frame) (i j : Fin n)
      (E : ℝ → Pos), ContDiff ℝ 1 E → (∀ u ∈ Icc (0:ℝ) 1, ‖E u‖ ≤ 1) →
      |frozenAffineDeriv p a H τ b i j E| ≤ C * ind11 a H τ i j * accelSum p a H τ i j * thetaW a H b i j τ := by
  obtain ⟨K,hK0,hK⟩ := vw_const
  obtain ⟨Cψ,hCψ0,hCψ⟩ := stressPsi_facts.2.2.2.2.2
  refine ⟨K+Cψ,by positivity,?_⟩
  intro n p a H τ b i j E hE hE1
  let V := fun u => Vu a H τ i j u-frameVec b
  let Θ := fun u => velocityWeight (V u)*(1+‖V u‖)
  let A := fun u => chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)
  let L := accelSum p a H τ i j
  have hL : 0 ≤ L := by unfold L accelSum; positivity
  have hV : Continuous V := by unfold V Vu chord; fun_prop
  have hΘ : Continuous Θ := (velocityWeight_continuous.comp hV).mul (continuous_const.add hV.norm)
  have hΘI : IntegrableOn Θ (Icc (0:ℝ) 1) volume := hΘ.continuousOn.integrableOn_Icc
  have hΘ0 : 0 ≤ thetaW a H b i j τ := thetaW_nonneg a H b i j τ
  have hΘ' (u : ℝ) : velocityWeight (V u) ≤ Θ u :=
    le_mul_of_one_le_right (velocityWeight_nonneg _) (by linarith [norm_nonneg (V u)])
  have hA (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖A u‖ ≤ L := by
    have h := chord_norm_le u hu (scaledAccel p a H τ i) (scaledAccel p a H τ j)
    unfold L accelSum
    exact h.trans (by nlinarith [mul_le_of_le_one_left (norm_nonneg (scaledAccel p a H τ j)) (show 1-u ≤ 1 by linarith [hu.1]),
      mul_le_of_le_one_left (norm_nonneg (scaledAccel p a H τ i)) hu.2])
  have hI1 : |∫ u in Icc (0:ℝ) 1,fderiv ℝ velocityWeight (V u) (E u)| ≤ thetaW a H b i j τ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hΘI ((ae_restrict_mem measurableSet_Icc).mono (fun u hu => by
      calc
        _ ≤ ‖fderiv ℝ velocityWeight (V u)‖ * ‖E u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ velocityWeight (V u) * ‖E u‖ := mul_le_mul_of_nonneg_right (velocityWeight_facts.2.2.1 (V u)) (norm_nonneg _)
        _ ≤ velocityWeight (V u) := mul_le_of_le_one_right (velocityWeight_nonneg _) (hE1 u hu)
        _ ≤ Θ u := hΘ' u))
  have hI2 : |∫ u in Icc (0:ℝ) 1,fderiv ℝ (fderiv ℝ velocityWeight) (V u) (A u) (E u)| ≤
      K*L*thetaW a H b i j τ := by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le (hΘI.const_mul (K*L)) ((ae_restrict_mem measurableSet_Icc).mono (fun u hu => by
      have h0 := (hK (V u)).1 (A u) (E u)
      have h1 := h0.trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hK0 (velocityWeight_nonneg _)) (norm_nonneg _)) (hE1 u hu))
      calc
        _ ≤ K*velocityWeight (V u)*L := h1.trans (mul_le_mul_of_nonneg_left (hA u hu) (mul_nonneg hK0 (velocityWeight_nonneg _)))
        _ = K*L*velocityWeight (V u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hΘ' u) (by positivity)))
    rwa [integral_const_mul] at h
  have hψ0 := (stressPsi_facts.2.1 (scaledW a H τ i j)).1
  have hψi : stressPsi (scaledW a H τ i j) ≤ ind11 a H τ i j := psi_le_ind _
  have hind : 0 ≤ ind11 a H τ i j := by unfold ind11; split <;> norm_num
  have hder : |fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i-scaledAccel p a H τ j)| ≤
      Cψ*ind11 a H τ i j*L := by
    by_cases he : ‖scaledW a H τ i j‖ ≤ 11
    · rw [show ind11 a H τ i j = 1 by simp [ind11,he],mul_one,← Real.norm_eq_abs]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hCψ _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hCψ0)
    · have hh := stressPsi_facts.2.2.2.2.1 (scaledW a H τ i j) (le_of_lt (lt_of_not_ge he))
      simp [hh,ind11,he]
  unfold frozenAffineDeriv
  calc
    _ ≤ _ := abs_add_le _ _
    _ = |fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i-scaledAccel p a H τ j)| *
        |∫ u in Icc (0:ℝ) 1, fderiv ℝ velocityWeight (V u) (E u)| +
        stressPsi (scaledW a H τ i j) *
        |∫ u in Icc (0:ℝ) 1, fderiv ℝ (fderiv ℝ velocityWeight) (V u) (A u) (E u)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hψ0]
    _ ≤ Cψ*ind11 a H τ i j*L*thetaW a H b i j τ + ind11 a H τ i j*(K*L*thetaW a H b i j τ) :=
      add_le_add (mul_le_mul hder hI1 (abs_nonneg _) (by positivity))
        (mul_le_mul hψi hI2 (abs_nonneg _) hind)
    _ = _ := by ring

theorem affine_endpoint_difference {n : ℕ} (a : StressPaths n) (H τ : ℝ) (b : Frame) (i j : Fin n)
    {E F : ℝ → Pos} (hE : Continuous E) (hF : Continuous F) (hW : ‖scaledW a H τ i j‖ ≤ 1) :
    |frozenAffine a H τ b i j E - frozenAffine a H τ b i j F| ≤
      Real.exp 1 * frameChi a H τ b i * ∫ u in Icc (0:ℝ) 1, ‖E u-F u‖ := by
  let V := fun u => Vu a H τ i j u-frameVec b
  have hV : Continuous V := by unfold V Vu chord; fun_prop
  have hC := vw_cd1.continuous.comp hV
  have hEI : IntegrableOn (fun u => fderiv ℝ velocityWeight (V u) (E u)) (Icc (0:ℝ) 1) volume :=
    (hC.clm_apply hE).continuousOn.integrableOn_Icc
  have hFI : IntegrableOn (fun u => fderiv ℝ velocityWeight (V u) (F u)) (Icc (0:ℝ) 1) volume :=
    (hC.clm_apply hF).continuousOn.integrableOn_Icc
  have hχ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      velocityWeight (V u) ≤ Real.exp 1 * frameChi a H τ b i := by
    unfold V Vu frameChi
    rw [chord_swap]
    have he : ‖scaledV a H τ j-scaledV a H τ i‖ ≤ 1 := by rw [norm_sub_rev]; exact hW
    exact (harnack_chord _ _ _ (1-u) (by linarith [hu.2]) (by linarith [hu.1])).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (velocityWeight_nonneg _))
  have hD : IntegrableOn (fun u => Real.exp 1 * frameChi a H τ b i * ‖E u-F u‖) (Icc (0:ℝ) 1) volume :=
    (continuous_const.mul (hE.sub hF).norm).continuousOn.integrableOn_Icc
  have hbound : |∫ u in Icc (0:ℝ) 1,
        fderiv ℝ velocityWeight (V u) (E u)-fderiv ℝ velocityWeight (V u) (F u)| ≤
      Real.exp 1 * frameChi a H τ b i * ∫ u in Icc (0:ℝ) 1,‖E u-F u‖ := by
    rw [← Real.norm_eq_abs,← integral_const_mul]
    exact norm_integral_le_of_norm_le hD ((ae_restrict_mem measurableSet_Icc).mono (fun u hu => by
      rw [← map_sub]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (velocityWeight_facts.2.2.1 _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (hχ u hu) (norm_nonneg _))))
  unfold frozenAffine
  rw [← mul_sub,← integral_sub hEI hFI,abs_mul,abs_of_nonneg (stressPsi_facts.2.1 _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (stressPsi_facts.2.1 _).2).trans hbound

theorem frozenAffine_time_variation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ (b : Frame) (i j : Fin n)
      {E : ℝ → Pos}, ContDiff ℝ 1 E → (∀ u ∈ Icc (0:ℝ) 1, ‖E u‖ ≤ 1) →
      ∀ x y, 0 ≤ x → x ≤ y → y ≤ H*s →
      |frozenAffine a H y b i j E - frozenAffine a H x b i j E| ≤
        C * ∫ τ in Icc x y, ind11 a H τ i j * accelSum p a H τ i j * thetaW a H b i j τ := by
  obtain ⟨C,hC,hbound⟩ := frozenAffineDeriv_bound
  refine ⟨C,hC,?_⟩
  intro n p a ha H s hH hs b i j E hE hE1 x y hx hxy hy
  have ht := mul_nonneg (speedScale_pos hH).le hs.1
  obtain ⟨hAC,hd⟩ := frozenAffine_ac_deriv p a ha hH hs b i j hE
  obtain ⟨hi,hFTC⟩ := ac_ftc_subinterval ht hAC hd
  have hA := (scaledAccel_intervalIntegrable p a ha hH hs i).norm.add (scaledAccel_intervalIntegrable p a ha hH hs j).norm
  have hΘ := thetaW_cont p a ha hH hs b i j
  have hI : IntervalIntegrable (fun τ => accelSum p a H τ i j * thetaW a H b i j τ) volume 0 (H*s) :=
    hA.mul_continuousOn (by rwa [uIcc_of_le ht])
  have hW : ContinuousOn (fun τ => ‖scaledW a H τ i j‖) (Icc 0 (H*s)) :=
    ((scaledV_cont p a ha hH hs i).sub (scaledV_cont p a ha hH hs j)).norm
  have hII := ind_le_intervalIntegrable (c := (11:ℝ)) ht hW hI
  have hMajor : IntegrableOn (fun τ => C*(ind11 a H τ i j * accelSum p a H τ i j * thetaW a H b i j τ))
      (Icc x y) volume := by
    have h : IntegrableOn (fun t => C * ((if ‖scaledW a H t i j‖ ≤ 11 then 1 else 0) * (accelSum p a H t i j * thetaW a H b i j t))) (Icc 0 (H*s)) volume :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hII).const_mul C
    refine (h.mono_set (Icc_subset_Icc hx hy)).congr_fun (fun t _ => ?_) measurableSet_Icc
    unfold ind11
    ring
  rw [hFTC x y hx hxy hy, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hMajor (Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs]
    exact (hbound p a H t b i j E hE hE1).trans_eq (by ring)))

theorem excursionVector_smooth {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (b : Frame) {φ : Space (d+1) → ℝ} (hφ : AdmissibleTest φ) (i j : Fin n) :
    ContDiff ℝ 1 (excursionVector a P H τ b φ i j) := by
  have hgrad : ContDiff ℝ 1 (gradient φ) := (gradient_contDiff hφ).of_le (by simp)
  have hZ : ContDiff ℝ 1 (fun u : ℝ => chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) := by
    unfold chord; fun_prop
  exact (contDiff_const.inner ℝ (hgrad.comp hZ)).smul contDiff_const

theorem i2Core_eq_frozenAffine {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (b : Frame) (φ : Space (d+1) → ℝ) (i j : Fin n) :
    i2Core a P H τ φ b i j = 2 * frozenAffine a H τ b i j (excursionVector a P H τ b φ i j) := by
  unfold i2Core frozenAffine
  simp only [excursionVector, map_smul, smul_eq_mul]
  have he : (∫ u in Icc (0:ℝ) 1, 2 * (fderiv ℝ velocityWeight (Vu a H τ i j u-frameVec b) (scaledN a H τ i j) *
        inner ℝ (frameP a P H τ i j) (gradient φ (Zu a P H τ b i j u)))) =
      2 * ∫ u in Icc (0:ℝ) 1, inner ℝ (frameP a P H τ i j) (gradient φ (Zu a P H τ b i j u)) *
        fderiv ℝ velocityWeight (Vu a H τ i j u-frameVec b) (scaledN a H τ i j) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by ring)
  rw [he]
  simp only [Zu]
  ring

theorem retained_i2_variation :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s rho : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ (P : CoordinateProj d) (c : FrameTests d), c.Valid →
      ∀ (i j : Fin n), i ≠ j → ∀ e : ℝ × ℝ, retainedExcursion a H s rho i j e →
      ∑ b ∈ c.frames, |i2Core a P H e.2 (c.test b) b i j - i2Core a P H e.1 (c.test b) b i j| ≤
        C₂ * (excursionAffine a P H c i j e +
          ∑ b ∈ c.frames, ∫ τ in Icc e.1 e.2, ind11 a H τ i j * accelSum p a H τ i j * thetaW a H b i j τ) := by
  obtain ⟨C,hC,hCbound⟩ := frozenAffine_time_variation
  refine ⟨2*(Real.exp 1+C)+1,by positivity,?_⟩
  intro n d p a ha H s rho hH hs P c hc i j hij e he
  let F := fun b : Frame => (∫ u in Icc (0:ℝ) 1,
    ‖excursionVector a P H e.2 b (c.test b) i j u-excursionVector a P H e.1 b (c.test b) i j u‖)
  let G := fun b : Frame => ∫ τ in Icc e.1 e.2,ind11 a H τ i j*accelSum p a H τ i j*thetaW a H b i j τ
  have hbnd (b : Frame) (hb : b ∈ c.frames) :
      |i2Core a P H e.2 (c.test b) b i j - i2Core a P H e.1 (c.test b) b i j| ≤
      2*Real.exp 1*min (frameChi a H e.1 b i) (frameChi a H e.2 b i)*F b+2*C*G b := by
    let E := fun u => excursionVector a P H e.1 b (c.test b) i j u
    let E' := fun u => excursionVector a P H e.2 b (c.test b) i j u
    have hE := excursionVector_smooth a P H e.1 b (hc b hb) i j
    have hE' := excursionVector_smooth a P H e.2 b (hc b hb) i j
    have hE1 : ∀ u ∈ Icc (0:ℝ) 1, ‖E u‖ ≤ 1 := fun u _ => FastProofs.excursionVector_norm_le_one a P H e.1 b _ (hc b hb) i j u
    have hE'1 : ∀ u ∈ Icc (0:ℝ) 1, ‖E' u‖ ≤ 1 := fun u _ => FastProofs.excursionVector_norm_le_one a P H e.2 b _ (hc b hb) i j u
    have hv1 := hCbound p a ha hH hs b i j hE hE1 e.1 e.2 he.1.1 he.1.2.1.le he.1.2.2.1
    have hv2 := hCbound p a ha hH hs b i j hE' hE'1 e.1 e.2 he.1.1 he.1.2.1.le he.1.2.2.1
    have hd1 := affine_endpoint_difference a H e.1 b i j hE'.continuous hE.continuous he.2.1
    have hd2 := affine_endpoint_difference a H e.2 b i j hE'.continuous hE.continuous he.2.2
    rw [i2Core_eq_frozenAffine a P H e.2 b (c.test b) i j,i2Core_eq_frozenAffine a P H e.1 b (c.test b) i j,
      ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    change 2*|frozenAffine a H e.2 b i j E'-frozenAffine a H e.1 b i j E| ≤ _
    by_cases hh : frameChi a H e.1 b i ≤ frameChi a H e.2 b i
    · rw [min_eq_left hh]
      have h := abs_sub_le (frozenAffine a H e.2 b i j E') (frozenAffine a H e.1 b i j E') (frozenAffine a H e.1 b i j E)
      have hh' := h.trans (add_le_add hv2 hd1)
      nlinarith [mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2)]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hh))]
      have h := abs_sub_le (frozenAffine a H e.2 b i j E') (frozenAffine a H e.2 b i j E) (frozenAffine a H e.1 b i j E)
      have hh' := h.trans (add_le_add hd2 hv1)
      nlinarith [mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2)]
  have hA0 : 0 ≤ excursionAffine a P H c i j e :=
    Finset.sum_nonneg (fun b hb => mul_nonneg (le_min (velocityWeight_nonneg _) (velocityWeight_nonneg _))
      (integral_nonneg (fun u => norm_nonneg _)))
  have hG0 : 0 ≤ ∑ b ∈ c.frames,G b := Finset.sum_nonneg (fun b hb => integral_nonneg (fun t => by
    have hind : 0 ≤ ind11 a H t i j := by unfold ind11; split <;> norm_num
    exact mul_nonneg (mul_nonneg hind (by unfold accelSum; positivity)) (thetaW_nonneg a H b i j t)))
  calc
    _ ≤ ∑ b ∈ c.frames, (2*Real.exp 1*min (frameChi a H e.1 b i) (frameChi a H e.2 b i)*F b+2*C*G b) :=
      Finset.sum_le_sum hbnd
    _ = 2*Real.exp 1*excursionAffine a P H c i j e+2*C*∑ b ∈ c.frames,G b := by
      unfold excursionAffine
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun b _ => by unfold F; ring)
    _ ≤ _ := by nlinarith [mul_nonneg hC hA0,mul_nonneg (Real.exp_nonneg 1) hG0]

end RepulsiveChaos.StressRest

