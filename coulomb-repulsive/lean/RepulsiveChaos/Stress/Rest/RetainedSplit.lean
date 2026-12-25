module
public import RepulsiveChaos.Stress.Chord.CorrectionBudgets
public import RepulsiveChaos.Stress.Chord.CorrectionLocal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal
open StressChord
section
variable {n d : ℕ}
noncomputable def i1Core (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (φ : Space (d + 1) → ℝ) (b : Frame)
    (i j : Fin n) (n₀ : Pos) : ℝ :=
  stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1,
    fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b) n₀ n₀ *
      inner ℝ (Hu a P H τ b i j u) (gradient φ (Zu a P H τ b i j u))

/-- `I2 = 2 ψ(W) ∫_u Dχ(V_u - b)[n] ⟨(0,Pn), ∇φ(Z_u)⟩ du` (second part; `n` is the true direction). -/
noncomputable def i2Core (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (φ : Space (d + 1) → ℝ) (b : Frame)
    (i j : Fin n) : ℝ :=
  stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1,
    2 * (fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
      inner ℝ (frameP a P H τ i j) (gradient φ (Zu a P H τ b i j u)))

/-- Explicit `τ`-derivative of `i1Core` (chain rule, `n₀` fixed): `ψ'[W'] ∫ … + ψ ∫ (D³χ[V_u'][n₀,n₀] ⟨h_u,∇φ⟩ +
D²χ[n₀,n₀] (⟨(0,P V_u'),∇φ⟩ + quad_φ(Z_u; h_u)))`. -/
noncomputable def i1CoreDeriv (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) (n₀ : Pos) : ℝ :=
  fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) *
      (∫ u in Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b) n₀ n₀ *
        inner ℝ (Hu a P H τ b i j u) (gradient φ (Zu a P H τ b i j u))) +
    stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1,
      (fderiv ℝ (fun w : Pos => fderiv ℝ (fderiv ℝ velocityWeight) w n₀ n₀) (Vu a H τ i j u - frameVec b)
          (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)) *
        inner ℝ (Hu a P H τ b i j u) (gradient φ (Zu a P H τ b i j u)) +
       fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b) n₀ n₀ *
        (inner ℝ (accelVec P (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)))
            (gradient φ (Zu a P H τ b i j u)) + chordK a P H τ b φ i j u))

/-- Majorant of `|i1CoreDeriv|` (uniform in unit `n₀`) and of the `I2`-weight variation:
`1_{‖W‖≤11} (|V_i'|+|V_j'|) Θ_ij + ψ ∫ χ_u K_u`; `ell * (…) 1_{r ≤ 1}` has integral `∫ remB + remA`. -/
noncomputable def frozenMajorant (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (b : Frame) (i j : Fin n) : ℝ :=
  ind11 a H τ i j * accelSum p a H τ i j * thetaW a H b i j τ +
    stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1, chiU a H b i j u τ * chordK a P H τ b φ i j u


theorem Hu_eq (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (i j : Fin n) (u : ℝ) :
    Hu a P H τ b i j u = spaceTimeVector 1 (projection P (Vu a H τ i j u-frameVec b)) := by
  have he : Vu a H τ i j u-frameVec b =
      chord u (scaledV a H τ i-frameVec b) (scaledV a H τ j-frameVec b) := by
    unfold Vu chord
    module
  rw [he,(spaceTimeVector_linear P u _ _).2]
  rfl


/-- Correctly scoped B9a: the frame test is admissible on c.frames.
The blueprint's unconstrained b is a statement issue (see REPORTS). -/
theorem correctionIntegrand_split_of_mem (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (c : FrameTests d) (b : Frame)
    (i j : Fin n) (hc : c.Valid) (hb : b ∈ c.frames) :
    correctionIntegrand a P H τ c b i j =
      i1Core a P H τ (c.test b) b i j (scaledN a H τ i j) + i2Core a P H τ (c.test b) b i j := by
  let v := fun u => Vu a H τ i j u-frameVec b
  let z := fun u => Zu a P H τ b i j u
  let h := fun u => Hu a P H τ b i j u
  let n := scaledN a H τ i j
  let f := fun u => fderiv ℝ (fderiv ℝ velocityWeight) (v u) n n *
    inner ℝ (h u) (gradient (c.test b) (z u))
  let g := fun u => 2*(fderiv ℝ velocityWeight (v u) n *
    inner ℝ (frameP a P H τ i j) (gradient (c.test b) (z u)))
  have hv : Continuous v := by unfold v Vu chord; fun_prop
  have hz : Continuous z := by unfold z Zu chord; fun_prop
  have hh : Continuous h := by unfold h Hu chord; fun_prop
  have hgrad := (gradient_differentiable_of_contDiff (hc b hb).2.1).continuous.comp hz
  have hf : Continuous f := (((vw_cd2.continuous.comp hv).clm_apply continuous_const).clm_apply continuous_const).mul (hh.inner hgrad)
  have hg : Continuous g := continuous_const.mul
    (((vw_cd1.continuous.comp hv).clm_apply continuous_const).mul (continuous_const.inner hgrad))
  have hint : (∫ u in Icc (0:ℝ) 1, inner ℝ
        (locSecond P b (chord u (scaledV a H τ i) (scaledV a H τ j)) (scaledN a H τ i j))
        (gradient (c.test b) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)))) =
      ∫ u in Icc (0:ℝ) 1,f u+g u := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    change inner ℝ (locSecond2 P b (Vu a H τ i j u) n n) (gradient (c.test b) (z u)) = f u+g u
    rw [locSecond2_formula]
    unfold f g v h
    rw [Hu_eq]
    unfold frameP n
    simp only [inner_add_left,real_inner_smul_left]
    ring
  unfold correctionIntegrand i1Core i2Core
  rw [hint,integral_add hf.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc]
  exact mul_add _ _ _

theorem frozen_vw_deriv_apply (v x n₀ : Pos) :
    fderiv ℝ (fun w : Pos => fderiv ℝ (fderiv ℝ velocityWeight) w n₀ n₀) v x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) v x n₀ n₀ := by
  have h1 := (fderiv2_vw_hasFDerivAt v).clm_apply (hasFDerivAt_const n₀ v)
  have h2 := h1.clm_apply (hasFDerivAt_const n₀ v)
  rw [h2.fderiv]
  simp

theorem i1CoreDeriv_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
      (φ : Space (d + 1) → ℝ), AdmissibleTest φ → ∀ (b : Frame) (i j : Fin n) (n₀ : Pos), ‖n₀‖ = 1 →
      |i1CoreDeriv p a P H τ φ b i j n₀| ≤ C * frozenMajorant p a P H τ φ b i j := by
  obtain ⟨K,hK,hvw⟩ := vw_const
  obtain ⟨Cψ,hCψ,hψ⟩ := stressPsi_facts.2.2.2.2.2
  refine ⟨K*(Cψ+2)+1,by positivity,?_⟩
  intro n d p a P H τ φ hφ b i j n₀ hn
  let V := fun u => Vu a H τ i j u-frameVec b
  let Z := fun u => Zu a P H τ b i j u
  let U := fun u => Hu a P H τ b i j u
  let A := fun u => chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)
  let χ := fun u => velocityWeight (V u)
  let Θ := fun u => χ u * (1+‖V u‖)
  let L := accelSum p a H τ i j
  let Q := chordK a P H τ b φ i j
  have hL : 0 ≤ L := by unfold L accelSum; positivity
  have hχ (u : ℝ) : 0 ≤ χ u := velocityWeight_nonneg _
  have hΘ (u : ℝ) : 0 ≤ Θ u := mul_nonneg (hχ u) (by positivity)
  have hQ (u : ℝ) : 0 ≤ Q u := quad_nonneg_of_convex hφ.1.1 hφ.2.1 _ _
  have hVc : Continuous V := by unfold V Vu chord; fun_prop
  have hZc : Continuous Z := by unfold Z Zu chord; fun_prop
  have hUc : Continuous U := by unfold U Hu chord; fun_prop
  have hχc := velocityWeight_continuous.comp hVc
  have hΘc : Continuous Θ := hχc.mul (continuous_const.add hVc.norm)
  have hQc : Continuous Q := (quad_continuous hφ.2.1).comp (hZc.prodMk hUc)
  have hΘI : IntegrableOn Θ (Icc (0:ℝ) 1) volume := hΘc.continuousOn.integrableOn_Icc
  have hQI : IntegrableOn (fun u => χ u*Q u) (Icc (0:ℝ) 1) volume := (hχc.mul hQc).continuousOn.integrableOn_Icc
  let d2 := fun u => fderiv ℝ (fderiv ℝ velocityWeight) (V u) n₀ n₀
  let d3 := fun u => fderiv ℝ (fun w : Pos => fderiv ℝ (fderiv ℝ velocityWeight) w n₀ n₀) (V u) (A u)
  let g := fun u => inner ℝ (U u) (gradient φ (Z u))
  let h := fun u => inner ℝ (accelVec P (A u)) (gradient φ (Z u))
  have hd2 (u : ℝ) : |d2 u| ≤ K*χ u := by simpa [d2,V,χ,hn,Real.norm_eq_abs] using (hvw (V u)).1 n₀ n₀
  have hd3 (u : ℝ) : |d3 u| ≤ K*χ u*‖A u‖ := by
    unfold d3
    rw [frozen_vw_deriv_apply]
    simpa [χ,hn,Real.norm_eq_abs] using (hvw (V u)).2 (A u) n₀ n₀
  have hA (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ‖A u‖ ≤ L := by
    have he := chord_norm_le u hu (scaledAccel p a H τ i) (scaledAccel p a H τ j)
    unfold L accelSum
    exact he.trans (by nlinarith [mul_le_of_le_one_left (norm_nonneg (scaledAccel p a H τ j)) (show 1-u ≤ 1 by linarith [hu.1]),
      mul_le_of_le_one_left (norm_nonneg (scaledAccel p a H τ i)) hu.2])
  have hg (u : ℝ) : |g u| ≤ 1+‖V u‖ := by
    have hab := (abs_real_inner_le_norm (U u) (gradient φ (Z u))).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_gradient_le hφ (Z u)))
    have hU : ‖U u‖ ≤ 1+‖V u‖ := by
      unfold U V
      rw [Hu_eq]
      simpa using (projection_norms P (Vu a H τ i j u-frameVec b) 1).2.2
    exact hab.trans hU
  have hh (u : ℝ) : |h u| ≤ ‖A u‖ := by
    have hab := (abs_real_inner_le_norm (accelVec P (A u)) (gradient φ (Z u))).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_gradient_le hφ (Z u)))
    exact hab.trans (projection_norms P (A u) 0).2.1
  have hI1 : |∫ u in Icc (0:ℝ) 1,d2 u*g u| ≤ K*thetaW a H b i j τ := by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le (hΘI.const_mul K)
      (Eventually.of_forall (fun u => by
        rw [Real.norm_eq_abs,abs_mul]
        unfold Θ
        exact (mul_le_mul (hd2 u) (hg u) (abs_nonneg _) (mul_nonneg hK (hχ u))).trans_eq (by ring)))
    rw [integral_const_mul] at h
    exact h
  have hI2 : |∫ u in Icc (0:ℝ) 1,(d3 u*g u+d2 u*(h u+Q u))| ≤
      2*K*L*thetaW a H b i j τ + K*(∫ u in Icc (0:ℝ) 1,χ u*Q u) := by
    rw [← Real.norm_eq_abs]
    have hMajor : IntegrableOn (fun u => 2*K*L*Θ u+K*(χ u*Q u)) (Icc (0:ℝ) 1) volume :=
      (hΘI.const_mul _).add (hQI.const_mul _)
    have hb : ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) 1), ‖d3 u*g u+d2 u*(h u+Q u)‖ ≤ 2*K*L*Θ u+K*(χ u*Q u) := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
      have ha := hA u hu
      have h1 : |d3 u*g u| ≤ K*L*Θ u := by
        rw [abs_mul]
        have hh1 := mul_le_mul ( (hd3 u).trans (mul_le_mul_of_nonneg_left ha (mul_nonneg hK (hχ u))))
          (hg u) (abs_nonneg _) (mul_nonneg (mul_nonneg hK (hχ u)) hL)
        exact hh1.trans_eq (by unfold Θ; ring)
      have h2 : |d2 u*(h u+Q u)| ≤ K*L*Θ u + K*(χ u*Q u) := by
        rw [abs_mul]
        have hb : |h u+Q u| ≤ L+Q u := by
          calc
            _ ≤ |h u|+|Q u| := abs_add_le _ _
            _ = |h u|+Q u := by rw [abs_of_nonneg (hQ u)]
            _ ≤ _ := add_le_add ((hh u).trans ha) le_rfl
        have hh2 := mul_le_mul (hd2 u) hb (abs_nonneg _) (mul_nonneg hK (hχ u))
        have hΘ' : χ u ≤ Θ u := by
          unfold Θ
          exact le_mul_of_one_le_right (hχ u) (by linarith [norm_nonneg (V u)])
        have hh3 := mul_le_mul_of_nonneg_left hΘ' (mul_nonneg hK hL)
        linarith [hh2,hh3]
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (by linarith)
    have hbound := norm_integral_le_of_norm_le hMajor hb
    rw [integral_add (hΘI.const_mul _) (hQI.const_mul _),integral_const_mul,integral_const_mul] at hbound
    exact hbound
  have hψ0 := (stressPsi_facts.2.1 (scaledW a H τ i j)).1
  have hψ1 := (stressPsi_facts.2.1 (scaledW a H τ i j)).2
  have hi0 : 0 ≤ ind11 a H τ i j := by unfold ind11; split <;> norm_num
  have hψi := psi_le_ind (scaledW a H τ i j)
  have hψi' : stressPsi (scaledW a H τ i j) ≤ ind11 a H τ i j := hψi
  have hder : |fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i-scaledAccel p a H τ j)| ≤
      Cψ*ind11 a H τ i j*L := by
    by_cases he : ‖scaledW a H τ i j‖ ≤ 11
    · rw [show ind11 a H τ i j = 1 by simp [ind11,he],mul_one]
      rw [← Real.norm_eq_abs]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hψ _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hCψ)
    · have hh := stressPsi_facts.2.2.2.2.1 (scaledW a H τ i j) (le_of_lt (lt_of_not_ge he))
      simp [hh,ind11,he]
  have hΘ0 : 0 ≤ thetaW a H b i j τ := thetaW_nonneg a H b i j τ
  have hQ0 : 0 ≤ ∫ u in Icc (0:ℝ) 1,χ u*Q u := integral_nonneg (fun u => mul_nonneg (hχ u) (hQ u))
  have hterm1 : |fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i-scaledAccel p a H τ j) *
      (∫ u in Icc (0:ℝ) 1,d2 u*g u)| ≤ Cψ*ind11 a H τ i j*L*(K*thetaW a H b i j τ) := by
    rw [abs_mul]
    exact mul_le_mul hder hI1 (abs_nonneg _) (by positivity)
  have hterm2 : |stressPsi (scaledW a H τ i j) *
      ∫ u in Icc (0:ℝ) 1,(d3 u*g u+d2 u*(h u+Q u))| ≤
      stressPsi (scaledW a H τ i j)*(2*K*L*thetaW a H b i j τ+K*(∫ u in Icc (0:ℝ) 1,χ u*Q u)) := by
    rw [abs_mul,abs_of_nonneg hψ0]
    exact mul_le_mul_of_nonneg_left hI2 hψ0
  unfold i1CoreDeriv
  have hfull := (abs_add_le
    (fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i-scaledAccel p a H τ j) *
      (∫ u in Icc (0:ℝ) 1,d2 u*g u))
    (stressPsi (scaledW a H τ i j) * ∫ u in Icc (0:ℝ) 1,(d3 u*g u+d2 u*(h u+Q u)))).trans (add_le_add hterm1 hterm2)
  change _ ≤ (K*(Cψ+2)+1)*(ind11 a H τ i j*L*thetaW a H b i j τ+
    stressPsi (scaledW a H τ i j)*(∫ u in Icc (0:ℝ) 1,χ u*Q u))
  refine hfull.trans ?_
  have hsmall := mul_le_mul_of_nonneg_right hψi' (show 0 ≤ 2*K*L*thetaW a H b i j τ by positivity)
  let A₀ := ind11 a H τ i j*L*thetaW a H b i j τ
  let B₀ := stressPsi (scaledW a H τ i j)*(∫ u in Icc (0:ℝ) 1,χ u*Q u)
  have hA0 : 0 ≤ A₀ := mul_nonneg (mul_nonneg hi0 hL) hΘ0
  have hB0 : 0 ≤ B₀ := mul_nonneg hψ0 hQ0
  have he : K ≤ K*(Cψ+2)+1 := by nlinarith [mul_nonneg hK hCψ]
  calc
    _ ≤ K*(Cψ+2)*A₀+K*B₀ := by
      unfold A₀ B₀
      linarith only [hsmall]
    _ ≤ (K*(Cψ+2)+1)*A₀+(K*(Cψ+2)+1)*B₀ :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) hA0) (mul_le_mul_of_nonneg_right he hB0)
    _ = _ := by ring

end
end RepulsiveChaos.StressRest
