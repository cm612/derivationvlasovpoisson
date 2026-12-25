module
public import RepulsiveChaos.Fast.Passage.Gap
public import RepulsiveChaos.Stress.Chord.CorrectionLocal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem slope_gap_global {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d) {R : ℝ}
    {z₀ ξ : Space d} (hz₀ : z₀ ∈ Metric.closedBall center R) (hξ : ξ ∈ supportSlopes φ z₀) (z : Space d) :
    supportGap φ center ξ z R = φ z-φ z₀-inner ℝ ξ (z-z₀) := by
  have hR : 0 ≤ R := dist_nonneg.trans hz₀
  have h := (supportGap_facts hφ center hR hz₀).2.1 ξ hξ
  unfold supportGap at *
  rw [inner_sub_right]
  linarith

theorem slope_gap_global_nonneg {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d) {R : ℝ}
    {z₀ ξ : Space d} (hz₀ : z₀ ∈ Metric.closedBall center R) (hξ : ξ ∈ supportSlopes φ z₀) (z : Space d) :
    0 ≤ supportGap φ center ξ z R := by
  rw [slope_gap_global hφ center hz₀ hξ]
  have hh := hξ z
  linarith

theorem scaledN_norm_of_pos {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) (hr : 0 < scaledR a H τ i j) :
    ‖scaledN a H τ i j‖ = 1 := by
  change 0 < relR a (τ/H) i j at hr
  unfold scaledN relN
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  change (scaledR a H τ i j)⁻¹*scaledR a H τ i j=1
  exact inv_mul_cancel₀ hr.ne'

theorem frame_rankOne_change {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H : ℝ) (i j : Fin n) (e : ℝ × ℝ)
    (h₁ : 0 < scaledR a H e.1 i j) (h₂ : 0 < scaledR a H e.2 i j)
    (ξ : Space (d+1)) (hξ : ‖ξ‖ ≤ 1) :
    ‖(inner ℝ (frameP a P H e.2 i j) ξ) • scaledN a H e.2 i j -
      (inner ℝ (frameP a P H e.1 i j) ξ) • scaledN a H e.1 i j‖ ≤
      excursionDirection a H i j e := by
  let L := StressChord.chordProjST P
  let u := L.adjoint ξ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul,show L x = spaceTimeVector 0 (projection P x) from StressChord.chordProjST_apply P x]
    exact (StressChord.projection_norms P x 0).2.1)
  have hu : ‖u‖ ≤ 1 := by
    refine (L.adjoint.le_opNorm ξ).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_mul hL hξ (norm_nonneg _) zero_le_one).trans_eq (by ring)
  have hv := scaledN_norm_of_pos a H e.2 i j h₂
  have hw := scaledN_norm_of_pos a H e.1 i j h₁
  have he (t : ℝ) : inner ℝ (frameP a P H t i j) ξ = inner ℝ (scaledN a H t i j) u := by
    rw [show frameP a P H t i j = L (scaledN a H t i j) from (StressChord.chordProjST_apply P _).symm]
    exact (ContinuousLinearMap.adjoint_inner_right L _ _).symm
  simp_rw [he]
  refine (rankOne_sine _ _ hv hw).1 u |>.trans ?_
  have hS : sineAngle (scaledN a H e.2 i j) (scaledN a H e.1 i j) = excursionDirection a H i j e := by
    unfold excursionDirection
    rw [crossNorm_symm]
    exact (crossNorm_facts.2.2.1 _ _ hv hw).symm
  rw [hS]
  exact mul_le_of_le_one_right (crossNorm_nonneg _ _) hu

noncomputable def affineResidual {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (ξ : Space (d+1)) (i j : Fin n) (u : ℝ) : Pos :=
  (inner ℝ (frameP a P H τ i j)
    (gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))-ξ)) • scaledN a H τ i j

theorem affineResidual_continuous {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (ξ : Space (d+1)) (i j : Fin n) :
    Continuous (affineResidual a P H τ b φ ξ i j) := by
  have hc : Continuous (fun u : ℝ => chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) := by unfold chord; fun_prop
  have hg : Continuous (fun u : ℝ => gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))) :=
    (StressChord.chord_gradient_contDiff (hφ.2.1.of_le (by simp))).continuous.comp hc
  unfold affineResidual
  exact ((continuous_const (X:=ℝ) (y:=frameP a P H τ i j)).inner (𝕜:=ℝ) (hg.sub (continuous_const (y:=ξ)))).smul (continuous_const (y:=scaledN a H τ i j))

theorem affineResidual_integral {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n)
    (hr : 1/2 ≤ scaledR a H τ i j)
    (z₀ ξ : Space (d+1)) (hξ : ξ ∈ supportSlopes φ z₀) (center : Space (d+1)) (R : ℝ)
    (hz₀ : z₀ ∈ Metric.closedBall center R) :
    (∫ u in Icc 0 1,‖affineResidual a P H τ b φ ξ i j u‖) ≤
      2*(supportGap φ center ξ (frameZ a P H τ b i) R+supportGap φ center ξ (frameZ a P H τ b j) R) := by
  have hrp : 0 < scaledR a H τ i j := by linarith
  let x := frameZ a P H τ b i
  let y := frameZ a P H τ b j
  let J (u : ℝ) := |inner ℝ (x-y) (gradient φ (chord u x y)-ξ)|
  have hJ : Continuous J := by
    have hc : Continuous (fun u : ℝ => chord u x y) := by unfold chord; fun_prop
    have hg : Continuous (fun u : ℝ => gradient φ (chord u x y)) := (StressChord.chord_gradient_contDiff (hφ.2.1.of_le (by simp))).continuous.comp hc
    exact ((continuous_const (X:=ℝ) (y:=x-y)).inner (𝕜:=ℝ) (hg.sub continuous_const)).abs
  have hpoint (u : ℝ) : ‖affineResidual a P H τ b φ ξ i j u‖ ≤ 2*J u := by
    unfold affineResidual J
    rw [norm_smul,Real.norm_eq_abs,scaledN_norm_of_pos a H τ i j hrp,mul_one]
    change _ ≤ 2*|inner ℝ (frameZ a P H τ b i-frameZ a P H τ b j) (gradient φ (chord u x y)-ξ)|
    rw [StressChord.frameZ_sub_frameP a P H τ b i j hrp,real_inner_smul_left,abs_mul,abs_of_nonneg hrp.le]
    exact (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ 2*scaledR a H τ i j by linarith)).trans_eq (by ring)
  have hh := setIntegral_mono_on (μ:=volume) (s:=Icc (0:ℝ) 1) (affineResidual_continuous a P H τ b φ hφ ξ i j).norm.integrableOn_Icc
    ((continuous_const (y:=(2:ℝ))).mul hJ).integrableOn_Icc measurableSet_Icc (fun u _ => hpoint u)
  change (∫ u in Icc 0 1,‖affineResidual a P H τ b φ ξ i j u‖) ≤ ∫ u in Icc 0 1,2*J u at hh
  rw [integral_const_mul] at hh
  refine hh.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [slope_gap_global hφ.1 center hz₀ hξ,slope_gap_global hφ.1 center hz₀ hξ,add_comm]
  exact chord_slack_proof φ hφ y x ξ z₀ hξ

/-- P7.8, with no ball membership needed at the excursion endpoints:
a global support slope at z₀ identifies each support gap with its Bregman slack. -/
theorem affine_frame_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s rho : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (hij : i ≠ j)
    (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (z₀ ξ : Space (d+1)) (hξ : ξ ∈ supportSlopes φ z₀) (center : Space (d+1)) (R : ℝ)
    (hz₀ : z₀ ∈ Metric.closedBall center R) :
    (∫ u in Icc 0 1,‖excursionVector a P H e.2 b φ i j u-excursionVector a P H e.1 b φ i j u‖) ≤
      4*(excursionDirection a H i j e+
        ((supportGap φ center ξ (frameZ a P H e.1 b i) R+supportGap φ center ξ (frameZ a P H e.1 b j) R)+
          (supportGap φ center ξ (frameZ a P H e.2 b i) R+supportGap φ center ξ (frameZ a P H e.2 b j) R))) := by
  have hr₁ : 1/2 ≤ scaledR a H e.1 i j := by have h := he.1.2.2.2.1; change scaledR a H e.1 i j = rho at h; rw [h]; exact hrho.1
  have hr₂ : 1/2 ≤ scaledR a H e.2 i j := by have h := he.1.2.2.2.2.1; change scaledR a H e.2 i j = rho at h; rw [h]; exact hrho.1
  have hξnorm : ‖ξ‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using ConvexProof.supportSlopes_subset_ball hφ.1 z₀ hξ
  let F := affineResidual a P H e.1 b φ ξ i j
  let G := affineResidual a P H e.2 b φ ξ i j
  let S := excursionDirection a H i j e
  have hS : 0 ≤ S := crossNorm_nonneg _ _
  have hfix := frame_rankOne_change a P H i j e (by linarith) (by linarith) ξ hξnorm
  have heq (t u : ℝ) : excursionVector a P H t b φ i j u = affineResidual a P H t b φ ξ i j u+
      (inner ℝ (frameP a P H t i j) ξ) • scaledN a H t i j := by
    unfold excursionVector affineResidual
    rw [inner_sub_right,sub_smul]
    abel
  have hpt (u : ℝ) : ‖excursionVector a P H e.2 b φ i j u-excursionVector a P H e.1 b φ i j u‖ ≤
    S+‖F u‖+‖G u‖ := by
    rw [heq,heq]
    have he : G u+(inner ℝ (frameP a P H e.2 i j) ξ) • scaledN a H e.2 i j -
      (F u+(inner ℝ (frameP a P H e.1 i j) ξ) • scaledN a H e.1 i j) =
      ((inner ℝ (frameP a P H e.2 i j) ξ) • scaledN a H e.2 i j -
        (inner ℝ (frameP a P H e.1 i j) ξ) • scaledN a H e.1 i j) + (-F u)+G u := by abel
    change ‖G u+_-(F u+_)‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add_left hfix _
  have hF : Continuous (fun u => ‖F u‖) := (affineResidual_continuous a P H e.1 b φ hφ ξ i j).norm
  have hG : Continuous (fun u => ‖G u‖) := (affineResidual_continuous a P H e.2 b φ hφ ξ i j).norm
  have hcont : Continuous (fun u : ℝ => ‖excursionVector a P H e.2 b φ i j u-excursionVector a P H e.1 b φ i j u‖) := by
    simp_rw [heq]
    exact (((affineResidual_continuous a P H e.2 b φ hφ ξ i j).add continuous_const).sub
      ((affineResidual_continuous a P H e.1 b φ hφ ξ i j).add continuous_const)).norm
  have hdom := setIntegral_mono_on (μ:=volume) (s:=Icc (0:ℝ) 1) hcont.integrableOn_Icc
    (((continuous_const (y:=S)).add hF).add hG).integrableOn_Icc measurableSet_Icc (fun u _ => hpt u)
  change _ ≤ ∫ u in Icc 0 1,S+‖F u‖+‖G u‖ at hdom
  have hS0 : IntegrableOn (fun _ : ℝ => S) (Icc (0:ℝ) 1) := continuous_const.integrableOn_Icc
  have hF0 : IntegrableOn (fun u => ‖F u‖) (Icc (0:ℝ) 1) := hF.integrableOn_Icc
  have hG0 : IntegrableOn (fun u => ‖G u‖) (Icc (0:ℝ) 1) := hG.integrableOn_Icc
  have hSF : IntegrableOn (fun u => S+‖F u‖) (Icc (0:ℝ) 1) := hS0.add hF0
  rw [integral_add hSF hG0,integral_add hS0 hF0,setIntegral_const,
    Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_smul] at hdom
  have hf := affineResidual_integral a P H e.1 b φ hφ i j hr₁ z₀ ξ hξ center R hz₀
  have hg := affineResidual_integral a P H e.2 b φ hφ i j hr₂ z₀ ξ hξ center R hz₀
  have hn := slope_gap_global_nonneg hφ.1 center hz₀ hξ
  dsimp [F,G] at hdom
  linarith [hn (frameZ a P H e.1 b i),hn (frameZ a P H e.1 b j),hn (frameZ a P H e.2 b i),hn (frameZ a P H e.2 b j)]

end RepulsiveChaos
