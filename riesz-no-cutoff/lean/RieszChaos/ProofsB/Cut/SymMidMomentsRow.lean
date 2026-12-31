module

public import RieszChaos.ProofsB.Cut.SymMidJetsPrimitive
public import RieszChaos.ProofsB.Mid.MidUniformB
public import RieszChaos.ProofsB.M3.SpatialSquare
public import RieszChaos.ProofsB.M3.DriftRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 CoulombCutoff Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 720000 in
theorem cut_sym_primitive_row (D : CutTrial) (R : ℕ→ℝ) (H : cut_sym_data D R)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-(2:ℝ)) {η : ℝ} (hη : 0<η) :
    ∃ C ≥ 0,∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 D.T,
      rowNorm (vlasovMeasure D.g s) (cut_sym_p D R N ((sc z).r N) ((sc z).h N) s) ≤
        ENNReal.ofReal (C*(N:ℝ)^η*(Real.sqrt ((sc z).h N)*((sc z).r N)^(sc z).d)) := by
  obtain ⟨C,hC,HC⟩ := cut_sym_shell_flow_jets D R H hη
  obtain ⟨_,_,HM⟩ := cut_sym_primitive_jets D R H hη
  have hα : IsRieszExponent (2:ℝ) := ⟨by norm_num,by norm_num⟩
  obtain ⟨L,hL,A,hA,HA⟩ := mthree_spatial_l2 H.base hα D.hχ H.frame (K:=1) zero_le_one
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have HL := eventually_mul_rpow_neg_le hsc.delta_pos hCh (lt_min hL zero_lt_one)
  refine ⟨A*C,by positivity,?_⟩
  filter_upwards [HC,HM,Hh,HL,hsc.r_le_h,hsc.positive_lengths] with N hc hm hh hsmall hrh hp z hz s hs
  let a := sc z
  let r := a.r N
  let h := a.h N
  have hr : 0<r := (hp z hz).1
  have hrh' : r≤h := hrh z hz
  have hh0 : 0≤h := hr.le.trans hrh'
  have hhL : h ≤ min L 1 :=
    (by simpa only [mul_one] using hh z hz : h≤Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hsmall)
  have hh1 := hhL.trans (min_le_right _ _)
  let B := C*(N:ℝ)^η
  have hB : 0≤B := by unfold B; positivity
  have hj := cut_sym_velocity_integrals_of_meas D (cut_sym_Q D R N r) hB (cut_sym_advected_meas D R H N hr s) (fun u hu x y=>hc r hr s hs u hu x y) hr hrh' hh1 hs
  have hpm := (hm r h s hr hrh' hh1 hs).1
  unfold rowNorm
  refine iSup_le fun x=>indc_eLpNorm_two_le _ _ (by positivity)
    (hpm.comp (measurable_prodMk_left (x := x))).aestronglyMeasurable ?_
  have he (x y : Phase) (u : ℝ) :
      mthree_major 2 B r D.flow.Φ s x y 0 u=r*B*mthree_spatial_bound 2 1 r D.flow.Φ s x y u := by
    rw [mthree_major_zero hr]
    unfold mthree_spatial_bound
    ring
  have hJ (y : Phase) : |cut_sym_p D R N r h s x y| ≤
      (r*B)*(∫ u in (0:ℝ)..h,mthree_spatial_bound 2 1 r D.flow.Φ s x y u) := by
    have H' := (hj x.1 y.1).1.2 (x.2,y.2) 0 (by omega)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at H'
    simp_rw [he,intervalIntegral.integral_const_mul] at H'
    exact H'
  have hsquare := HA a.d (hsc.d_nonneg z hz) (hdα z hz) r h s hr hrh' (hhL.trans (min_le_left _ _)) hs x
  have hsquare' := mthree_drift_lintegral_scale (sq_nonneg (r*B)) hsquare
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal ((r*B)^2*(∫ u in (0:ℝ)..h,
        mthree_spatial_bound 2 1 r D.flow.Φ s x y u)^2) ∂vlasovMeasure D.g s := by
      apply lintegral_mono
      intro y
      apply ENNReal.ofReal_le_ofReal
      rw [←mul_pow,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hJ y) 2
    _ ≤ _ := by
      have hp : r^(2:ℕ)*r^(2*(-1+a.d))=(r^a.d)^2 := by
        rw [←Real.rpow_natCast r 2,←Real.rpow_add hr,←Real.rpow_natCast (r^a.d) 2,←Real.rpow_mul hr.le]
        congr 1
        norm_num
        ring
      refine hsquare'.trans_eq ?_
      congr 1
      rw [show (r*B)^2*(A^2*h*r^(2*(-1+a.d))) =
        (B*A)^2*h*(r^2*r^(2*(-1+a.d))) by ring,hp]
      simp only [mul_pow,Real.sq_sqrt (show 0≤(sc z).h N from hh0)]
      unfold B
      ring

end RieszChaos.ProofsB
