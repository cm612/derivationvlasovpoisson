module

public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.MixJetSpatialRows
public import RieszChaos.ProofsB.IndCMom
public import RieszChaos.ProofsB.M3.DriftRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter RieszChaos CoulombCutoff
open scoped ENNReal

set_option maxHeartbeats 500000 in
theorem cut_mix_primitive_row (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ d : ℝ, 0 ≤ d → d ≤ 2-D.α →
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ H → s ∈ Icc 0 D.T →
      rowNorm (vlasovMeasure (D.F N) s)
        (shlP D.T h D.α D.χ r (D.F N) D.flow.Φ s) ≤
        ENNReal.ofReal (C*(N:ℝ)^η * (Real.sqrt h * r^d)) := by
  obtain ⟨C,hC,HC⟩ := cut_mix_flow_shell_jets D hm ha
    (cut_mix_canonical_field_jet D hm (m := 4) (by omega))
    (cut_mix_canonical_score_jet D hm ha 3 hη)
  obtain ⟨H,hH,A,hA,HA⟩ := cut_mix_spatial_square D hm
    (fun N hN => cut_mix_canonical_measure_preserving D hm N hN)
  obtain ⟨_,_,Hlog⟩ := cut_mix_log_jet_growth D hm 1 le_rfl hη
  obtain ⟨_,_,Hmeas⟩ := cut_mix_canonical_primitive_jets D hm ha hη
  refine ⟨min H 1,lt_min hH one_pos,min_le_right _ _,A*C,by positivity,?_⟩
  intro N hN d hd had r h s hr hrh hh hs
  have hN₁ : 1 ≤ N := by omega
  have hhi : h ≤ 1 := hh.trans (min_le_right _ _)
  have hh0 : 0 ≤ h := hr.le.trans hrh
  let B := C*(N:ℝ)^η
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hvel : mthree_velocity_bound D.α D.T (D.F N) D.flow.Φ D.χ B := by
    intro r hr s hs u hu x y
    have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 hu.2⟩
    simpa only [mthree_advected,micClamp_of_mem ht,mthree_major] using
      HC N hN r hr s hs u hu x y
  have hj := cut_mix_velocity_integrals D hm hN₁
    (fun t ht => (Hlog N hN t ht).1.differentiable (by simp)) hB hvel hr hrh hhi hs
  have hpm := (Hmeas N hN r h s hr hrh hhi hs).1
  unfold rowNorm
  refine iSup_le fun x => indc_eLpNorm_two_le _ _ (by positivity)
    (hpm.comp (measurable_prodMk_left (x := x))).aestronglyMeasurable ?_
  have hJ (y : Phase) : |shlP D.T h D.α D.χ r (D.F N) D.flow.Φ s x y| ≤
      r*(∫ u in (0:ℝ)..h,mthree_spatial_bound D.α B r D.flow.Φ s x y u) := by
    have H' := (hj x.1 y.1).1.2 (x.2,y.2) 0 (by omega)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at H'
    simp_rw [mthree_major_zero hr,intervalIntegral.integral_const_mul] at H'
    exact H'
  have hsquare := HA N hN₁ B hB d hd had r h s hr hrh (hh.trans (min_le_left _ _)) hs x
  have hsquare' := mthree_drift_lintegral_scale (sq_nonneg r) hsquare
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (r^2 * (∫ u in (0:ℝ)..h,
        mthree_spatial_bound D.α B r D.flow.Φ s x y u)^2) ∂vlasovMeasure (D.F N) s := by
      apply lintegral_mono
      intro y
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_pow,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hJ y) 2
    _ ≤ _ := by
      have hp : r^(2:ℕ) * r^(2 * (-1 + d)) = (r^d)^2 := by
        rw [← Real.rpow_natCast r 2,← Real.rpow_add hr,
          ← Real.rpow_natCast (r^d) 2,← Real.rpow_mul hr.le]
        congr 1
        norm_num
        ring
      refine hsquare'.trans_eq ?_
      congr 1
      rw [show r^2 * ((A*B)^2*h*r^(2*(-1+d))) =
          (A*B)^2*h*(r^2*r^(2*(-1+d))) by ring, hp]
      simp only [mul_pow,Real.sq_sqrt hh0]
      dsimp [B]
      ring

end RieszChaos.ProofsB
