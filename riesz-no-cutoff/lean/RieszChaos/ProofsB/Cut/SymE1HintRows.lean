module
public import RieszChaos.ProofsB.Cut.SymRegPrimitive
public import RieszChaos.ProofsB.Cut.SymMidJetsFlow
public import RieszChaos.ProofsB.M3.SpatialSquare
public import RieszChaos.ProofsB.M3.DriftRows

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal Interval

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 740000 in
theorem cut_sym_hint_rows (D : CutTrial) (R : ℕ → ℝ) (H : cut_sym_data D R)
    {η : ℝ} (hη : 0 < η) :
    ∃ L > 0, L ≤ (1:ℝ) ∧ ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ r l s : ℝ, 0 < r → r ≤ l → l ≤ L → s ∈ Icc 0 D.T → ∀ x : Phase,
      (∫⁻ y, ENNReal.ofReal ((cut_sym_hint D R N r l s x y)^2) ∂vlasovMeasure D.g s)
        ≤ ENNReal.ofReal ((C*(N:ℝ)^η)^2*l) := by
  obtain ⟨B,hB,HB⟩ := cut_sym_shell_flow_jets D R H hη
  have hα : IsRieszExponent (2:ℝ) := ⟨by norm_num,by norm_num⟩
  obtain ⟨L,hL,A,hA,HA⟩ := mthree_spatial_l2 H.base hα D.hχ H.frame (K:=1) zero_le_one
  refine ⟨min L 1,lt_min hL zero_lt_one,min_le_right _ _,A*B,by positivity,?_⟩
  filter_upwards [HB] with N hJ r l s hr hrh hh hs x
  let G (u : ℝ) (y : Phase) := cut_sym_Q D R N r (micClamp D.T (s+u))
    (D.flow.Φ (micClamp D.T (s+u)) s x) (D.flow.Φ (micClamp D.T (s+u)) s y)
  let K := B*(N:ℝ)^η
  have hK : 0≤K := by dsimp [K]; positivity
  have hl := hr.trans_le hrh
  have hl1 := hh.trans (min_le_right _ _)
  have hb (u : ℝ) (hu : u ∈ uIcc 0 l) (y : Phase) :
      ‖G u y‖ ≤ r*K*mthree_spatial_bound 2 1 r D.flow.Φ s x y u := by
    rw [uIcc_of_le hl.le] at hu
    have hu1 : u ∈ Icc 0 (1:ℝ) := ⟨hu.1,hu.2.trans hl1⟩
    have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 hu1.2⟩
    have h0 := (hJ r hr s hs u hu1 x.1 y.1).2 0 (by omega) (x.2,y.2)
    have he : r*K*mthree_spatial_bound 2 1 r D.flow.Φ s x y u =
        K*(r^(-(2:ℝ))*(if ‖position (D.flow.Φ (s+u) s x)-position (D.flow.Φ (s+u) s y)‖ ≤ 2*r then 1 else 0) + r^(3-2:ℝ)) := by
      unfold mthree_spatial_bound
      simp only [one_mul,Set.indicator_apply,mem_setOf_eq]
      have hR : r*r^(-1-(2:ℝ))=r^(-(2:ℝ)) := by
        nth_rw 1 [← Real.rpow_one r]
        rw [← Real.rpow_add hr]; congr 1; ring
      have hR' : r*r^(2-(2:ℝ))=r^(3-(2:ℝ)) := by
        norm_num
      calc _ = K*((r*r^(-1-(2:ℝ)))*(if _ then 1 else 0)+r*r^(2-(2:ℝ))) := by ring
        _ = _ := by rw [hR,hR']
    rw [he]
    simpa only [G,micClamp_of_mem ht,norm_iteratedFDeriv_zero,pow_zero,mul_one,Prod.mk.eta,K,position] using h0
  have hm (y : Phase) :
      IntervalIntegrable (fun u => r*K*mthree_spatial_bound 2 1 r D.flow.Φ s x y u) volume 0 l := by
    let E := {u : ℝ | ‖position (D.flow.Φ (s+u) s x)-position (D.flow.Φ (s+u) s y)‖ ≤ 2*r}
    have hΦ := (cut_path_flow_all D).continuous
    have hX (z : Phase) : Continuous (fun u : ℝ => position (D.flow.Φ (s+u) s z)) :=
      continuous_fst.comp (hΦ.comp ((continuous_const.add continuous_id).prodMk (continuous_const (y := (s,z)))))
    have hE : MeasurableSet E := measurableSet_le ((hX x).sub (hX y)).norm.measurable measurable_const
    have hInt : IntervalIntegrable (fun _ : ℝ => r ^ (-1-(2:ℝ))) volume 0 l :=
      intervalIntegrable_const
    have hI : IntervalIntegrable (E.indicator (fun _ : ℝ => r ^ (-1-(2:ℝ)))) volume 0 l :=
      ⟨hInt.1.indicator hE, hInt.2.indicator hE⟩
    have he : (fun u => r*K*mthree_spatial_bound 2 1 r D.flow.Φ s x y u) =
        fun u => (r*K)*(E.indicator (fun _ => r ^ (-1-(2:ℝ))) u + r^(2-(2:ℝ))) := by
      funext u
      unfold mthree_spatial_bound E
      by_cases hu : ‖position (D.flow.Φ (s+u) s x)-position (D.flow.Φ (s+u) s y)‖ ≤ 2*r
      <;> simp [Set.indicator,hu]
    rw [he]
    exact (hI.add intervalIntegrable_const).const_mul _
  have hp (y : Phase) : |cut_sym_hint D R N r l s x y| ≤
      (r*K)*(∫ u in (0:ℝ)..l,mthree_spatial_bound 2 1 r D.flow.Φ s x y u) := by
    unfold cut_sym_hint
    change |∫ u in (0:ℝ)..l,G u y| ≤ _
    rw [← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le hl.le (ae_of_all _ (fun u hu => hb u (by rw [uIcc_of_le hl.le]; exact Ioc_subset_Icc_self hu) y)) (hm y)
  have hsquare := HA 0 le_rfl (by norm_num) r l s hr hrh (hh.trans (min_le_left _ _)) hs x
  have hsquare' := mthree_drift_lintegral_scale (sq_nonneg (r*K)) hsquare
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal ((r*K)^2*(∫ u in (0:ℝ)..l,
        mthree_spatial_bound 2 1 r D.flow.Φ s x y u)^2) ∂vlasovMeasure D.g s := by
      apply lintegral_mono
      intro y
      apply ENNReal.ofReal_le_ofReal
      rw [←mul_pow,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hp y) 2
    _ ≤ _ := by
      refine hsquare'.trans_eq ?_
      congr 1
      have hR : r^2*r^(2*(-1+(0:ℝ)))=1 := by
        rw [←Real.rpow_natCast r 2,←Real.rpow_add hr]
        norm_num
      calc _ = (A*K)^2*l*(r^2*r^(2*(-1+(0:ℝ)))) := by ring
        _ = _ := by rw [hR,mul_one]; unfold K; ring

end RieszChaos.ProofsB
