module

public import RieszChaos.ProofsB.Cut.MixJetWeightedVisit
public import RieszChaos.ProofsB.Cut.MixJetMassRows
public import RieszChaos.ProofsB.Cut.SwcMixField
public import RieszChaos.ProofsB.M3.Weighted

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 690000 in
theorem cut_mix_weighted_slice (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t)) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧
      ∀ N, 1 ≤ N → ∀ (C r h s u : ℝ), 0 ≤ C → 0 < r → r ≤ h → h ≤ H → s ∈ Icc (0 : ℝ) D.T →
        u ∈ Icc (0 : ℝ) h → ∀ (x : Phase) (ζ : Pos),
        (∫⁻ y, ENNReal.ofReal (varSupGradBound D.α C r D.flow.Φ s x y u *
            ‖rieszKernel D.α (position y - ζ)‖) ∂vlasovMeasure (D.F N) s) ≤
          ENNReal.ofReal (C * r ^ (2 - D.α) *
            (A * (r + u) ^ (-1 : ℝ) + M * (r + u))) := by
  obtain ⟨J, hJ, A, hA, hj⟩ := cut_mix_weighted_visits D hm hα2 hpush (d := 0)
    le_rfl (by linarith) (by norm_num)
  obtain ⟨M,hM,HM⟩ := cut_swc_mix_kernel_row D hm
  refine ⟨min J 1, lt_min hJ (by norm_num), min_le_right _ _, A, M, hA, hM, ?_⟩
  intro N hN C r h s u hC hr hrh hh hs hu x ζ
  have hrupos : 0 < r + u := add_pos_of_pos_of_nonneg hr hu.1
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  have hsu : s + u ∈ profileTimeInterval D.T := ⟨by linarith [hs.1, hu.1],
    by linarith [hs.2, hu.2, hh.trans (min_le_right J 1)]⟩
  let W (y : Phase) := ‖rieszKernel D.α (position y - ζ)‖
  have hW : Measurable W :=
    ((pr_rieszKernel_measurable D.α).comp (measurable_fst.sub measurable_const)).norm
  have hWint : (∫⁻ y, ENNReal.ofReal (W y) ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal M := by
    have he (y : Phase) : W y = ‖rieszKernel D.α (ζ-position y)‖ := by
      unfold W
      rw [show position y-ζ = -(ζ-position y) by abel,rieszKernel_neg,norm_neg]
    simp_rw [he]
    exact HM N hN s hs ζ
  let U : Set Phase := {y | ‖position (D.flow.Φ (s + u) s x) - position (D.flow.Φ (s + u) s y)‖ ≤ 2 * r}
  have hU : MeasurableSet U := measurableSet_le
    (continuous_const.sub (continuous_fst.comp
      (flow_two_time_continuous D.frame hs' hsu))).norm.measurable measurable_const
  have hvisit : (∫⁻ y, ENNReal.ofReal (U.indicator W y) ∂vlasovMeasure (D.F N) s) ≤
      ENNReal.ofReal (A * r ^ 3 * (r + u) ^ (-2 : ℝ)) := by
    simpa only [add_zero] using
      hj N hN r h s u hr hrh (hr.trans_le hrh) (hh.trans (min_le_left _ _)) hs hu.1 hu.2 ζ x
  refine (mthree_weighted_row hU hW (fun _ => norm_nonneg _)
    (mul_nonneg hC hrupos.le) (by positivity : 0 ≤ r ^ (-1 - D.α))
    (by positivity : 0 ≤ r ^ (2 - D.α)) hvisit hWint (by positivity) hM).trans ?_
  have hrExp : r ^ (-1 - D.α) * r ^ 3 = r ^ (2 - D.α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  have hruExp : (r + u) * (r + u) ^ (-2 : ℝ) = (r + u) ^ (-1 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hrupos.ne']
    norm_num
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C * A * ((r + u) * (r + u) ^ (-2 : ℝ)) * (r ^ (-1 - D.α) * r ^ 3) +
          C * (r + u) * r ^ (2 - D.α) * M := by ring
    _ ≤ C * r ^ (2 - D.α) * (A * (r + u) ^ (-1 : ℝ) + M * (r + u)) := by
      rw [hrExp, hruExp]
      exact le_of_eq (by ring)

set_option maxHeartbeats 690000 in
/-- The constants are uniform for all shell exponents, including zero. -/
theorem cut_mix_grad_weighted (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t)) :
    ∃ H : ℝ, 0 < H ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ N, 1 ≤ N → ∀ (C d r h s : ℝ), 0 ≤ C → 0 ≤ d → d ≤ 2 - D.α → 0 < r → r ≤ h → h ≤ H →
        s ∈ Icc (0 : ℝ) D.T → ∀ (x : Phase) (ζ : Pos),
        (∫⁻ y, ENNReal.ofReal ((∫ u in (0 : ℝ)..h, varSupGradBound D.α C r D.flow.Φ s x y u) *
            ‖rieszKernel D.α (position y - ζ)‖) ∂vlasovMeasure (D.F N) s) ≤
          ENNReal.ofReal (C * K * r ^ (d - θ)) := by
  obtain ⟨H, hH, hH1, A, M, hA, hM, hslice⟩ := cut_mix_weighted_slice D hm hα2 hpush
  refine ⟨H, hH, A / θ + 2 * M, by positivity, ?_⟩
  intro N hN C d r h s hC _ hd hr hrh hh hs x ζ
  have hh0 := hr.trans_le hrh
  have hh1 := hh.trans hH1
  have hr1 := hrh.trans hh1
  let W (y : Phase) := ‖rieszKernel D.α (position y - ζ)‖
  have hW : Measurable W :=
    ((pr_rieszKernel_measurable D.α).comp (measurable_fst.sub measurable_const)).norm
  refine (cut_mix_grad_ton D hN hr hh0 hs hC x hW
    (fun _ => norm_nonneg _)).trans ?_
  let R := C * r ^ (d - θ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  calc
    _ ≤ ∫⁻ u in Ioc (0 : ℝ) h, ENNReal.ofReal R *
        ENNReal.ofReal (A * u ^ (-1 + θ) + 2 * M) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have huI : u ∈ Ioc (0 : ℝ) h := hu
      have hu0 := huI.1
      refine (hslice N hN C r h s u hC hr hrh hh hs (Ioc_subset_Icc_self huI) x ζ).trans ?_
      rw [← ENNReal.ofReal_mul hR]
      apply ENNReal.ofReal_le_ofReal
      have hrpow : r ^ (2 - D.α) * r ^ (-θ) ≤ r ^ (d - θ) := by
        rw [← Real.rpow_add hr]
        exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
      have htail : r ^ (2 - D.α) ≤ r ^ (d - θ) :=
        Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
      have hru2 : r + u ≤ 2 := by linarith [huI.2]
      calc
        _ ≤ C * r ^ (2 - D.α) * (A * (r ^ (-θ) * u ^ (-1 + θ)) + M * (r + u)) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left
              (mthree_weighted_inv_le hr hu0 hθ.le hθ1.le) hA) le_rfl) (by positivity)
        _ = C * A * (r ^ (2 - D.α) * r ^ (-θ)) * u ^ (-1 + θ) +
            C * M * r ^ (2 - D.α) * (r + u) := by ring
        _ ≤ C * A * r ^ (d - θ) * u ^ (-1 + θ) + C * M * r ^ (d - θ) * 2 := by
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity))
              (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left htail (by positivity)) hru2
              (by positivity) (by positivity))
        _ = _ := by dsimp [R]; ring
    _ ≤ ENNReal.ofReal R * ENNReal.ofReal (A / θ + 2 * M) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (mthree_weighted_time hh0 hh1 hθ hA (by positivity)) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hR]
      congr 1
      dsimp [R]
      ring

end RieszChaos.ProofsB
