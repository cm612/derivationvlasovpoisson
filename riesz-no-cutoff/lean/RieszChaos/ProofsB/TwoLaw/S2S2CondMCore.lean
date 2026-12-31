module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.TwoLaw.TwoLawAuxA
public import RieszChaos.ProofsB.S2.S2CondMCore
public import RieszChaos.ProofsB.TwoLaw.DensityBounds
public import RieszChaos.ProofsB.TwoLaw.RieszFlowPotential

/-! Version for two laws of
`RieszChaos.ProofsB.S2.S2CondMCore`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

lemma s2_f_velocity_bound_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      ‖f t (x, v)‖ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := ProofsB.schwartz_value_bound_gen hbase
  refine ⟨C, hC0, fun t ht x v => ?_⟩
  calc ‖f t (x, v)‖
      ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := hC t ht (x, v)
    _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        exact ProofsB.one_add_phaseNormSq_rpow_neg_le_velocity x v

lemma s2_f_phase_bound_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      ‖f t (x, v)‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := ProofsB.schwartz_value_bound_gen hbase
  refine ⟨C, hC0, fun t ht x v => ?_⟩
  calc ‖f t (x, v)‖
      ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := hC t ht (x, v)
    _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        exact ProofsB.one_add_phaseNormSq_rpow_neg_four_le x v
    _ = C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring

lemma s2_f_integrable_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (f t) (volume : Measure Phase) :=
  hbase.classical.integrable t ht

lemma s2_M_volume_integral_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {row : ScalesRow} (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase, lawD t z * predictionM row N lval (ξ.1 - z.1) (ξ.2 - z.2)
            ∂(volume : Measure Phase)
          ≤ C * (1 + Real.log (N : ℝ)) := by
  obtain ⟨M0, hM00, hM0⟩ := s2_f_velocity_bound_law hbase
  obtain ⟨MD, hMD0, hMD⟩ := gaA_lawD_mass_bound hbase
  let V : ℝ := (volume : Measure Pos).real (Metric.ball (0 : Pos) 1)
  have hV0 : 0 ≤ V := by
    dsimp [V]; unfold Measure.real; exact ENNReal.toReal_nonneg
  let I4 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) ∂(volume : Measure Pos)
  have hI40 : 0 ≤ I4 := integral_nonneg fun v => by positivity
  refine ⟨3 * MD + 6 * M0 * V * I4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  intro lval hlval t ht ξ
  have hN1 : 1 ≤ N := by omega
  have hhpos : 0 < signH row N := s2_signH_pos row hN1
  have hdrow := s2_row_d_nonneg_and_lt_half hrow
  have hd0 : 0 ≤ (row.d : ℝ) := hdrow.1
  have hd5 : (row.d : ℝ) < 1 / 2 := hdrow.2
  have hdex : -3 + (row.d : ℝ) ≤ 0 := by linarith
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact s2_signB_pos row hN
    · exact s2_signBPrime_pos row hN
  have hlh : lval < signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact (s2_radius_lt_h hrow hN).1
    · exact (s2_radius_lt_h hrow hN).2
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN1 hlpos
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN1 hlpos hlh).le
  have hhle1 : signH row N ≤ 1 := s2_signH_le_one hrow hN1
  have hBpos : ∀ W : Pos, 0 < predictionRadius row N lval W :=
    fun W => s2_predictionRadius_pos row hN1 hlpos W
  have hBge : ∀ W : Pos, lval ≤ predictionRadius row N lval W :=
    fun W => s2_predictionRadius_ge_lval hrow hlpos W hθ0 hθ1
  have hBle1 : ∀ W : Pos, predictionRadius row N lval W ≤ 1 := by
    intro W
    have h1 := s2_predictionRadius_le_h_theta hrow hN1 hlpos hlh W
    have h2 : signH row N * predictionTheta row N lval ≤ 1 := by
      calc signH row N * predictionTheta row N lval
          ≤ 1 * predictionTheta row N lval :=
            mul_le_mul_of_nonneg_right hhle1 hθ0.le
        _ = predictionTheta row N lval := one_mul _
        _ ≤ 1 := hθ1
    exact le_trans h1 h2
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  
  let e : ℝ := -3 + (row.d : ℝ)
  let Bfun : Pos → Pos → ℝ := fun ξW W => predictionRadius row N lval W
  let Mval : Phase → ℝ := fun z =>
    predictionM row N lval (ξ.1 - z.1) (ξ.2 - z.2)
  have hMnonneg : ∀ z : Phase, 0 ≤ Mval z := by
    intro z
    unfold Mval predictionM
    have hpos : 0 < predictionRadius row N lval (ξ.2 - z.2) + ‖ξ.1 - z.1‖ := by
      linarith [hBpos (ξ.2 - z.2), norm_nonneg (ξ.1 - z.1)]
    positivity
  have hMcont : Continuous Mval := by
    dsimp only [Mval]
    unfold predictionM
    have hBcont : Continuous (fun z : Phase =>
        predictionRadius row N lval (ξ.2 - z.2)) :=
      (contDiff_predictionRadius row N lval hθ0).continuous.comp
        (continuous_const.sub continuous_snd)
    have hnormcont : Continuous (fun z : Phase => ‖ξ.1 - z.1‖) :=
      (continuous_const.sub continuous_fst).norm
    refine continuous_const.add ?_
    refine Continuous.rpow_const (hBcont.add hnormcont) ?_
    intro z
    left
    have hpos : 0 < predictionRadius row N lval (ξ.2 - z.2) + ‖ξ.1 - z.1‖ := by
      linarith [hBpos (ξ.2 - z.2), norm_nonneg (ξ.1 - z.1)]
    exact hpos.ne'
  have hMle : ∀ z : Phase, Mval z ≤ 1 + lval ^ e := by
    intro z
    dsimp only [Mval]
    unfold predictionM
    have hbase : lval ≤ predictionRadius row N lval (ξ.2 - z.2) + ‖ξ.1 - z.1‖ := by
      linarith [hBge (ξ.2 - z.2), norm_nonneg (ξ.1 - z.1)]
    have hp := Real.rpow_le_rpow_of_nonpos hlpos hbase hdex
    linarith
  have hLnonneg : 0 ≤ 1 + lval ^ e := by
    have : 0 ≤ lval ^ e := Real.rpow_nonneg hlpos.le e
    linarith
  have hfcont : Continuous (lawD t) := (hbase.lawD_cont t ht)
  have hfn0 : ∀ z : Phase, 0 ≤ lawD t z := fun z => (hbase.lawD_nonneg ht z)
  have hfi : Integrable (lawD t) (volume : Measure Phase) := s2_f_integrable_law hbase ht
  have hg_int : Integrable (fun z : Phase => lawD t z * Mval z) (volume : Measure Phase) := by
    refine Integrable.mono' (hfi.const_mul (1 + lval ^ e)) ?_ ?_
    · exact (hfcont.mul hMcont).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfn0 z) (hMnonneg z))]
      calc lawD t z * Mval z ≤ lawD t z * (1 + lval ^ e) :=
            mul_le_mul_of_nonneg_left (hMle z) (hfn0 z)
        _ = (1 + lval ^ e) * lawD t z := by ring
  have hM_vlasov : (∫ z : Phase, Mval z ∂(vlasovMeasure lawD t))
      = ∫ z : Phase, lawD t z * Mval z ∂(volume : Measure Phase) := by
    rw [ProofsB.densityPackage_vlasov_integral_gen hbase ht Mval]
    simp [smul_eq_mul]
  
  let A : Set Phase := {z | ‖ξ.1 - z.1‖ ≤ 1}
  have hAmeas : MeasurableSet A := by
    have hm : Measurable (fun z : Phase => ‖ξ.1 - z.1‖) :=
      (continuous_const.sub continuous_fst).norm.measurable
    exact measurableSet_le hm measurable_const
  have hsplit := MeasureTheory.integral_add_compl hAmeas hg_int
  
  have hcomp : ∫ z in Aᶜ, lawD t z * Mval z ∂(volume : Measure Phase) ≤ 2 * MD := by
    have hle : ∀ z ∈ Aᶜ, lawD t z * Mval z ≤ 2 * lawD t z := by
      intro z hz
      have hY : 1 < ‖ξ.1 - z.1‖ := by
        have hz' : ¬ ‖ξ.1 - z.1‖ ≤ 1 := hz
        exact lt_of_not_ge hz'
      have hbase1 : (1 : ℝ) ≤ predictionRadius row N lval (ξ.2 - z.2) + ‖ξ.1 - z.1‖ := by
        linarith [hBpos (ξ.2 - z.2), hY.le]
      have hp : (predictionRadius row N lval (ξ.2 - z.2) + ‖ξ.1 - z.1‖) ^ e ≤ 1 := by
        have h := Real.rpow_le_one_of_one_le_of_nonpos hbase1 hdex
        simpa using h
      have hM2 : Mval z ≤ 2 := by
        dsimp only [Mval]
        unfold predictionM
        linarith
      calc lawD t z * Mval z ≤ lawD t z * 2 := mul_le_mul_of_nonneg_left hM2 (hfn0 z)
        _ = 2 * lawD t z := by ring
    have hInt1 : IntegrableOn (fun z : Phase => lawD t z * Mval z) Aᶜ (volume : Measure Phase) :=
      hg_int.integrableOn
    have hInt2 : IntegrableOn (fun z : Phase => 2 * lawD t z) Aᶜ (volume : Measure Phase) :=
      (hfi.const_mul 2).integrableOn
    have h1 := setIntegral_mono_on hInt1 hInt2 hAmeas.compl hle
    have h2 : ∫ z in Aᶜ, 2 * lawD t z ∂(volume : Measure Phase)
        ≤ ∫ z : Phase, 2 * lawD t z ∂(volume : Measure Phase) :=
      setIntegral_le_integral (hfi.const_mul 2) (Eventually.of_forall fun z => by
        exact mul_nonneg (by norm_num) (hfn0 z))
    have h3 : ∫ z : Phase, 2 * lawD t z ∂(volume : Measure Phase) ≤ 2 * MD := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hMD t ht) (by norm_num)
    linarith
  
  let H : Phase → ℝ := fun z =>
    lawD t z * (predictionRadius row N lval (ξ.2 - z.2) + ‖ξ.1 - z.1‖) ^ e
  have hHnonneg : ∀ z : Phase, 0 ≤ H z := by
    intro z
    dsimp only [H]
    have hpos : 0 < predictionRadius row N lval (ξ.2 - z.2) + ‖ξ.1 - z.1‖ := by
      linarith [hBpos (ξ.2 - z.2), norm_nonneg (ξ.1 - z.1)]
    exact mul_nonneg (hfn0 z) (Real.rpow_nonneg hpos.le e)
  have hHcont : Continuous H := by
    dsimp only [H]
    have hBcont : Continuous (fun z : Phase =>
        predictionRadius row N lval (ξ.2 - z.2)) :=
      (contDiff_predictionRadius row N lval hθ0).continuous.comp
        (continuous_const.sub continuous_snd)
    have hnormcont : Continuous (fun z : Phase => ‖ξ.1 - z.1‖) :=
      (continuous_const.sub continuous_fst).norm
    have hbase : Continuous (fun z : Phase =>
        predictionRadius row N lval (ξ.2 - z.2) + ‖ξ.1 - z.1‖) :=
      hBcont.add hnormcont
    refine hfcont.mul ?_
    refine Continuous.rpow_const hbase ?_
    intro z
    left
    have hpos : 0 < predictionRadius row N lval (ξ.2 - z.2) + ‖ξ.1 - z.1‖ := by
      linarith [hBpos (ξ.2 - z.2), norm_nonneg (ξ.1 - z.1)]
    exact hpos.ne'
  let HA : Phase → ℝ := A.indicator H
  have hHA_meas : AEStronglyMeasurable HA (volume : Measure Phase) :=
    (hHcont.measurable.indicator hAmeas).aestronglyMeasurable
  have hHA_int : Integrable HA (volume : Measure Phase) := by
    refine Integrable.mono' hg_int hHA_meas ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => hHnonneg _) z)]
    by_cases hz : z ∈ A
    · have hEq : A.indicator (fun x => H x) z = H z := Set.indicator_of_mem hz _
      rw [hEq]
      dsimp only [H, Mval]
      unfold predictionM
      rw [mul_add, mul_one]
      exact le_add_of_nonneg_left (hfn0 z)
    · have hEq : A.indicator (fun x => H x) z = 0 := Set.indicator_of_notMem hz _
      rw [hEq]
      exact mul_nonneg (hfn0 z) (hMnonneg z)
  have hHA_eq_set : ∫ z in A, H z ∂(volume : Measure Phase)
      = ∫ z : Phase, HA z ∂(volume : Measure Phase) := by
    rw [integral_indicator hAmeas]
  have hmain_set : ∫ z in A, lawD t z * Mval z ∂(volume : Measure Phase)
      ≤ MD + ∫ z : Phase, HA z ∂(volume : Measure Phase) := by
    have hEqOn : ∀ z ∈ A, lawD t z * Mval z = lawD t z + H z := by
      intro z hz
      dsimp only [H, Mval]
      unfold predictionM
      ring
    have hH_inton : IntegrableOn H A (volume : Measure Phase) := by
      have h : Integrable (A.indicator H) (volume : Measure Phase) := hHA_int
      exact (integrable_indicator_iff hAmeas).mp h
    have hAdd : ∫ z in A, (lawD t z + H z) ∂(volume : Measure Phase)
        = ∫ z in A, lawD t z ∂(volume : Measure Phase)
          + ∫ z in A, H z ∂(volume : Measure Phase) := by
      exact integral_add hfi.integrableOn hH_inton
    have hcongr : ∫ z in A, lawD t z * Mval z ∂(volume : Measure Phase)
        = ∫ z in A, (lawD t z + H z) ∂(volume : Measure Phase) := by
      refine setIntegral_congr_fun hAmeas ?_
      intro z hz
      exact hEqOn z hz
    rw [hcongr, hAdd, ← hHA_eq_set]
    have hfA : ∫ z in A, lawD t z ∂(volume : Measure Phase)
        ≤ ∫ z : Phase, lawD t z ∂(volume : Measure Phase) :=
      setIntegral_le_integral hfi (Eventually.of_forall hfn0)
    have hmass : ∫ z : Phase, lawD t z ∂(volume : Measure Phase) ≤ MD := hMD t ht
    linarith
  
  have hFubini : ∫ z : Phase, HA z ∂(volume : Measure Phase)
      = ∫ v : Pos, ∫ x : Pos, HA (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
    rw [Measure.volume_eq_prod Pos Pos]
    rw [Measure.volume_eq_prod Pos Pos] at hHA_int
    exact MeasureTheory.integral_prod_symm HA hHA_int
  have hinner_bound : ∀ᵐ v : Pos ∂(volume : Measure Pos),
      (∫ x : Pos, HA (x, v) ∂(volume : Measure Pos))
        ≤ M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) *
            (3 * V * (1 / 3 + Real.log (N : ℝ))) := by
    have hHA_int_prod : Integrable HA ((volume : Measure Pos).prod (volume : Measure Pos)) := by
      rw [← Measure.volume_eq_prod Pos Pos]; exact hHA_int
    have hae_slice := hHA_int_prod.prod_left_ae
    filter_upwards [hae_slice] with v hv
    
    let Bv : ℝ := predictionRadius row N lval (ξ.2 - v)
    have hBvpos : 0 < Bv := hBpos (ξ.2 - v)
    have hBv1 : Bv ≤ 1 := hBle1 (ξ.2 - v)
    let G : Pos → ℝ := fun y =>
      (Metric.closedBall (0 : Pos) 1).indicator (fun Y : Pos => (Bv + ‖Y‖) ^ e) y
    have hGint : Integrable (fun x : Pos => G (ξ.1 - x)) (volume : Measure Pos) := by
      have hG0 : Integrable G (volume : Measure Pos) := by
        have hd3 : (row.d : ℝ) ≤ 3 := by linarith
        have heq : G = fun Y : Pos => (Metric.closedBall (0 : Pos) 1).indicator
            (fun Y : Pos => (Bv + ‖Y‖) ^ (-3 + (row.d : ℝ))) Y := rfl
        rw [heq]
        exact s2_closedBall_kernel_integrable hBvpos hd3
      exact hG0.comp_sub_left ξ.1
    have hmajor_int : Integrable (fun x : Pos =>
        M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) * G (ξ.1 - x)) (volume : Measure Pos) :=
      hGint.const_mul _
    have hmajor_nonneg : ∀ x : Pos, 0 ≤ M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) * G (ξ.1 - x) := by
      intro x
      have hG0 : 0 ≤ G (ξ.1 - x) := by
        dsimp only [G]
        exact Set.indicator_nonneg (fun Y _ =>
          Real.rpow_nonneg (by linarith [hBvpos, norm_nonneg Y]) e) _
      exact mul_nonneg (mul_nonneg hM00 (Real.rpow_nonneg (by positivity) _)) hG0
    have hslice_le : ∀ x : Pos, HA (x, v) ≤
        M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) * G (ξ.1 - x) := by
      intro x
      by_cases hx : (x, v) ∈ A
      · have hnorm : ‖ξ.1 - x‖ ≤ 1 := hx
        have hmem : ξ.1 - x ∈ Metric.closedBall (0 : Pos) 1 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
        have hHAval : HA (x, v) = H (x, v) := Set.indicator_of_mem hx _
        rw [hHAval]
        dsimp only [H]
        have hfv := hM0 t ht x v
        have hfv' : lawD t (x, v) ≤ M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
          have hpos : 0 ≤ lawD t (x, v) := hbase.lawD_nonneg ht (x, v)
          rw [Real.norm_eq_abs, abs_of_nonneg hpos] at hfv
          exact hfv
        have hGval : G (ξ.1 - x) = (Bv + ‖ξ.1 - x‖) ^ e := by
          dsimp only [G]
          have hmem' : (ξ.1 - x) ∈ Metric.closedBall (0 : Pos) 1 := hmem
          rw [Set.indicator_of_mem hmem']
        rw [hGval]
        have hkern : 0 ≤ (Bv + ‖ξ.1 - x‖) ^ e :=
          Real.rpow_nonneg (by linarith [hBvpos, norm_nonneg (ξ.1 - x)]) e
        calc lawD t (x, v) * (predictionRadius row N lval (ξ.2 - v) + ‖ξ.1 - x‖) ^ e
            = lawD t (x, v) * (Bv + ‖ξ.1 - x‖) ^ e := rfl
          _ ≤ (M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)) * (Bv + ‖ξ.1 - x‖) ^ e :=
              mul_le_mul_of_nonneg_right hfv' hkern
          _ = M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) * (Bv + ‖ξ.1 - x‖) ^ e := by ring
      · have hHAval : HA (x, v) = 0 := Set.indicator_of_notMem hx _
        rw [hHAval]
        exact hmajor_nonneg x
    have hint_le := integral_mono hv hmajor_int hslice_le
    
    have hshift := s2_radial_integral_shift_le hBvpos hBv1 hd0 hd5 ξ.1
    have hlog_le : Real.log (1 / Bv) ≤ Real.log (N : ℝ) := by
      have h1 : 1 / Bv ≤ 1 / lval := one_div_le_one_div_of_le hlpos (hBge (ξ.2 - v))
      have h2 := Real.log_le_log (one_div_pos.mpr hBvpos) h1
      exact h2.trans (s2_log_inv_radius_le hrow hN1 hlval)
    have hradN : 3 * V * (1 / 3 + Real.log (1 / Bv))
        ≤ 3 * V * (1 / 3 + Real.log (N : ℝ)) := by
      gcongr
    have hmajor_eq : (∫ x : Pos,
          M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) * G (ξ.1 - x) ∂(volume : Measure Pos))
        = M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) *
            ∫ x : Pos, G (ξ.1 - x) ∂(volume : Measure Pos) := by
      rw [integral_const_mul]
    have hG_le : (∫ x : Pos, G (ξ.1 - x) ∂(volume : Measure Pos))
        ≤ 3 * V * (1 / 3 + Real.log (1 / Bv)) := by
      dsimp only [G, Bv]
      exact hshift
    have hmajor_nonneg_const : 0 ≤ M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) :=
      mul_nonneg hM00 (Real.rpow_nonneg (by positivity) _)
    calc (∫ x : Pos, HA (x, v) ∂(volume : Measure Pos))
        ≤ ∫ x : Pos, M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) * G (ξ.1 - x)
            ∂(volume : Measure Pos) := hint_le
      _ = M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) *
            ∫ x : Pos, G (ξ.1 - x) ∂(volume : Measure Pos) := hmajor_eq
      _ ≤ M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) *
            (3 * V * (1 / 3 + Real.log (1 / Bv))) :=
          mul_le_mul_of_nonneg_left hG_le hmajor_nonneg_const
      _ ≤ M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) *
            (3 * V * (1 / 3 + Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hradN hmajor_nonneg_const
  have houter_int : Integrable (fun v : Pos =>
      ∫ x : Pos, HA (x, v) ∂(volume : Measure Pos)) (volume : Measure Pos) := by
    have hHA_int_prod : Integrable HA ((volume : Measure Pos).prod (volume : Measure Pos)) := by
      rw [← Measure.volume_eq_prod Pos Pos]; exact hHA_int
    exact hHA_int_prod.integral_prod_right
  have hbound_int : Integrable (fun v : Pos =>
      M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) *
        (3 * V * (1 / 3 + Real.log (N : ℝ)))) (volume : Measure Pos) := by
    have h := s2_integrable_vel_majorant.const_mul
      (M0 * (3 * V * (1 / 3 + Real.log (N : ℝ))))
    simpa [mul_left_comm, mul_comm, mul_assoc] using h
  have hbound_integral : (∫ v : Pos,
        M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) *
          (3 * V * (1 / 3 + Real.log (N : ℝ))) ∂(volume : Measure Pos))
      ≤ 6 * M0 * V * I4 * (1 + Real.log (N : ℝ)) := by
    have hfun : (fun v : Pos => M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) *
          (3 * V * (1 / 3 + Real.log (N : ℝ))))
        = fun v : Pos => (M0 * (3 * V * (1 / 3 + Real.log (N : ℝ)))) *
            (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
      funext v; ring
    rw [hfun, integral_const_mul]
    have hI4eq : (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) ∂(volume : Measure Pos)) = I4 := rfl
    rw [hI4eq]
    have hlog1 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
    have hsmall : 1 / 3 + Real.log (N : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by
      linarith
    have hV3 : 0 ≤ 3 * V := by positivity
    have hM0V : 0 ≤ M0 * (3 * V) := mul_nonneg hM00 hV3
    have hstep : M0 * (3 * V * (1 / 3 + Real.log (N : ℝ))) * I4
        ≤ M0 * (3 * V * (2 * (1 + Real.log (N : ℝ)))) * I4 := by
      gcongr
    calc M0 * (3 * V * (1 / 3 + Real.log (N : ℝ))) * I4
        ≤ M0 * (3 * V * (2 * (1 + Real.log (N : ℝ)))) * I4 := hstep
      _ = 6 * M0 * V * I4 * (1 + Real.log (N : ℝ)) := by ring
  have houter_le : (∫ v : Pos, ∫ x : Pos, HA (x, v)
        ∂(volume : Measure Pos) ∂(volume : Measure Pos))
      ≤ 6 * M0 * V * I4 * (1 + Real.log (N : ℝ)) := by
    have h1 := integral_mono_ae houter_int hbound_int hinner_bound
    exact h1.trans hbound_integral
  have hHA_bound : (∫ z : Phase, HA z ∂(volume : Measure Phase))
      ≤ 6 * M0 * V * I4 * (1 + Real.log (N : ℝ)) := by
    rw [hFubini]
    exact houter_le
  have htotal : ∫ z : Phase, lawD t z * Mval z ∂(volume : Measure Phase)
      ≤ 3 * MD + 6 * M0 * V * I4 * (1 + Real.log (N : ℝ)) := by
    rw [← hsplit]
    linarith [hmain_set, hHA_bound, hcomp]
  change (∫ z : Phase, lawD t z * Mval z ∂(volume : Measure Phase)) ≤
    (3 * MD + 6 * M0 * V * I4) * (1 + Real.log (N : ℝ))
  calc ∫ z : Phase, lawD t z * Mval z ∂(volume : Measure Phase)
      ≤ 3 * MD + 6 * M0 * V * I4 * (1 + Real.log (N : ℝ)) := htotal
    _ ≤ (3 * MD + 6 * M0 * V * I4) * (1 + Real.log (N : ℝ)) := by
        have h1 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
        nlinarith [mul_nonneg hMD0 hlogN0]

end RieszChaos
