module

public import RieszChaos.ProofsB.Cut.AsmPairScale
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped ENNReal

theorem cut_asm_l1_le_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → ℝ} (hW : Measurable W) {C : ℝ}
    (hC : 0 ≤ C) (h : eLpNorm W 2 μ ≤ ENNReal.ofReal C) :
    (∫ z, |W z| ∂μ) ≤ C := by
  have hm : MemLp W 2 μ := memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (h.trans_lt ENNReal.ofReal_lt_top)
  apply (ENNReal.ofReal_le_ofReal_iff hC).1
  calc
    _ = eLpNorm W 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal ((hm.integrable (by norm_num)).abs)
          (ae_of_all _ fun _ => abs_nonneg _)]
      exact lintegral_congr (fun _ => (Real.eNorm_eq_ofReal_abs _).symm)
    _ ≤ _ := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans h

set_option maxHeartbeats 500000 in
/-- The two E6a second norms give the first-norm bounds needed in E6b. -/
theorem cut_asm_pair_l1_from_E6a (E6 : cut_E6a) (D : CutTrial)
    (hP : ∀ n N s, 1 ≤ N → s ∈ Icc 0 D.T → Measurable (cutP D.row (cut_raw D n N) s))
    (hA : ∀ n N s, 1 ≤ N → s ∈ Icc 0 D.T →
      Measurable (cutA D.row (cut_raw D n N) s)) :
    cut_uniform D (cut_asm_gain_scale D.row) fun n N s B =>
      configL1Norm (D.F N) s (cutP D.row (cut_raw D n N) s) ≤ signH D.row N*B ∧
      configL1Norm (D.F N) s (cutA D.row (cut_raw D n N) s) ≤ B := by
  have H := E6 D
  unfold cut_uniform at H ⊢
  filter_upwards [H] with n H
  intro η hη
  obtain ⟨C,hC,HC⟩ := H η hη
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [HC,eventually_ge_atTop (1:ℕ)] with N HN hN
  intro s hs
  let h := signH D.row N
  let μ := productLaw (D.F N) s N
  let P := cutP D.row (cut_raw D n N) s
  let A := cutA D.row (cut_raw D n N) s
  let B := C*(N : ℝ)^η*cut_pair_scale D.row N
  let T := 3*C*(N : ℝ)^η*cut_asm_gain_scale D.row N
  have hh : 0 < h := signH_pos D.row hN
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hB : 0 ≤ B := by dsimp [B]; unfold cut_pair_scale; positivity [signH_pos D.row hN,signRstar_pos D.row hN]
  have hB' : B ≤ h*T := by
    have H := (div_le_iff₀ hh).1 (cut_asm_pair_gain D.row D.hrow hN)
    calc
      _ ≤ (C*(N : ℝ)^η)*(3*cut_asm_gain_scale D.row N*h) :=
        mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by unfold T; ring
  have hr := HN s hs
  change eLpNorm P 2 μ ≤ ENNReal.ofReal B ∧
    eLpNorm (fun Z => h*A Z) 2 μ ≤ ENNReal.ofReal B at hr
  have hp₁ : (∫ z, |P z| ∂μ) ≤ B :=
    cut_asm_l1_le_two (hP n N s hN hs) hB hr.1
  have ha₁ : (∫ z, |h*A z| ∂μ) ≤ B :=
    cut_asm_l1_le_two (measurable_const.mul (hA n N s hN hs)) hB hr.2
  simp_rw [abs_mul, abs_of_nonneg hh.le] at ha₁
  rw [integral_const_mul] at ha₁
  exact ⟨hp₁.trans hB', (le_of_mul_le_mul_left (ha₁.trans hB') hh)⟩

end RieszChaos.ProofsB
