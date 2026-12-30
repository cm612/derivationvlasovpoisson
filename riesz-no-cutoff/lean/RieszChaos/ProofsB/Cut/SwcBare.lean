module

public import RieszChaos.ProofsB.S11.Weighted.WeightedCoulomb
public import RieszChaos.ProofsB.S11Aux

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set S7 S11

/-- The single-row force-weighted prediction fibre estimate on both rows. -/
theorem cut_swc_weighted_prediction_fiber {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hαd : α ≤ 2 - (row.d : ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (flow : IndependentVlasovFlow α T f) {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Icc (0 : ℝ) T →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N →
        ∀ (Z : Config N), S5FiberInput α T f χ row flow n s N i j u Z →
        ∀ ζ : Pos,
          Integrable (fun z : Phase => fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖) (oneParticleMeasure (f s)) ∧
          (∫ z : Phase, fiberGoodK α χ row flow n s N i j u Z z *
              ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (f s))) ≤
            C * (N : ℝ) ^ η * (signRstar row N) ^ (row.d : ℝ) *
              (signA row N + u) ^ (-1 + (row.d : ℝ)) := by
  have hd : 0 ≤ (row.d : ℝ) := predictionRow_d_nonneg hrow
  rcases hd.eq_or_lt with hd₀ | hdpos
  · have hd₀' := hd₀.symm
    simpa only [hd₀', add_zero, mul_one, Real.rpow_zero] using
      S11.fiber_weighted_expect_bound_coulomb hα hf hχ hrow hαd hd₀' η hη
  · simpa only [mul_assoc] using
      S11.fiber_weighted_expect_bound_subcritical hα hf hχ hrow hαd hdpos η hη

set_option maxHeartbeats 400000 in
/-- Time integration of one bare force with the prediction fibre bound.
The factor B is available for a multiplier independent of the omitted mark. -/
theorem cut_swc_weighted_prediction_time {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hαd : α ≤ 2 - (row.d : ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (flow : IndependentVlasovFlow α T f) {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → s ∈ Icc (0 : ℝ) T →
        ∀ (Z : Config N) (ζ : Pos) {B : ℝ}, 0 ≤ B →
        ∀ P : ℝ → ℝ, IntervalIntegrable P volume 0 (signH row N) →
          (∀ u ∈ Ioc 0 (signH row N),
            (S5FiberInput α T f χ row flow n s N i j u Z →
              P u ≤ B * (∫ z : Phase, fiberGoodK α χ row flow n s N i j u Z z *
                  ‖rieszKernel α (position z - ζ)‖ ∂oneParticleMeasure (f s))) ∧
            (¬ Nonempty (S5FiberInput α T f χ row flow n s N i j u Z) → P u ≤ 0)) →
          (∫ u in (0 : ℝ)..signH row N, P u / (N : ℝ)) ≤
            C * (N : ℝ) ^ η * (B / (N : ℝ)) *
              signRstar row N ^ (row.d : ℝ) * signH row N ^ (row.d : ℝ) := by
  classical
  have hη₂ : 0 < η / 2 := by linarith
  obtain ⟨A, hA, hweighted⟩ := cut_swc_weighted_prediction_fiber hα hf hχ hrow hαd hη₂
  obtain ⟨L, hL, htime⟩ := S11.eventually_integral_rpow_le_row row hrow hη₂
  refine ⟨A * L, by positivity, ?_⟩
  filter_upwards [hweighted, htime, eventually_ge_atTop 1] with N hweighted htime hN
  intro flow n s i j hij hs Z ζ B hB P hP hle
  let d : ℝ := row.d
  let H := signH row N
  let a := signA row N
  let R := signRstar row N
  let G := B * A * (N : ℝ) ^ (η / 2) * R ^ d / (N : ℝ)
  have hH : 0 < H := signH_pos row hN
  have ha : 0 < a := signA_pos row hN
  have hR : 0 < R := signRstar_pos row hN
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hGi : IntervalIntegrable (fun u : ℝ => (a + u) ^ (-1 + d)) volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    refine (continuous_const.add continuous_id).continuousOn.rpow_const ?_
    intro u hu
    have h0 : 0 ≤ u := (mem_Icc.mp (by simpa [uIcc_of_le hH.le] using hu)).1
    left
    change a + u ≠ 0
    linarith
  have hpoint (u : ℝ) (hu : u ∈ Ioc 0 H) :
      P u / (N : ℝ) ≤ G * (a + u) ^ (-1 + d) := by
    by_cases hgood : Nonempty (S5FiberInput α T f χ row flow n s N i j u Z)
    · obtain ⟨hgood⟩ := hgood
      have hrowu := (hweighted flow hij hN hs hu.1 hu.2 Z hgood ζ).2
      calc
        _ ≤ (B * (A * (N : ℝ) ^ (η / 2) * R ^ d * (a + u) ^ (-1 + d))) / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (((hle u hu).1 hgood).trans (mul_le_mul_of_nonneg_left hrowu hB)) (by positivity)
        _ = _ := by dsimp [G]; ring
    · exact (div_nonpos_of_nonpos_of_nonneg ((hle u hu).2 hgood) (by positivity)).trans
        (mul_nonneg hG (Real.rpow_nonneg (by linarith [hu.1]) _))
  have hi₁ : IntervalIntegrable (fun u => P u / (N : ℝ)) volume 0 H := hP.div_const _
  have hi₂ := hGi.const_mul G
  calc
    _ ≤ ∫ u in (0 : ℝ)..H, G * (a + u) ^ (-1 + d) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hH.le hi₁ hi₂
        (fun u hu => hpoint u ⟨hu.1, hu.2.le⟩)
    _ = G * (∫ u in (0 : ℝ)..H, (a + u) ^ (-1 + d)) :=
      intervalIntegral.integral_const_mul ..
    _ ≤ G * (L * (N : ℝ) ^ (η / 2) * H ^ d) := mul_le_mul_of_nonneg_left htime hG
    _ = _ := by
      have hηeq : (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) = (N : ℝ) ^ η := by
        rw [← Real.rpow_add (by positivity), add_halves]
      dsimp [G]
      rw [← hηeq]
      ring

end RieszChaos.ProofsB
