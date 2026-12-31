module

public import RieszChaos.ProofsB.S11DetBound
public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.S10.Corrected.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-- Deterministic domination of the cut LT integrand by the derivative factor
and the two corrected tested variations, uniform in `s ∈ [0,T]`. -/
theorem m7sc_eventually_cutLT_bound_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ}
    (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
        (1 - transEta χ row N u * switchCij χ row N i j Z) *
          |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z| ≤
        C * (1 - transEta χ row N u * switchCij χ row N i j Z) *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          (variationSize (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
            variationSize (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u) := by
  obtain ⟨Cψ, hCψ0, hψb⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨L, hL0, hψL⟩ := hbase.score_boundedLipschitz.lipschitz
  obtain ⟨Cχ, hCχ0, hCχ⟩ := RieszChaos.N2.smoothCutoff_exists_deriv_bound hχ
  let CC : ℝ := (3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)
  have hCC0 : 0 ≤ CC := by
    dsimp [CC]
    refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
    linarith [hα.pos, hCχ0]
  let C : ℝ := 16 * L + 2 * Cψ * CC + 16 * L * Cχ
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [eventually_scale_small row hrow,
    eventually_signRstar_le_signW row hrow, eventually_ge_atTop 1]
    with N hscaleN hRwN hN1
  obtain ⟨hsmall, h2R⟩ := hscaleN
  intro s hs i j hij u hu Z
  have hcut0 : 0 ≤ 1 - transEta χ row N u * switchCij χ row N i j Z := by
    have hη := transEta_mem_Icc (χ := χ) hχ row hN1 hu.1.le
    have hCj := switchCij_mem_Icc hχ row hN1 i j Z
    nlinarith
  have hbound := abs_fderiv_predictionPhi_apply_le (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (Cψ := Cψ) (L := L) (Cχ := Cχ)
    hbase hχ hα hrow hd hN1 hCψ0 hL0 hCχ0 hCχ hψb hψL hsmall h2R hRwN hs
    hu.1 hu.2
    (predictedPath α χ row flow.Φ n s N i j i u Z,
      predictedPath α χ row flow.Φ n s N i j j u Z)
    (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z,
      S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z)
  have heq : RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z =
      fderiv ℝ (predictionPhi α f χ row N s u)
        (predictedPath α χ row flow.Φ n s N i j i u Z,
          predictedPath α χ row flow.Φ n s N i j j u Z)
        (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z,
          S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) := rfl
  have hLT : |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z| ≤
      C * derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
        (variationSize (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
          variationSize (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u) := by
    rw [heq]
    simpa [C, CC, predRelPos] using hbound
  have hmul := mul_le_mul_of_nonneg_left hLT hcut0
  calc (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|
      ≤ (1 - transEta χ row N u * switchCij χ row N i j Z) *
          (C * derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (variationSize (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
              variationSize (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u)) := hmul
    _ = C * (1 - transEta χ row N u * switchCij χ row N i j Z) *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          (variationSize (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
            variationSize (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u) := by
        ring

end RieszChaos.ProofsB.S11
