module

public import RieszChaos.ProofsB.CutTransport.GfinM1Abs
public import RieszChaos.ProofsB.TwoLaw.M7ScoreM7ScoreInput
public import RieszChaos.ProofsB.TwoLaw.M7ScoreScorePartsRow

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-- The starred good-part bound for a symbol `symA`: for every `η > 0` the one-row
good part of the cut transcost is `O(N^η)` times `transcostBound`. -/
def GStar (lawN : ℕ → ℝ → Phase → ℝ) (symA : ℕ → ℝ → Phase → Pos) (α T : ℝ)
    (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Ctot : ℝ, 0 ≤ Ctot ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖m7sc_scoreGoodPartRow_gen lawN symA α T f χ row flow n s N‖ ≤
        Ctot * (N : ℝ) ^ η * ‖transcostBound row N‖

/-- Item M1: a symbol which is, eventually in `N` and uniformly in the profile interval,
`C¹` with a bound `C` and a `C`-Lipschitz bound in `phaseDist` satisfies `GLT`. -/
theorem gfm_GLT_of_boundedLipschitz (symA : ℕ → ℝ → Phase → Pos) (α T : ℝ)
    (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (hsym : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval T,
      ContDiff ℝ 1 (symA N t) ∧ (∀ z : Phase, ‖symA N t z‖ ≤ C) ∧
      (∀ z w : Phase, ‖symA N t z - symA N t w‖ ≤ C * phaseDist z w)) :
    GLT symA α T f χ row flow n := by
  obtain ⟨C0, hC0, hev⟩ := hsym
  obtain ⟨Cχ, hCχ0, hCχ⟩ := RieszChaos.N2.smoothCutoff_exists_deriv_bound hχ
  let CC : ℝ := (3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)
  have hCC0 : 0 ≤ CC := by
    dsimp [CC]
    refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
    linarith [hα.pos, hCχ0]
  let C : ℝ := 16 * C0 + 2 * C0 * CC + 16 * C0 * Cχ
  have hC : 0 ≤ C := by
    dsimp [C]
    have := hCC0
    positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_scale_small row hrow,
    eventually_signRstar_le_signW row hrow, eventually_ge_atTop 1]
    with N hevN hscaleN hRwN hN1
  obtain ⟨hsmall, h2R⟩ := hscaleN
  intro s hs i j hij u hu Z
  have hcut0 : 0 ≤ 1 - transEta χ row N u * switchCij χ row N i j Z := by
    have hη := transEta_mem_Icc (χ := χ) hχ row hN1 hu.1.le
    have hCj := switchCij_mem_Icc hχ row hN1 i j Z
    nlinarith
  have hdiff : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      DifferentiableAt ℝ (fun w : Phase => symA N t w) z :=
    fun t ht z => ((hevN t ht).1.differentiable (by norm_num)) z
  have hψb : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖symA N t z‖ ≤ C0 :=
    fun t ht z => (hevN t ht).2.1 z
  have hψL : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖symA N t z - symA N t z'‖ ≤ C0 * phaseDist z z' :=
    fun t ht z z' => (hevN t ht).2.2 z z'
  have hbound := gfm_abs_fderiv_predictionPhi_apply_le (α := α) (T := T) (sym := symA N)
    (χ := χ) (row := row) (Cψ := C0) (L := C0) (Cχ := Cχ)
    hdiff hχ hα hrow hd hN1 hC0 hC0 hCχ0 hCχ hψb hψL hsmall h2R hRwN hs
    hu.1 hu.2
    (predictedPath α χ row flow.Φ n s N i j i u Z,
      predictedPath α χ row flow.Φ n s N i j j u Z)
    (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z,
      S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z)
  have heq : RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z =
      fderiv ℝ (gfm_predictionPhi α (symA N) χ row N s u)
        (predictedPath α χ row flow.Φ n s N i j i u Z,
          predictedPath α χ row flow.Φ n s N i j j u Z)
        (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z,
          S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) := rfl
  have hLT : |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z| ≤
      C * derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
        (variationSize (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
          variationSize (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u) := by
    rw [heq]
    simpa [C, CC, predRelPos] using hbound
  have hmul := mul_le_mul_of_nonneg_left hLT hcut0
  calc (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|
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
