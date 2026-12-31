module

public import RieszChaos.ProofsB.S11.OneRow.OneRowGood

public import RieszChaos.ProofsB.S10.Corrected.Defs

public import RieszChaos.ProofsB.Cut.CutMicroRows

public import RieszChaos.ProofsB.M7Score.S11RowMigrateDefs

public import RieszChaos.ProofsB.M7Score.Pair.S11UIntegral

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Integrability and pointwise assembly helpers -/

lemma m7sc_integrable_cutoff_mul
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ}
    (hgoodmeas : MeasurableSet {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z})
    (hDmeas : Measurable (fun Z : Config N =>
      derivFactor row N u (predRelPos χ row flow n s N i j u Z)))
    (hcutmeas : Measurable (fun Z : Config N =>
      1 - transEta χ row N u * switchCij χ row N i j Z))
    (hcut0 : ∀ Z : Config N, 0 ≤ 1 - transEta χ row N u * switchCij χ row N i j Z)
    (hcut1 : ∀ Z : Config N, 1 - transEta χ row N u * switchCij χ row N i j Z ≤ 1)
    (hDnn : ∀ Z : Config N,
      0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z))
    {g : Config N → ℝ} (hgmeas : Measurable g) (hg0 : ∀ Z : Config N, 0 ≤ g Z)
    (hBig : Integrable (fun Z : Config N =>
      goodIndRow α T f χ row flow s N Z *
        derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
      (productLaw f s N)) :
    Integrable (fun Z : Config N =>
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)))
      (productLaw f s N) := by
  have hgmeas' : Measurable (goodIndRow α T f χ row flow s N) := goodIndRow_measurable hgoodmeas
  have hsmall_meas : AEStronglyMeasurable (fun Z : Config N =>
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)))
      (productLaw f s N) :=
    (hgmeas'.mul (hcutmeas.mul (hDmeas.mul hgmeas))).aestronglyMeasurable
  refine hBig.mono' hsmall_meas ?_
  filter_upwards with Z
  have hg := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ) (row := row)
    (flow := flow) (s := s) (N := N) Z
  have hprod : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z :=
    mul_nonneg (hDnn Z) (hg0 Z)
  have hsmall0 : 0 ≤ goodIndRow α T f χ row flow s N Z *
      ((1 - transEta χ row N u * switchCij χ row N i j Z) *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)) :=
    mul_nonneg hg.1 (mul_nonneg (hcut0 Z) hprod)
  rw [Real.norm_eq_abs, abs_of_nonneg hsmall0]
  have hmul : (1 - transEta χ row N u * switchCij χ row N i j Z) *
      (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z) ≤
      derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z :=
    mul_le_of_le_one_left hprod (hcut1 Z)
  calc goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z))
      ≤ goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z) :=
        mul_le_mul_of_nonneg_left hmul hg.1
    _ = goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z := by ring

/-- Pointwise deterministic assembly on the good event. -/
lemma m7sc_good_pointwise_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u C0 Cdet : ℝ}
    (Z : Config N)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hCdet : 0 ≤ Cdet)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hdet : PredictionGoodRow 1 α T f χ row flow s N Z →
      (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z| ≤
        Cdet * (1 - transEta χ row N u * switchCij χ row N i j Z) *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          (variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
            variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u))
    (htrpred : PredictionGoodRow 1 α T f χ row flow s N Z →
      variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u ≤
          2 * trpredRHS α T f χ row flow n s N i j Z C0 +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z i‖ ∧
        variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u ≤
          2 * trpredRHS α T f χ row flow n s N j i Z C0 +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z j‖)
    (hRHS_i : PredictionGoodRow 1 α T f χ row flow s N Z →
      trpredRHS α T f χ row flow n s N i j Z C0 ≤
        trpredSoft α f χ row N flow.Φ s n i j Z C0 +
          trpredBare α f χ row N flow.Φ s n i j Z C0)
    (hRHS_j : PredictionGoodRow 1 α T f χ row flow s N Z →
      trpredRHS α T f χ row flow n s N j i Z C0 ≤
        trpredSoft α f χ row N flow.Φ s n j i Z C0 +
          trpredBare α f χ row N flow.Φ s n j i Z C0) :
    goodIndRow α T f χ row flow s N Z *
      ((1 - transEta χ row N u * switchCij χ row N i j Z) *
        |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|) ≤
    Cdet * (goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (2 * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
                trpredBare α f χ row N flow.Φ s n i j Z C0 +
                trpredSoft α f χ row N flow.Φ s n j i Z C0 +
                trpredBare α f χ row N flow.Φ s n j i Z C0))))) +
      Cdet * (goodIndRow α T f χ row flow s N Z *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ((N : ℝ) ^ (-100 : ℝ) *
            (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)))) := by
  classical
  by_cases hG : PredictionGoodRow 1 α T f χ row flow s N Z
  · have hgood1 : goodIndRow α T f χ row flow s N Z = 1 := by simp [goodIndRow, hG]
    have hcut := m7sc_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
    have hD : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) :=
      derivFactor_nonneg (row := row) hN hu.1 _
    have htr := htrpred hG
    have hRi := hRHS_i hG
    have hRj := hRHS_j hG
    set S : ℝ := trpredSoft α f χ row N flow.Φ s n i j Z C0 +
      trpredBare α f χ row N flow.Φ s n i j Z C0 +
      trpredSoft α f χ row N flow.Φ s n j i Z C0 +
      trpredBare α f χ row N flow.Φ s n j i Z C0 with hSdef
    have hS0 : 0 ≤ S := by
      dsimp [S]
      have h1 := m7sc_trpredSoft_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := i) (j := j) (Z := Z)
      have h2 := m7sc_trpredBare_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := i) (j := j) (Z := Z)
      have h3 := m7sc_trpredSoft_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := j) (j := i) (Z := Z)
      have h4 := m7sc_trpredBare_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := j) (j := i) (Z := Z)
      linarith
    set Dv : ℝ := derivFactor row N u (predRelPos χ row flow n s N i j u Z)
    set cut : ℝ := 1 - transEta χ row N u * switchCij χ row N i j Z
    set tiny : ℝ := (N : ℝ) ^ (-100 : ℝ) *
      (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)
    have htiny0 : 0 ≤ tiny := by
      dsimp [tiny]
      have hpow : 0 ≤ (N : ℝ) ^ (-100 : ℝ) := Real.rpow_nonneg (by positivity) _
      positivity
    have hvar_sum : variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
        variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u ≤
        2 * S + tiny := by
      dsimp [S, tiny]
      have h1 := htr.1
      have h2 := htr.2
      have h3 := hRi
      have h4 := hRj
      linarith
    have hmain : cut * |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z| ≤
        Cdet * (cut * (Dv * (2 * S))) + Cdet * (Dv * tiny) := by
      have hA : cut * |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z| ≤
          Cdet * (cut * (Dv * (variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
            variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u))) := by
        have h := hdet hG
        dsimp [cut, Dv] at h ⊢
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
      have hcutD : 0 ≤ cut * Dv := mul_nonneg hcut.1 hD
      have h1 : cut * (Dv * (variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
          variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u)) ≤
          cut * (Dv * (2 * S + tiny)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hvar_sum hD) hcut.1
      have h2 : Cdet * (cut * (Dv * (variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
          variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u))) ≤
          Cdet * (cut * (Dv * (2 * S + tiny))) :=
        mul_le_mul_of_nonneg_left h1 hCdet
      have h3 : Cdet * (cut * (Dv * (2 * S + tiny))) =
          Cdet * (cut * (Dv * (2 * S))) + Cdet * (cut * (Dv * tiny)) := by ring
      have h4 : Cdet * (cut * (Dv * tiny)) ≤ Cdet * (Dv * tiny) := by
        refine mul_le_mul_of_nonneg_left ?_ hCdet
        calc cut * (Dv * tiny) ≤ 1 * (Dv * tiny) :=
              mul_le_mul_of_nonneg_right hcut.2 (mul_nonneg hD htiny0)
          _ = Dv * tiny := one_mul _
      calc cut * |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|
          ≤ Cdet * (cut * (Dv * (variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
              variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u))) := hA
        _ ≤ Cdet * (cut * (Dv * (2 * S + tiny))) := h2
        _ = Cdet * (cut * (Dv * (2 * S))) + Cdet * (cut * (Dv * tiny)) := h3
        _ ≤ Cdet * (cut * (Dv * (2 * S))) + Cdet * (Dv * tiny) := by linarith [h4]
    have hrewrite : goodIndRow α T f χ row flow s N Z *
        (cut * (Dv * (2 * S))) = goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (2 * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
              trpredBare α f χ row N flow.Φ s n i j Z C0 +
              trpredSoft α f χ row N flow.Φ s n j i Z C0 +
              trpredBare α f χ row N flow.Φ s n j i Z C0)))) := by
      dsimp [cut, Dv, S]
    have hrewrite2 : goodIndRow α T f χ row flow s N Z * (Dv * tiny) =
        goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ((N : ℝ) ^ (-100 : ℝ) *
              (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖))) := by
      dsimp [Dv, tiny]
    rw [hgood1] at hrewrite hrewrite2
    simp only [one_mul] at hrewrite hrewrite2
    rw [hgood1]
    simp only [one_mul]
    rw [hrewrite, hrewrite2]
    exact hmain
  · have hgood0 : goodIndRow α T f χ row flow s N Z = 0 := by simp [goodIndRow, hG]
    rw [hgood0]
    simp


/-- Pointwise deterministic assembly on the good event. -/
lemma m7sc_good_pointwise_le_ctr
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u C0 Cdet : ℝ}
    (Z : Config N)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hCdet : 0 ≤ Cdet) {Ctr : ℝ} (hCtr0 : 0 ≤ Ctr)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hdet : PredictionGoodRow 1 α T f χ row flow s N Z →
      (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z| ≤
        Cdet * (1 - transEta χ row N u * switchCij χ row N i j Z) *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          (variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
            variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u))
    (htrpred : PredictionGoodRow 1 α T f χ row flow s N Z →
      variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u ≤
          Ctr * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
            trpredBare α f χ row N flow.Φ s n i j Z C0) +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z i‖ ∧
        variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u ≤
          Ctr * (trpredSoft α f χ row N flow.Φ s n j i Z C0 +
            trpredBare α f χ row N flow.Φ s n j i Z C0) +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z j‖) :
    goodIndRow α T f χ row flow s N Z *
      ((1 - transEta χ row N u * switchCij χ row N i j Z) *
        |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|) ≤
    Cdet * (goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (Ctr * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
                trpredBare α f χ row N flow.Φ s n i j Z C0 +
                trpredSoft α f χ row N flow.Φ s n j i Z C0 +
                trpredBare α f χ row N flow.Φ s n j i Z C0))))) +
      Cdet * (goodIndRow α T f χ row flow s N Z *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ((N : ℝ) ^ (-100 : ℝ) *
            (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)))) := by
  classical
  by_cases hG : PredictionGoodRow 1 α T f χ row flow s N Z
  · have hgood1 : goodIndRow α T f χ row flow s N Z = 1 := by simp [goodIndRow, hG]
    have hcut := m7sc_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
    have hD : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) :=
      derivFactor_nonneg (row := row) hN hu.1 _
    have htr := htrpred hG
    set S : ℝ := trpredSoft α f χ row N flow.Φ s n i j Z C0 +
      trpredBare α f χ row N flow.Φ s n i j Z C0 +
      trpredSoft α f χ row N flow.Φ s n j i Z C0 +
      trpredBare α f χ row N flow.Φ s n j i Z C0 with hSdef
    have hS0 : 0 ≤ S := by
      dsimp [S]
      have h1 := m7sc_trpredSoft_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := i) (j := j) (Z := Z)
      have h2 := m7sc_trpredBare_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := i) (j := j) (Z := Z)
      have h3 := m7sc_trpredSoft_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := j) (j := i) (Z := Z)
      have h4 := m7sc_trpredBare_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := j) (j := i) (Z := Z)
      linarith
    set Dv : ℝ := derivFactor row N u (predRelPos χ row flow n s N i j u Z)
    set cut : ℝ := 1 - transEta χ row N u * switchCij χ row N i j Z
    set tiny : ℝ := (N : ℝ) ^ (-100 : ℝ) *
      (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)
    have htiny0 : 0 ≤ tiny := by
      dsimp [tiny]
      have hpow : 0 ≤ (N : ℝ) ^ (-100 : ℝ) := Real.rpow_nonneg (by positivity) _
      positivity
    have hvar_sum : variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
        variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u ≤
        Ctr * S + tiny := by
      dsimp [S, tiny]
      have h1 := htr.1
      have h2 := htr.2
      nlinarith
    have hmain : cut * |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z| ≤
        Cdet * (cut * (Dv * (Ctr * S))) + Cdet * (Dv * tiny) := by
      have hA : cut * |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z| ≤
          Cdet * (cut * (Dv * (variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
            variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u))) := by
        have h := hdet hG
        dsimp [cut, Dv] at h ⊢
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
      have hcutD : 0 ≤ cut * Dv := mul_nonneg hcut.1 hD
      have h1 : cut * (Dv * (variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
          variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u)) ≤
          cut * (Dv * (Ctr * S + tiny)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hvar_sum hD) hcut.1
      have h2 : Cdet * (cut * (Dv * (variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
          variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u))) ≤
          Cdet * (cut * (Dv * (Ctr * S + tiny))) :=
        mul_le_mul_of_nonneg_left h1 hCdet
      have h3 : Cdet * (cut * (Dv * (Ctr * S + tiny))) =
          Cdet * (cut * (Dv * (Ctr * S))) + Cdet * (cut * (Dv * tiny)) := by ring
      have h4 : Cdet * (cut * (Dv * tiny)) ≤ Cdet * (Dv * tiny) := by
        refine mul_le_mul_of_nonneg_left ?_ hCdet
        calc cut * (Dv * tiny) ≤ 1 * (Dv * tiny) :=
              mul_le_mul_of_nonneg_right hcut.2 (mul_nonneg hD htiny0)
          _ = Dv * tiny := one_mul _
      calc cut * |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|
          ≤ Cdet * (cut * (Dv * (variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
              variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u))) := hA
        _ ≤ Cdet * (cut * (Dv * (Ctr * S + tiny))) := h2
        _ = Cdet * (cut * (Dv * (Ctr * S))) + Cdet * (cut * (Dv * tiny)) := h3
        _ ≤ Cdet * (cut * (Dv * (Ctr * S))) + Cdet * (Dv * tiny) := by linarith [h4]
    have hrewrite : goodIndRow α T f χ row flow s N Z *
        (cut * (Dv * (Ctr * S))) = goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (Ctr * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
              trpredBare α f χ row N flow.Φ s n i j Z C0 +
              trpredSoft α f χ row N flow.Φ s n j i Z C0 +
              trpredBare α f χ row N flow.Φ s n j i Z C0)))) := by
      dsimp [cut, Dv, S]
    have hrewrite2 : goodIndRow α T f χ row flow s N Z * (Dv * tiny) =
        goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ((N : ℝ) ^ (-100 : ℝ) *
              (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖))) := by
      dsimp [Dv, tiny]
    rw [hgood1] at hrewrite hrewrite2
    simp only [one_mul] at hrewrite hrewrite2
    rw [hgood1]
    simp only [one_mul]
    rw [hrewrite, hrewrite2]
    exact hmain
  · have hgood0 : goodIndRow α T f χ row flow s N Z = 0 := by simp [goodIndRow, hG]
    rw [hgood0]
    simp


lemma m7sc_integrable_goodTerm_add
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {A B : Config N → ℝ}
    (hA : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A) (productLaw f s N))
    (hB : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u B) (productLaw f s N)) :
    Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => A Z + B Z))
      (productLaw f s N) := by
  have hEq : RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => A Z + B Z) =
      fun Z => RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A Z +
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u B Z := by
    funext Z
    unfold RieszChaos.ProofsB.S11RowMigrate.goodTermRow
    ring
  rw [hEq]
  exact hA.add hB

lemma m7sc_integral_goodTerm_add
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {A B : Config N → ℝ}
    (hA : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A) (productLaw f s N))
    (hB : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u B) (productLaw f s N)) :
    (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => A Z + B Z) Z
        ∂(productLaw f s N)) =
      (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A Z ∂(productLaw f s N)) +
      (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u B Z ∂(productLaw f s N)) := by
  have hEq : RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => A Z + B Z) =
      fun Z => RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A Z +
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u B Z := by
    funext Z
    unfold RieszChaos.ProofsB.S11RowMigrate.goodTermRow
    ring
  rw [hEq]
  exact integral_add hA hB


end RieszChaos.ProofsB.S11
