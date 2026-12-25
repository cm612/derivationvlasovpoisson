module

public import RieszChaos.ProofsB.S11UIntegral

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Integrability and pointwise assembly helpers -/

lemma integrable_cutoff_mul
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ}
    (hgoodmeas : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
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
      goodInd α T f χ flow s N Z *
        derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
      (productLaw f s N)) :
    Integrable (fun Z : Config N =>
      goodInd α T f χ flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)))
      (productLaw f s N) := by
  have hgmeas' : Measurable (goodInd α T f χ flow s N) := goodInd_measurable hgoodmeas
  have hsmall_meas : AEStronglyMeasurable (fun Z : Config N =>
      goodInd α T f χ flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)))
      (productLaw f s N) :=
    (hgmeas'.mul (hcutmeas.mul (hDmeas.mul hgmeas))).aestronglyMeasurable
  refine hBig.mono' hsmall_meas ?_
  filter_upwards with Z
  have hg := goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
    (flow := flow) (s := s) (N := N) Z
  have hprod : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z :=
    mul_nonneg (hDnn Z) (hg0 Z)
  have hsmall0 : 0 ≤ goodInd α T f χ flow s N Z *
      ((1 - transEta χ row N u * switchCij χ row N i j Z) *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)) :=
    mul_nonneg hg.1 (mul_nonneg (hcut0 Z) hprod)
  rw [Real.norm_eq_abs, abs_of_nonneg hsmall0]
  have hmul : (1 - transEta χ row N u * switchCij χ row N i j Z) *
      (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z) ≤
      derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z :=
    mul_le_of_le_one_left hprod (hcut1 Z)
  calc goodInd α T f χ flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z))
      ≤ goodInd α T f χ flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z) :=
        mul_le_mul_of_nonneg_left hmul hg.1
    _ = goodInd α T f χ flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z := by ring

/-- Pointwise deterministic assembly on the good event. -/
lemma good_pointwise_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u C0 Cdet : ℝ}
    (Z : Config N)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hCdet : 0 ≤ Cdet)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hdet : PredictionGood 1 α T f χ flow s N Z →
      (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |predictionLT α T f χ row flow n s N i j u Z| ≤
        Cdet * (1 - transEta χ row N u * switchCij χ row N i j Z) *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
            variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u))
    (htrpred : PredictionGood 1 α T f χ flow s N Z →
      variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u ≤
          2 * trpredRHS α T f χ row flow n s N i j Z C0 +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z i‖ ∧
        variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u ≤
          2 * trpredRHS α T f χ row flow n s N j i Z C0 +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z j‖)
    (hRHS_i : PredictionGood 1 α T f χ flow s N Z →
      trpredRHS α T f χ row flow n s N i j Z C0 ≤
        trpredSoft α f χ row N flow.Φ s n i j Z C0 +
          trpredBare α f χ row N flow.Φ s n i j Z C0)
    (hRHS_j : PredictionGood 1 α T f χ flow s N Z →
      trpredRHS α T f χ row flow n s N j i Z C0 ≤
        trpredSoft α f χ row N flow.Φ s n j i Z C0 +
          trpredBare α f χ row N flow.Φ s n j i Z C0) :
    goodInd α T f χ flow s N Z *
      ((1 - transEta χ row N u * switchCij χ row N i j Z) *
        |predictionLT α T f χ row flow n s N i j u Z|) ≤
    Cdet * (goodInd α T f χ flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (2 * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
                trpredBare α f χ row N flow.Φ s n i j Z C0 +
                trpredSoft α f χ row N flow.Φ s n j i Z C0 +
                trpredBare α f χ row N flow.Φ s n j i Z C0))))) +
      Cdet * (goodInd α T f χ flow s N Z *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ((N : ℝ) ^ (-100 : ℝ) *
            (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)))) := by
  classical
  by_cases hG : PredictionGood 1 α T f χ flow s N Z
  · have hgood1 : goodInd α T f χ flow s N Z = 1 := by simp [goodInd, hG]
    have hcut := oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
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
      have h1 := trpredSoft_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := i) (j := j) (Z := Z)
      have h2 := trpredBare_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := i) (j := j) (Z := Z)
      have h3 := trpredSoft_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := j) (j := i) (Z := Z)
      have h4 := trpredBare_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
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
    have hvar_sum : variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
        variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u ≤
        2 * S + tiny := by
      dsimp [S, tiny]
      have h1 := htr.1
      have h2 := htr.2
      have h3 := hRi
      have h4 := hRj
      linarith
    have hmain : cut * |predictionLT α T f χ row flow n s N i j u Z| ≤
        Cdet * (cut * (Dv * (2 * S))) + Cdet * (Dv * tiny) := by
      have hA : cut * |predictionLT α T f χ row flow n s N i j u Z| ≤
          Cdet * (cut * (Dv * (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
            variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u))) := by
        have h := hdet hG
        dsimp [cut, Dv] at h ⊢
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
      have hcutD : 0 ≤ cut * Dv := mul_nonneg hcut.1 hD
      have h1 : cut * (Dv * (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
          variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u)) ≤
          cut * (Dv * (2 * S + tiny)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hvar_sum hD) hcut.1
      have h2 : Cdet * (cut * (Dv * (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
          variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u))) ≤
          Cdet * (cut * (Dv * (2 * S + tiny))) :=
        mul_le_mul_of_nonneg_left h1 hCdet
      have h3 : Cdet * (cut * (Dv * (2 * S + tiny))) =
          Cdet * (cut * (Dv * (2 * S))) + Cdet * (cut * (Dv * tiny)) := by ring
      have h4 : Cdet * (cut * (Dv * tiny)) ≤ Cdet * (Dv * tiny) := by
        refine mul_le_mul_of_nonneg_left ?_ hCdet
        calc cut * (Dv * tiny) ≤ 1 * (Dv * tiny) :=
              mul_le_mul_of_nonneg_right hcut.2 (mul_nonneg hD htiny0)
          _ = Dv * tiny := one_mul _
      calc cut * |predictionLT α T f χ row flow n s N i j u Z|
          ≤ Cdet * (cut * (Dv * (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
              variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u))) := hA
        _ ≤ Cdet * (cut * (Dv * (2 * S + tiny))) := h2
        _ = Cdet * (cut * (Dv * (2 * S))) + Cdet * (cut * (Dv * tiny)) := h3
        _ ≤ Cdet * (cut * (Dv * (2 * S))) + Cdet * (Dv * tiny) := by linarith [h4]
    have hrewrite : goodInd α T f χ flow s N Z *
        (cut * (Dv * (2 * S))) = goodInd α T f χ flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (2 * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
              trpredBare α f χ row N flow.Φ s n i j Z C0 +
              trpredSoft α f χ row N flow.Φ s n j i Z C0 +
              trpredBare α f χ row N flow.Φ s n j i Z C0)))) := by
      dsimp [cut, Dv, S]
    have hrewrite2 : goodInd α T f χ flow s N Z * (Dv * tiny) =
        goodInd α T f χ flow s N Z *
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
  · have hgood0 : goodInd α T f χ flow s N Z = 0 := by simp [goodInd, hG]
    rw [hgood0]
    simp


lemma integrable_goodTerm_add
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {A B : Config N → ℝ}
    (hA : Integrable (goodTerm α T f χ row flow n s N i j u A) (productLaw f s N))
    (hB : Integrable (goodTerm α T f χ row flow n s N i j u B) (productLaw f s N)) :
    Integrable (goodTerm α T f χ row flow n s N i j u (fun Z => A Z + B Z))
      (productLaw f s N) := by
  have hEq : goodTerm α T f χ row flow n s N i j u (fun Z => A Z + B Z) =
      fun Z => goodTerm α T f χ row flow n s N i j u A Z +
        goodTerm α T f χ row flow n s N i j u B Z := by
    funext Z
    unfold goodTerm
    ring
  rw [hEq]
  exact hA.add hB

lemma integral_goodTerm_add
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {A B : Config N → ℝ}
    (hA : Integrable (goodTerm α T f χ row flow n s N i j u A) (productLaw f s N))
    (hB : Integrable (goodTerm α T f χ row flow n s N i j u B) (productLaw f s N)) :
    (∫ Z : Config N, goodTerm α T f χ row flow n s N i j u (fun Z => A Z + B Z) Z
        ∂(productLaw f s N)) =
      (∫ Z : Config N, goodTerm α T f χ row flow n s N i j u A Z ∂(productLaw f s N)) +
      (∫ Z : Config N, goodTerm α T f χ row flow n s N i j u B Z ∂(productLaw f s N)) := by
  have hEq : goodTerm α T f χ row flow n s N i j u (fun Z => A Z + B Z) =
      fun Z => goodTerm α T f χ row flow n s N i j u A Z +
        goodTerm α T f χ row flow n s N i j u B Z := by
    funext Z
    unfold goodTerm
    ring
  rw [hEq]
  exact integral_add hA hB


end RieszChaos.ProofsB.S11
