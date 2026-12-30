module
public import RieszChaos.ProofsB.S11Assembly01

public import RieszChaos.ProofsB.S11UIntegral

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Integrability and pointwise assembly helpers -/

/-- Integrated-in-`Z` form of `good_pointwise_le` at a fixed offset `u`. -/
lemma pair_u_integral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u C0 Cdet : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hCdet : 0 ≤ Cdet)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hdet : ∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
      (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |predictionLT α T f χ row flow n s N i j u Z| ≤
        Cdet * (1 - transEta χ row N u * switchCij χ row N i j Z) *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
            variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u))
    (htrpred : ∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
      variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u ≤
          2 * trpredRHS α T f χ row flow n s N i j Z C0 +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z i‖ ∧
        variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u ≤
          2 * trpredRHS α T f χ row flow n s N j i Z C0 +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z j‖)
    (hRHS_i : ∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
      trpredRHS α T f χ row flow n s N i j Z C0 ≤
        trpredSoft α f χ row N flow.Φ s n i j Z C0 +
          trpredBare α f χ row N flow.Φ s n i j Z C0)
    (hRHS_j : ∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
      trpredRHS α T f χ row flow n s N j i Z C0 ≤
        trpredSoft α f χ row N flow.Φ s n j i Z C0 +
          trpredBare α f χ row N flow.Φ s n j i Z C0)
    (hIntSoftI : Integrable (goodTerm α T f χ row flow n s N i j u
      (fun Z => trpredSoft α f χ row N flow.Φ s n i j Z C0)) (productLaw f s N))
    (hIntBareI : Integrable (goodTerm α T f χ row flow n s N i j u
      (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0)) (productLaw f s N))
    (hIntSoftJ : Integrable (goodTerm α T f χ row flow n s N i j u
      (fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0)) (productLaw f s N))
    (hIntBareJ : Integrable (goodTerm α T f χ row flow n s N i j u
      (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0)) (productLaw f s N))
    (hIntTiny : Integrable (goodTinyTerm α T f χ row flow n s N i j u)
      (productLaw f s N)) :
    (∫ Z : Config N,
      goodInd α T f χ flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z|)
      ∂(productLaw f s N)) ≤
    Cdet * (2 *
      ((∫ Z : Config N, goodTerm α T f χ row flow n s N i j u
          (fun Z => trpredSoft α f χ row N flow.Φ s n i j Z C0) Z ∂(productLaw f s N)) +
        (∫ Z : Config N, goodTerm α T f χ row flow n s N i j u
          (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0) Z ∂(productLaw f s N)) +
        (∫ Z : Config N, goodTerm α T f χ row flow n s N i j u
          (fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0) Z ∂(productLaw f s N)) +
        (∫ Z : Config N, goodTerm α T f χ row flow n s N i j u
          (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0) Z ∂(productLaw f s N))) +
      (∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
        ∂(productLaw f s N))) := by
  classical
  let TS_i : Config N → ℝ := fun Z => trpredSoft α f χ row N flow.Φ s n i j Z C0
  let TB_i : Config N → ℝ := fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0
  let TS_j : Config N → ℝ := fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0
  let TB_j : Config N → ℝ := fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0
  let f1 := goodTerm α T f χ row flow n s N i j u TS_i
  let f2 := goodTerm α T f χ row flow n s N i j u TB_i
  let f3 := goodTerm α T f χ row flow n s N i j u TS_j
  let f4 := goodTerm α T f χ row flow n s N i j u TB_j
  have hf1 : Integrable f1 (productLaw f s N) := hIntSoftI
  have hf2 : Integrable f2 (productLaw f s N) := hIntBareI
  have hf3 : Integrable f3 (productLaw f s N) := hIntSoftJ
  have hf4 : Integrable f4 (productLaw f s N) := hIntBareJ
  let S : Config N → ℝ := fun Z => TS_i Z + TB_i Z + TS_j Z + TB_j Z
  have hIntSum1 : Integrable (goodTerm α T f χ row flow n s N i j u
      (fun Z => TS_i Z + TB_i Z)) (productLaw f s N) := integrable_goodTerm_add hf1 hf2
  have hIntSum12 : Integrable (goodTerm α T f χ row flow n s N i j u
      (fun Z => (TS_i Z + TB_i Z) + TS_j Z)) (productLaw f s N) :=
    integrable_goodTerm_add hIntSum1 hf3
  have hIntS : Integrable (goodTerm α T f χ row flow n s N i j u S) (productLaw f s N) :=
    integrable_goodTerm_add hIntSum12 hf4
  have hInt2S : Integrable (fun Z : Config N =>
      2 * goodTerm α T f χ row flow n s N i j u S Z) (productLaw f s N) :=
    hIntS.const_mul 2
  let M : Config N → ℝ := fun Z =>
    Cdet * (2 * goodTerm α T f χ row flow n s N i j u S Z + goodTinyTerm α T f χ row flow n s N i j u Z)
  have hIntM : Integrable M (productLaw f s N) := by
    refine (hInt2S.add hIntTiny).const_mul Cdet
  have hpoint : ∀ Z : Config N,
      goodInd α T f χ flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z|) ≤ M Z := by
    intro Z
    have h := good_pointwise_le (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) (u := u)
      (C0 := C0) (Cdet := Cdet) Z hχ hrow hN hC0 hCdet hu
      (hdet Z) (htrpred Z) (hRHS_i Z) (hRHS_j Z)
    have h' : goodInd α T f χ flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z|) ≤
        Cdet * (2 * goodTerm α T f χ row flow n s N i j u S Z) +
          Cdet * goodTinyTerm α T f χ row flow n s N i j u Z := by
      have hEqM :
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
                (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)))) =
          Cdet * (2 * goodTerm α T f χ row flow n s N i j u S Z) +
            Cdet * goodTinyTerm α T f χ row flow n s N i j u Z := by
        dsimp [goodTerm, goodTinyTerm, S, TS_i, TB_i, TS_j, TB_j]
        ring
      rw [hEqM] at h
      exact h
    dsimp [M]
    calc goodInd α T f χ flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|)
        ≤ Cdet * (2 * goodTerm α T f χ row flow n s N i j u S Z) +
            Cdet * goodTinyTerm α T f χ row flow n s N i j u Z := h'
      _ = Cdet * (2 * goodTerm α T f χ row flow n s N i j u S Z +
            goodTinyTerm α T f χ row flow n s N i j u Z) := by ring
  have hM_nonneg : ∀ Z : Config N, 0 ≤ M Z := by
    intro Z
    dsimp [M]
    refine mul_nonneg hCdet (add_nonneg ?_ ?_)
    · have hg := goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
        (flow := flow) (s := s) (N := N) Z
      have hc := oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
      have hD := derivFactor_nonneg (row := row) hN hu.1 (predRelPos χ row flow n s N i j u Z)
      have hsi := trpredSoft_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := i) (j := j) (Z := Z)
      have hbi := trpredBare_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := i) (j := j) (Z := Z)
      have hsj := trpredSoft_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := j) (j := i) (Z := Z)
      have hbj := trpredBare_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := j) (j := i) (Z := Z)
      have hSnn : 0 ≤ S Z := by dsimp [S, TS_i, TB_i, TS_j, TB_j]; linarith
      have hgt : 0 ≤ goodTerm α T f χ row flow n s N i j u S Z := by
        unfold goodTerm
        exact mul_nonneg hg.1 (mul_nonneg hc.1 (mul_nonneg hD hSnn))
      nlinarith
    · unfold goodTinyTerm
      have hg := goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
        (flow := flow) (s := s) (N := N) Z
      have hD := derivFactor_nonneg (row := row) hN hu.1 (predRelPos χ row flow n s N i j u Z)
      have hpow : 0 ≤ (N : ℝ) ^ (-100 : ℝ) := Real.rpow_nonneg (by positivity) _
      have hdel : 0 ≤ ‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖ := by
        positivity
      exact mul_nonneg hg.1 (mul_nonneg hD (mul_nonneg hpow hdel))
  have hmain := integral_le_of_pointwise_le hpoint hM_nonneg hIntM
  have hIntMval : (∫ Z : Config N, M Z ∂(productLaw f s N)) =
      Cdet * (2 * ((∫ Z : Config N, f1 Z ∂(productLaw f s N)) +
          (∫ Z : Config N, f2 Z ∂(productLaw f s N)) +
          (∫ Z : Config N, f3 Z ∂(productLaw f s N)) +
          (∫ Z : Config N, f4 Z ∂(productLaw f s N))) +
        (∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
          ∂(productLaw f s N))) := by
    dsimp [M]
    rw [integral_const_mul]
    congr 1
    rw [integral_add hInt2S hIntTiny]
    congr 1
    rw [integral_const_mul]
    have hEq : goodTerm α T f χ row flow n s N i j u S =
        fun Z => f1 Z + f2 Z + f3 Z + f4 Z := by
      funext Z
      dsimp [goodTerm, S, TS_i, TB_i, TS_j, TB_j, f1, f2, f3, f4]
      ring
    rw [hEq]
    have hsplit : (∫ Z : Config N, (fun Z => f1 Z + f2 Z + f3 Z + f4 Z) Z
          ∂(productLaw f s N)) =
        (∫ Z : Config N, f1 Z ∂(productLaw f s N)) +
          (∫ Z : Config N, f2 Z ∂(productLaw f s N)) +
          (∫ Z : Config N, f3 Z ∂(productLaw f s N)) +
          (∫ Z : Config N, f4 Z ∂(productLaw f s N)) := by
      have hInt12 : Integrable (fun Z : Config N => f1 Z + f2 Z) (productLaw f s N) := by
        have h := hf1.add hf2
        convert h using 1
      have hInt34 : Integrable (fun Z : Config N => f3 Z + f4 Z) (productLaw f s N) := by
        have h := hf3.add hf4
        convert h using 1
      have hmid : (∫ Z : Config N, (f1 Z + f2 Z) + (f3 Z + f4 Z)
            ∂(productLaw f s N)) =
          (∫ Z : Config N, f1 Z + f2 Z ∂(productLaw f s N)) +
            (∫ Z : Config N, f3 Z + f4 Z ∂(productLaw f s N)) := by
        have h := integral_add hInt12 hInt34
        convert h using 2 <;> funext Z <;> rfl
      have h12 : (∫ Z : Config N, f1 Z + f2 Z ∂(productLaw f s N)) =
          (∫ Z : Config N, f1 Z ∂(productLaw f s N)) +
            (∫ Z : Config N, f2 Z ∂(productLaw f s N)) := by
        have h := integral_add hf1 hf2
        convert h using 2 <;> funext Z <;> rfl
      have h34 : (∫ Z : Config N, f3 Z + f4 Z ∂(productLaw f s N)) =
          (∫ Z : Config N, f3 Z ∂(productLaw f s N)) +
            (∫ Z : Config N, f4 Z ∂(productLaw f s N)) := by
        have h := integral_add hf3 hf4
        convert h using 2 <;> funext Z <;> rfl
      calc (∫ Z : Config N, (f1 Z + f2 Z + f3 Z + f4 Z) ∂(productLaw f s N))
          = ∫ Z : Config N, (f1 Z + f2 Z) + (f3 Z + f4 Z)
              ∂(productLaw f s N) := by
              congr 1; funext Z; ring
        _ = (∫ Z : Config N, f1 Z + f2 Z ∂(productLaw f s N)) +
              (∫ Z : Config N, f3 Z + f4 Z ∂(productLaw f s N)) := hmid
        _ = (∫ Z : Config N, f1 Z ∂(productLaw f s N)) +
              (∫ Z : Config N, f2 Z ∂(productLaw f s N)) +
              (∫ Z : Config N, f3 Z ∂(productLaw f s N)) +
              (∫ Z : Config N, f4 Z ∂(productLaw f s N)) := by
              rw [h12, h34]; ring
    rw [hsplit]
  calc (∫ Z : Config N,
        goodInd α T f χ flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|)
        ∂(productLaw f s N))
      ≤ ∫ Z : Config N, M Z ∂(productLaw f s N) := hmain
    _ = Cdet * (2 * ((∫ Z : Config N, f1 Z ∂(productLaw f s N)) +
          (∫ Z : Config N, f2 Z ∂(productLaw f s N)) +
          (∫ Z : Config N, f3 Z ∂(productLaw f s N)) +
          (∫ Z : Config N, f4 Z ∂(productLaw f s N))) +
        (∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
          ∂(productLaw f s N))) := hIntMval




end RieszChaos.ProofsB.S11
