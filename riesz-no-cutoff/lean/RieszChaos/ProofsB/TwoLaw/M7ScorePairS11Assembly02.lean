module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.Pair.S11Assembly02
public import RieszChaos.ProofsB.TwoLaw.M7ScorePairS11Assembly01

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.Pair.S11Assembly02`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma gl_good_pointwise_le_ctr {symA : ℕ → ℝ → Phase → Pos}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u C0 Cdet : ℝ}
    (Z : Config N)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hCdet : 0 ≤ Cdet) {Ctr : ℝ} (hCtr0 : 0 ≤ Ctr)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hdet : PredictionGoodRow 1 α T f χ row flow s N Z →
      (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z| ≤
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
        |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|) ≤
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
    have hmain : cut * |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z| ≤
        Cdet * (cut * (Dv * (Ctr * S))) + Cdet * (Dv * tiny) := by
      have hA : cut * |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z| ≤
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
      calc cut * |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|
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

lemma m7sc_pair_u_integral_le_gen {symA : ℕ → ℝ → Phase → Pos} {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u C0 Cdet : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hCdet : 0 ≤ Cdet) {Ctr : ℝ} (hCtr0 : 0 ≤ Ctr)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hdet : ∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
      (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z| ≤
        Cdet * (1 - transEta χ row N u * switchCij χ row N i j Z) *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          (variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u +
            variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u))
    (htrpred : ∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
      variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u ≤
          Ctr * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
            trpredBare α f χ row N flow.Φ s n i j Z C0) +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z i‖ ∧
        variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u ≤
          Ctr * (trpredSoft α f χ row N flow.Φ s n j i Z C0 +
            trpredBare α f χ row N flow.Φ s n j i Z C0) +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z j‖)
    (hIntSoftI : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
      (fun Z => trpredSoft α f χ row N flow.Φ s n i j Z C0)) (productLaw (lawN N) s N))
    (hIntBareI : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
      (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0)) (productLaw (lawN N) s N))
    (hIntSoftJ : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
      (fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0)) (productLaw (lawN N) s N))
    (hIntBareJ : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
      (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0)) (productLaw (lawN N) s N))
    (hIntTiny : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u)
      (productLaw (lawN N) s N)) :
    (∫ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
      ∂(productLaw (lawN N) s N)) ≤
    Cdet * (Ctr *
      ((∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
          (fun Z => trpredSoft α f χ row N flow.Φ s n i j Z C0) Z ∂(productLaw (lawN N) s N)) +
        (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
          (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0) Z ∂(productLaw (lawN N) s N)) +
        (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
          (fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0) Z ∂(productLaw (lawN N) s N)) +
        (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
          (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0) Z ∂(productLaw (lawN N) s N))) +
      (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
        ∂(productLaw (lawN N) s N))) := by
  classical
  let TS_i : Config N → ℝ := fun Z => trpredSoft α f χ row N flow.Φ s n i j Z C0
  let TB_i : Config N → ℝ := fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0
  let TS_j : Config N → ℝ := fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0
  let TB_j : Config N → ℝ := fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0
  let f1 := RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u TS_i
  let f2 := RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u TB_i
  let f3 := RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u TS_j
  let f4 := RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u TB_j
  have hf1 : Integrable f1 (productLaw (lawN N) s N) := hIntSoftI
  have hf2 : Integrable f2 (productLaw (lawN N) s N) := hIntBareI
  have hf3 : Integrable f3 (productLaw (lawN N) s N) := hIntSoftJ
  have hf4 : Integrable f4 (productLaw (lawN N) s N) := hIntBareJ
  let S : Config N → ℝ := fun Z => TS_i Z + TB_i Z + TS_j Z + TB_j Z
  have hIntSum1 : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
      (fun Z => TS_i Z + TB_i Z)) (productLaw (lawN N) s N) := m7sc_integrable_goodTerm_add_gen (lawN := lawN) hf1 hf2
  have hIntSum12 : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
      (fun Z => (TS_i Z + TB_i Z) + TS_j Z)) (productLaw (lawN N) s N) :=
    m7sc_integrable_goodTerm_add_gen (lawN := lawN) hIntSum1 hf3
  have hIntS : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u S) (productLaw (lawN N) s N) :=
    m7sc_integrable_goodTerm_add_gen (lawN := lawN) hIntSum12 hf4
  have hIntCS : Integrable (fun Z : Config N =>
      Ctr * RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u S Z) (productLaw (lawN N) s N) :=
    hIntS.const_mul Ctr
  let M : Config N → ℝ := fun Z =>
    Cdet * (Ctr * RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u S Z + RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z)
  have hIntM : Integrable M (productLaw (lawN N) s N) := by
    refine (hIntCS.add hIntTiny).const_mul Cdet
  have hpoint : ∀ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|) ≤ M Z := by
    intro Z
    have h := gl_good_pointwise_le_ctr (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) (u := u)
      (C0 := C0) (Cdet := Cdet) Z hχ hrow hN hC0 hCdet hCtr0 hu
      (hdet Z) (htrpred Z)
    have h' : goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|) ≤
        Cdet * (Ctr * RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u S Z) +
          Cdet * RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z := by
      have hEqM :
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
                (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)))) =
          Cdet * (Ctr * RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u S Z) +
            Cdet * RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z := by
        dsimp [RieszChaos.ProofsB.S11RowMigrate.goodTermRow, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow, S, TS_i, TB_i, TS_j, TB_j]
        ring
      rw [hEqM] at h
      exact h
    dsimp [M]
    calc goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
        ≤ Cdet * (Ctr * RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u S Z) +
            Cdet * RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z := h'
      _ = Cdet * (Ctr * RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u S Z +
            RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z) := by ring
  have hM_nonneg : ∀ Z : Config N, 0 ≤ M Z := by
    intro Z
    dsimp [M]
    refine mul_nonneg hCdet (add_nonneg ?_ ?_)
    · have hg := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (s := s) (N := N) Z
      have hc := m7sc_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
      have hD := derivFactor_nonneg (row := row) hN hu.1 (predRelPos χ row flow n s N i j u Z)
      have hsi := m7sc_trpredSoft_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := i) (j := j) (Z := Z)
      have hbi := m7sc_trpredBare_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := i) (j := j) (Z := Z)
      have hsj := m7sc_trpredSoft_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := j) (j := i) (Z := Z)
      have hbj := m7sc_trpredBare_nonneg (χ := χ) (n := n) (s := s) (flow := flow)
        hrow hN hC0 (i := j) (j := i) (Z := Z)
      have hSnn : 0 ≤ S Z := by dsimp [S, TS_i, TB_i, TS_j, TB_j]; linarith
      have hgt : 0 ≤ RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u S Z := by
        unfold RieszChaos.ProofsB.S11RowMigrate.goodTermRow
        exact mul_nonneg hg.1 (mul_nonneg hc.1 (mul_nonneg hD hSnn))
      nlinarith
    · unfold RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow
      have hg := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (s := s) (N := N) Z
      have hD := derivFactor_nonneg (row := row) hN hu.1 (predRelPos χ row flow n s N i j u Z)
      have hpow : 0 ≤ (N : ℝ) ^ (-100 : ℝ) := Real.rpow_nonneg (by positivity) _
      have hdel : 0 ≤ ‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖ := by
        positivity
      exact mul_nonneg hg.1 (mul_nonneg hD (mul_nonneg hpow hdel))
  have hmain := integral_le_of_pointwise_le hpoint hM_nonneg hIntM
  have hIntMval : (∫ Z : Config N, M Z ∂(productLaw (lawN N) s N)) =
      Cdet * (Ctr * ((∫ Z : Config N, f1 Z ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, f2 Z ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, f3 Z ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, f4 Z ∂(productLaw (lawN N) s N))) +
        (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
          ∂(productLaw (lawN N) s N))) := by
    dsimp [M]
    rw [integral_const_mul]
    congr 1
    rw [integral_add hIntCS hIntTiny]
    congr 1
    rw [integral_const_mul]
    have hEq : RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u S =
        fun Z => f1 Z + f2 Z + f3 Z + f4 Z := by
      funext Z
      dsimp [RieszChaos.ProofsB.S11RowMigrate.goodTermRow, S, TS_i, TB_i, TS_j, TB_j, f1, f2, f3, f4]
      ring
    rw [hEq]
    have hsplit : (∫ Z : Config N, (fun Z => f1 Z + f2 Z + f3 Z + f4 Z) Z
          ∂(productLaw (lawN N) s N)) =
        (∫ Z : Config N, f1 Z ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, f2 Z ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, f3 Z ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, f4 Z ∂(productLaw (lawN N) s N)) := by
      have hInt12 : Integrable (fun Z : Config N => f1 Z + f2 Z) (productLaw (lawN N) s N) := by
        have h := hf1.add hf2
        convert h using 1
      have hInt34 : Integrable (fun Z : Config N => f3 Z + f4 Z) (productLaw (lawN N) s N) := by
        have h := hf3.add hf4
        convert h using 1
      have hmid : (∫ Z : Config N, (f1 Z + f2 Z) + (f3 Z + f4 Z)
            ∂(productLaw (lawN N) s N)) =
          (∫ Z : Config N, f1 Z + f2 Z ∂(productLaw (lawN N) s N)) +
            (∫ Z : Config N, f3 Z + f4 Z ∂(productLaw (lawN N) s N)) := by
        have h := integral_add hInt12 hInt34
        convert h using 2 <;> funext Z <;> rfl
      have h12 : (∫ Z : Config N, f1 Z + f2 Z ∂(productLaw (lawN N) s N)) =
          (∫ Z : Config N, f1 Z ∂(productLaw (lawN N) s N)) +
            (∫ Z : Config N, f2 Z ∂(productLaw (lawN N) s N)) := by
        have h := integral_add hf1 hf2
        convert h using 2 <;> funext Z <;> rfl
      have h34 : (∫ Z : Config N, f3 Z + f4 Z ∂(productLaw (lawN N) s N)) =
          (∫ Z : Config N, f3 Z ∂(productLaw (lawN N) s N)) +
            (∫ Z : Config N, f4 Z ∂(productLaw (lawN N) s N)) := by
        have h := integral_add hf3 hf4
        convert h using 2 <;> funext Z <;> rfl
      calc (∫ Z : Config N, (f1 Z + f2 Z + f3 Z + f4 Z) ∂(productLaw (lawN N) s N))
          = ∫ Z : Config N, (f1 Z + f2 Z) + (f3 Z + f4 Z)
              ∂(productLaw (lawN N) s N) := by
              congr 1; funext Z; ring
        _ = (∫ Z : Config N, f1 Z + f2 Z ∂(productLaw (lawN N) s N)) +
              (∫ Z : Config N, f3 Z + f4 Z ∂(productLaw (lawN N) s N)) := hmid
        _ = (∫ Z : Config N, f1 Z ∂(productLaw (lawN N) s N)) +
              (∫ Z : Config N, f2 Z ∂(productLaw (lawN N) s N)) +
              (∫ Z : Config N, f3 Z ∂(productLaw (lawN N) s N)) +
              (∫ Z : Config N, f4 Z ∂(productLaw (lawN N) s N)) := by
              rw [h12, h34]; ring
    rw [hsplit]
  calc (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
        ∂(productLaw (lawN N) s N))
      ≤ ∫ Z : Config N, M Z ∂(productLaw (lawN N) s N) := hmain
    _ = Cdet * (Ctr * ((∫ Z : Config N, f1 Z ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, f2 Z ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, f3 Z ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, f4 Z ∂(productLaw (lawN N) s N))) +
        (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
          ∂(productLaw (lawN N) s N))) := hIntMval

end RieszChaos.ProofsB.S11
