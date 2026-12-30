module

public import RieszChaos.ProofsB.S10.R1.R1Int

@[expose] public section
/-!
# Non-negativity and Bochner-integral bounds for the `r = 1` row pieces

The `lintegral` bounds of `R1Sum`, `R1SumB` are converted to Bochner
integral bounds for the four non-diagonal pieces `nA1, nA2, nA3, nA4`.
All statements use the unconditional integrability from `R1Int`.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma nA1_nonneg
    {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f} (s : ℝ)
    (hrow : IsSignScaleRow row) (i j : Fin N) (Z : Config N) :
    0 ≤ nA1 α χ row N flow.Φ s i j Z := by
  classical
  unfold nA1
  dsimp only
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun v hv =>
    Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun p hp =>
      mul_nonneg (mul_nonneg
        (Jker_nonneg hrow hN (Or.inr rfl) flow.Φ s _ _)
        (Jker_nonneg hrow hN (Or.inl rfl) flow.Φ s _ _))
        (Qdiff_nonneg α χ row N (signB row N) _ _)

lemma nA2_nonneg
    {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f} (s : ℝ)
    (hrow : IsSignScaleRow row) (i j : Fin N) (Z : Config N) :
    0 ≤ nA2 α χ row N flow.Φ s i j Z := by
  classical
  unfold nA2
  dsimp only
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun v hv =>
    Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun p hp =>
      mul_nonneg (mul_nonneg
        (Jker_nonneg hrow hN (Or.inr rfl) flow.Φ s _ _)
        (Jker_nonneg hrow hN (Or.inl rfl) flow.Φ s _ _))
        (Qdiff_nonneg α χ row N (signB row N) _ _)

lemma nA3_nonneg
    {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f} (s : ℝ)
    (hrow : IsSignScaleRow row) (i j : Fin N) (Z : Config N) :
    0 ≤ nA3 α χ row N flow.Φ s i j Z := by
  classical
  unfold nA3
  dsimp only
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun v hv =>
    Finset.sum_nonneg fun b hb =>
      mul_nonneg (mul_nonneg
        (Jker_nonneg hrow hN (Or.inr rfl) flow.Φ s _ _)
        (Jker_nonneg hrow hN (Or.inl rfl) flow.Φ s _ _))
        (Kforce_nonneg α _ _)

lemma nA4_nonneg
    {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f} (s : ℝ)
    (hrow : IsSignScaleRow row) (i j : Fin N) (Z : Config N) :
    0 ≤ nA4 α χ row N flow.Φ s i j Z := by
  classical
  unfold nA4
  dsimp only
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun v hv =>
    Finset.sum_nonneg fun b hb =>
      mul_nonneg (mul_nonneg
        (Jker_nonneg hrow hN (Or.inr rfl) flow.Φ s _ _)
        (Jker_nonneg hrow hN (Or.inl rfl) flow.Φ s _ _))
        (Kforce_nonneg α _ _)

lemma diagPart_nonneg
    {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f} (s : ℝ)
    (hrow : IsSignScaleRow row) (i j : Fin N) (Z : Config N) :
    0 ≤ diagPart α χ row N flow.Φ s i j Z := by
  classical
  unfold diagPart
  dsimp only
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun v hv =>
    mul_nonneg (mul_nonneg
      (Jker_nonneg hrow hN (Or.inr rfl) flow.Φ s _ _)
      (Jker_nonneg hrow hN (Or.inl rfl) flow.Φ s _ _))
      (add_nonneg
        (predictionWNoJ_nonneg χ row (N := N) (lval := signB row N) i j v Z)
        (predictionWNoJ_nonneg χ row (N := N) (lval := signB row N) i j k Z))

lemma r1RowMean_nonneg
    {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f} (s : ℝ)
    (hrow : IsSignScaleRow row) (i j : Fin N) (Z : Config N) :
    0 ≤ r1RowMean α χ row N flow.Φ s i j Z := by
  classical
  unfold r1RowMean predictionRowMean
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun k hk => ?_
  refine predictionBStar_nonneg ?_ ?_ k hk
  · intro a b ha hb
    exact predictionJMatrix_nonneg s row hrow hN (Or.inr rfl) Z a b
  · intro p hp
    refine predictionBStar_nonneg ?_ ?_ p hp
    · intro a b ha hb
      exact predictionJMatrix_nonneg s row hrow hN (Or.inl rfl) Z a b
    · intro q hq
      exact predictionWNoJ_nonneg χ row (N := N) (lval := signB row N) i j q Z

lemma r1RowMeanK_nonneg
    {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f} (s : ℝ)
    (hrow : IsSignScaleRow row) (i j : Fin N) (Z : Config N) :
    0 ≤ r1RowMeanK α χ row N flow.Φ s i j Z := by
  classical
  unfold r1RowMeanK predictionRowMean
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun k hk => ?_
  refine predictionBStar_nonneg ?_ ?_ k hk
  · intro a b ha hb
    exact Jker_nonneg hrow hN (Or.inr rfl) flow.Φ s _ _
  · intro p hp
    refine predictionBStar_nonneg ?_ ?_ p hp
    · intro a b ha hb
      exact Jker_nonneg hrow hN (Or.inl rfl) flow.Φ s _ _
    · intro q hq
      exact predictionWNoJ_nonneg χ row (N := N) (lval := signB row N) i j q Z

/-- Bochner-integral form of the `nA1` lintegral bound. -/
lemma integral_nA1_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N)
    {Cqk : ℝ} (hCqk : 0 ≤ Cqk)
    (hQKp : ∀ z z' : Phase,
      Qdiff α χ row N (signB row N) z z' ≤ Cqk * Kforce α z z')
    {A0 Aws Aq : ℝ} (hA0 : 0 ≤ A0) (hAws : 0 ≤ Aws) (hAq : 0 ≤ Aq)
    (hfst1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hw1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          (Cqk * Kforce α c z)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws)
    (hw0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
          (Cqk * Kforce α c z)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws)
    (hq : ∀ c : Phase,
      ∫⁻ z : Phase, QdiffE α χ row N (signB row N) c z ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal Aq) :
    (∫ Z, nA1 α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
      2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0) := by
  have hL := lintegral_nA1_le (α := α) (T := T) (f := f) (χ := χ) (flow := flow)
    (row := row) hbase hframe hχ hrow hs hN i j hCqk hQKp hA0 hAws hAq
    hfst1 hsnd0 hw1 hw0 hq
  have hint := integrable_nA1 (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have hnn : ∀ Z : Config N, 0 ≤ nA1 α χ row N flow.Φ s i j Z :=
    fun Z => nA1_nonneg row hN s hrow i j Z
  have hRHS : 0 ≤ 2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) +
      4 * (N : ℝ) * (Aws * A0) := by positivity
  calc (∫ Z, nA1 α χ row N flow.Φ s i j Z ∂(productLaw f s N))
      = (∫⁻ Z : Config N,
          ENNReal.ofReal (nA1 α χ row N flow.Φ s i j Z)
            ∂(productLaw f s N)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
          hint.aestronglyMeasurable
    _ ≤ 2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0) :=
        ENNReal.toReal_le_of_le_ofReal hRHS hL

/-- Bochner-integral form of the `nA2` lintegral bound. -/
lemma integral_nA2_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N)
    {Cqk : ℝ} (hCqk : 0 ≤ Cqk)
    (hQKp : ∀ z z' : Phase,
      Qdiff α χ row N (signB row N) z z' ≤ Cqk * Kforce α z z')
    {A0 Aws Aq : ℝ} (hA0 : 0 ≤ A0) (hAws : 0 ≤ Aws) (hAq : 0 ≤ Aq)
    (hfst1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hsnd1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s c z)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hfst0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hw1 : ∀ c z0 : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          (Cqk * Kforce α z z0)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws)
    (hw0 : ∀ c z0 : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
          (Cqk * Kforce α z z0)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws)
    (hq : ∀ c : Phase,
      ∫⁻ z : Phase, QdiffE α χ row N (signB row N) c z ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal Aq) :
    (∫ Z, nA2 α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
      2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0) := by
  have hL := lintegral_nA2_le (α := α) (T := T) (f := f) (χ := χ) (flow := flow)
    (row := row) hbase hframe hχ hrow hs hN i j hCqk hQKp hA0 hAws hAq
    hfst1 hsnd1 hfst0 hsnd0 hw1 hw0 hq
  have hint := integrable_nA2 (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have hnn : ∀ Z : Config N, 0 ≤ nA2 α χ row N flow.Φ s i j Z :=
    fun Z => nA2_nonneg row hN s hrow i j Z
  have hRHS : 0 ≤ 2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) +
      4 * (N : ℝ) * (Aws * A0) := by positivity
  calc (∫ Z, nA2 α χ row N flow.Φ s i j Z ∂(productLaw f s N))
      = (∫⁻ Z : Config N,
          ENNReal.ofReal (nA2 α χ row N flow.Φ s i j Z)
            ∂(productLaw f s N)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
          hint.aestronglyMeasurable
    _ ≤ 2 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 4 * (N : ℝ) * (Aws * A0) :=
        ENNReal.toReal_le_of_le_ofReal hRHS hL

/-- Bochner-integral form of the `nA3` lintegral bound. -/
lemma integral_nA3_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N)
    {A0 Kr : ℝ} (hA0 : 0 ≤ A0) (hKr : 0 ≤ Kr)
    (hfst1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hK : ∀ c : Phase,
      ∫⁻ z : Phase, KforceE α c z ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kr) :
    (∫ Z, nA3 α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
      2 * (N : ℝ) * (A0 * A0 * Kr) := by
  have hL := lintegral_nA3_le (α := α) (T := T) (f := f) (χ := χ) (flow := flow)
    (row := row) hbase hframe hχ hrow hs hN i j hA0 hKr hfst1 hsnd0 hK
  have hint := integrable_nA3 (f := f) (χ := χ) (flow := flow)
    hbase hframe hrow hα hs hN i j
  have hnn : ∀ Z : Config N, 0 ≤ nA3 α χ row N flow.Φ s i j Z :=
    fun Z => nA3_nonneg row hN s hrow i j Z
  have hRHS : 0 ≤ 2 * (N : ℝ) * (A0 * A0 * Kr) := by positivity
  calc (∫ Z, nA3 α χ row N flow.Φ s i j Z ∂(productLaw f s N))
      = (∫⁻ Z : Config N,
          ENNReal.ofReal (nA3 α χ row N flow.Φ s i j Z)
            ∂(productLaw f s N)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
          hint.aestronglyMeasurable
    _ ≤ 2 * (N : ℝ) * (A0 * A0 * Kr) :=
        ENNReal.toReal_le_of_le_ofReal hRHS hL

/-- Bochner-integral form of the `nA4` lintegral bound. -/
lemma integral_nA4_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N)
    {A0 Kr : ℝ} (hA0 : 0 ≤ A0) (hKr : 0 ≤ Kr)
    (hsnd1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s c z)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hK : ∀ c : Phase,
      ∫⁻ z : Phase, KforceE α c z ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kr) :
    (∫ Z, nA4 α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
      2 * (N : ℝ) * (A0 * A0 * Kr) := by
  have hL := lintegral_nA4_le (α := α) (T := T) (f := f) (χ := χ) (flow := flow)
    (row := row) hbase hframe hχ hrow hs hN i j hA0 hKr hsnd1 hsnd0 hK
  have hint := integrable_nA4 (f := f) (χ := χ) (flow := flow)
    hbase hframe hrow hα hs hN i j
  have hnn : ∀ Z : Config N, 0 ≤ nA4 α χ row N flow.Φ s i j Z :=
    fun Z => nA4_nonneg row hN s hrow i j Z
  have hRHS : 0 ≤ 2 * (N : ℝ) * (A0 * A0 * Kr) := by positivity
  calc (∫ Z, nA4 α χ row N flow.Φ s i j Z ∂(productLaw f s N))
      = (∫⁻ Z : Config N,
          ENNReal.ofReal (nA4 α χ row N flow.Φ s i j Z)
            ∂(productLaw f s N)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
          hint.aestronglyMeasurable
    _ ≤ 2 * (N : ℝ) * (A0 * A0 * Kr) :=
        ENNReal.toReal_le_of_le_ofReal hRHS hL

/-- Bochner-integral bound for the whole non-diagonal part `nodiagPart`. -/
lemma integral_nodiagPart_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N)
    {Cqk : ℝ} (hCqk : 0 ≤ Cqk)
    (hQKp : ∀ z z' : Phase,
      Qdiff α χ row N (signB row N) z z' ≤ Cqk * Kforce α z z')
    {A0 Aws Aq Kr : ℝ} (hA0 : 0 ≤ A0) (hAws : 0 ≤ Aws) (hAq : 0 ≤ Aq)
    (hKr : 0 ≤ Kr)
    (hfst1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hsnd1 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s c z)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hfst0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hsnd0 : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal A0)
    (hw1 : ∀ c z0 : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          (Cqk * Kforce α z z0)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws)
    (hw0 : ∀ c z0 : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s z c *
          (Cqk * Kforce α z z0)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws)
    (hq : ∀ c : Phase,
      ∫⁻ z : Phase, QdiffE α χ row N (signB row N) c z ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal Aq)
    (hK : ∀ c : Phase,
      ∫⁻ z : Phase, KforceE α c z ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kr) :
    (∫ Z, nodiagPart α χ row N flow.Φ s i j Z ∂(productLaw f s N)) ≤
      4 * (N : ℝ) ^ 2 * (A0 * A0 * Aq) + 8 * (N : ℝ) * (Aws * A0) +
        4 * (N : ℝ) * (A0 * A0 * Kr) := by
  have hw1' : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signBPrime row N) flow.Φ s z c *
          (Cqk * Kforce α c z)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws := by
    intro c
    have h := hw1 c c
    rw [show (∫⁻ z : Phase, ENNReal.ofReal
          (Jker row N (signBPrime row N) flow.Φ s z c * (Cqk * Kforce α c z))
            ∂(vlasovMeasure f s)) =
        (∫⁻ z : Phase, ENNReal.ofReal
          (Jker row N (signBPrime row N) flow.Φ s z c * (Cqk * Kforce α z c))
            ∂(vlasovMeasure f s)) from by
      refine lintegral_congr fun z => ?_
      rw [Kforce_comm α c z]]
    exact h
  have hw0' : ∀ c : Phase,
      ∫⁻ z : Phase, ENNReal.ofReal (Jker row N (signB row N) flow.Φ s c z *
          (Cqk * Kforce α c z)) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Aws := by
    intro c
    have h := hw0 c c
    rw [show (∫⁻ z : Phase, ENNReal.ofReal
          (Jker row N (signB row N) flow.Φ s c z * (Cqk * Kforce α c z))
            ∂(vlasovMeasure f s)) =
        (∫⁻ z : Phase, ENNReal.ofReal
          (Jker row N (signB row N) flow.Φ s z c * (Cqk * Kforce α z c))
            ∂(vlasovMeasure f s)) from by
      refine lintegral_congr fun z => ?_
      rw [Jker_comm row N (signB row N) flow.Φ s c z, Kforce_comm α c z]]
    exact h
  have h1 := integral_nA1_le (α := α) (T := T) (f := f) (χ := χ) (flow := flow)
    (row := row) hbase hframe hχ hrow hα hs hN i j hCqk hQKp hA0 hAws hAq
    hfst1 hsnd0 hw1' hw0' hq
  have h2 := integral_nA2_le (α := α) (T := T) (f := f) (χ := χ) (flow := flow)
    (row := row) hbase hframe hχ hrow hα hs hN i j hCqk hQKp hA0 hAws hAq
    hfst1 hsnd1 hfst0 hsnd0 hw1 hw0 hq
  have h3 := integral_nA3_le (α := α) (T := T) (f := f) (χ := χ) (flow := flow)
    (row := row) hbase hframe hχ hrow hα hs hN i j hA0 hKr hfst1 hsnd0 hK
  have h4 := integral_nA4_le (α := α) (T := T) (f := f) (χ := χ) (flow := flow)
    (row := row) hbase hframe hχ hrow hα hs hN i j hA0 hKr hsnd1 hsnd0 hK
  have i1 := integrable_nA1 (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have i2 := integrable_nA2 (f := f) (χ := χ) (flow := flow)
    hbase hframe hχ hrow hα hs hN i j
  have i3 := integrable_nA3 (f := f) (χ := χ) (flow := flow)
    hbase hframe hrow hα hs hN i j
  have i4 := integrable_nA4 (f := f) (χ := χ) (flow := flow)
    hbase hframe hrow hα hs hN i j
  have hEq : (fun Z : Config N => nodiagPart α χ row N flow.Φ s i j Z) =
      fun Z => ((nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z) +
        nA3 α χ row N flow.Φ s i j Z) + nA4 α χ row N flow.Φ s i j Z := by
    funext Z
    rw [nodiagPart_eq_nA1_add_nA2_add_nA3_add_nA4]
  rw [hEq]
  have h12 : Integrable (fun Z : Config N =>
      nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z)
      (productLaw f s N) := i1.add i2
  have h123 : Integrable (fun Z : Config N =>
      (nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z) +
        nA3 α χ row N flow.Φ s i j Z) (productLaw f s N) := h12.add i3
  have e3 : (∫ Z, ((nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z) +
        nA3 α χ row N flow.Φ s i j Z) + nA4 α χ row N flow.Φ s i j Z
          ∂(productLaw f s N)) =
      (∫ Z, (nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z) +
        nA3 α χ row N flow.Φ s i j Z ∂(productLaw f s N)) +
        ∫ Z, nA4 α χ row N flow.Φ s i j Z ∂(productLaw f s N) :=
    integral_add h123 i4
  have e2 : (∫ Z, (nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z)
        ∂(productLaw f s N)) =
      ∫ Z, nA1 α χ row N flow.Φ s i j Z ∂(productLaw f s N) +
        ∫ Z, nA2 α χ row N flow.Φ s i j Z ∂(productLaw f s N) :=
    integral_add i1 i2
  have e1 : (∫ Z, (nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z) +
        nA3 α χ row N flow.Φ s i j Z ∂(productLaw f s N)) =
      ∫ Z, (nA1 α χ row N flow.Φ s i j Z + nA2 α χ row N flow.Φ s i j Z)
          ∂(productLaw f s N) +
        ∫ Z, nA3 α χ row N flow.Φ s i j Z ∂(productLaw f s N) :=
    integral_add h12 i3
  rw [e3, e1, e2]
  linarith

end RieszChaos.ProofsB.S10.R1
