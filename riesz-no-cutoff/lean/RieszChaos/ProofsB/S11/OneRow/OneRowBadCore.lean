module

public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.S11.GoodComplement.BadBoundCore

/-!
# One-row bad-part inner integral and nonnegativity

Exact one-row analogues of `BadBoundCore.bad_inner_integral_le` and
`BadBoundCore.transcostBadPart_nonneg`, with `goodInd` replaced by
`goodIndRow` and the bad set by the complement of `PredictionGoodRow 1` at
the fixed row.  The deterministic crude bound `crudeH` is untouched.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

lemma bad_inner_integral_le_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {hs : s ∈ Set.Icc (0 : ℝ) T} (hN : 1 ≤ N)
    (i j : Fin N) (hij : i ≠ j) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (signH row N))
    {C0 K : ℝ} (hC0 : 0 ≤ C0)
    (hCrude : ∀ Z : Config N,
      |predictionLT α T f χ row flow n s N i j u Z| ≤
        C0 * (N : ℝ) ^ K * crudeH α Z)
    (hCrudeInt : Integrable (fun Z : Config N => crudeH α Z) (productLaw f s N)) :
    (∫ Z : Config N,
        (1 - goodIndRow α T f χ row flow s N Z) *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|)
        ∂(productLaw f s N)) ≤
      C0 * (N : ℝ) ^ K *
        (∫ Z in {Z : Config N |
            ¬ PredictionGoodRow 1 α T f χ row flow s N Z},
          crudeH α Z ∂(productLaw f s N)) := by
  let μ := productLaw f s N
  let bad : Set (Config N) :=
    {Z | ¬ PredictionGoodRow 1 α T f χ row flow s N Z}
  let cut : Config N → ℝ := fun Z =>
    1 - transEta χ row N u * switchCij χ row N i j Z
  let LT : Config N → ℝ := fun Z =>
    |predictionLT α T f χ row flow n s N i j u Z|
  let c : ℝ := C0 * (N : ℝ) ^ K
  have hc0 : 0 ≤ c := mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet 1 hα hbase.toC2 hχ row hrow flow hs N
  have hgoodmeas_bad : MeasurableSet bad := hgoodmeas.compl
  let fbad : Config N → ℝ := fun Z =>
    (1 - goodIndRow α T f χ row flow s N Z) * (cut Z * LT Z)
  let g : Config N → ℝ := fun Z =>
    (1 - goodIndRow α T f χ row flow s N Z) * (c * crudeH α Z)
  have hf_le_g : ∀ Z, fbad Z ≤ g Z := by
    intro Z
    have hgI := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z
    have hcut := oneMinus_mem_Icc (χ := χ) hχ row hN hu.1.le i j Z
    have hLTbound : LT Z ≤ c * crudeH α Z := by
      simpa [c, LT] using hCrude Z
    have hmidle : cut Z * LT Z ≤ c * crudeH α Z := by
      simpa using mul_le_mul hcut.2 hLTbound (abs_nonneg _) zero_le_one
    have hleft0 : 0 ≤ 1 - goodIndRow α T f χ row flow s N Z := by
      linarith [hgI.1]
    have hprod := mul_le_mul_of_nonneg_left hmidle hleft0
    simpa [fbad, g] using hprod
  have hgnn : ∀ Z, 0 ≤ g Z := by
    intro Z
    have hgI := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z
    have hleft : 0 ≤ 1 - goodIndRow α T f χ row flow s N Z := by
      linarith [hgI.1]
    exact mul_nonneg hleft (mul_nonneg hc0 (crudeH_nonneg α Z))
  have hgoodInt : Integrable (fun Z : Config N =>
      (1 - goodIndRow α T f χ row flow s N Z) * crudeH α Z) μ :=
    one_sub_goodIndRow_mul_integrable hgoodmeas (by simpa [μ] using hCrudeInt)
  have hg_int : Integrable g μ := by
    have h1 := hgoodInt.const_mul c
    refine h1.congr ?_
    filter_upwards with Z
    simp only [g]
    ring
  have hle := integral_le_of_pointwise_le (μ := μ) hf_le_g hgnn hg_int
  have hEqBad : (fun Z : Config N =>
      (1 - goodIndRow α T f χ row flow s N Z) * crudeH α Z) =
      bad.indicator (fun Z => crudeH α Z) := by
    funext Z
    by_cases h : PredictionGoodRow 1 α T f χ row flow s N Z
    · have hnot : Z ∉ bad := by simp [bad, h]
      have hgval : goodIndRow α T f χ row flow s N Z = 1 :=
        goodIndRow_eq_one_of_mem h
      rw [Set.indicator_of_notMem hnot]
      simp [hgval]
    · have hmem : Z ∈ bad := by simp [bad, h]
      have hgval : goodIndRow α T f χ row flow s N Z = 0 :=
        goodIndRow_eq_zero_of_not_mem h
      rw [Set.indicator_of_mem hmem]
      simp [hgval]
  have hIntBadEq : (∫ Z : Config N,
      (1 - goodIndRow α T f χ row flow s N Z) * crudeH α Z ∂μ) =
      ∫ Z in bad, crudeH α Z ∂μ := by
    rw [hEqBad]
    exact integral_indicator hgoodmeas_bad
  have hIntG : (∫ Z : Config N, g Z ∂μ) =
      c * (∫ Z in bad, crudeH α Z ∂μ) := by
    have hg_eq_mul : (fun Z : Config N => g Z) =
        fun Z => c * ((1 - goodIndRow α T f χ row flow s N Z) * crudeH α Z) := by
      funext Z
      simp only [g]
      ring
    rw [hg_eq_mul, integral_const_mul]
    rw [hIntBadEq]
  have hfinal : ∫ Z : Config N, fbad Z ∂μ ≤
      c * (∫ Z in bad, crudeH α Z ∂μ) := by
    calc ∫ Z : Config N, fbad Z ∂μ ≤ ∫ Z : Config N, g Z ∂μ := hle
      _ = c * (∫ Z in bad, crudeH α Z ∂μ) := hIntG
  simpa [fbad, cut, LT, c, μ, bad] using hfinal

lemma transcostBadPartRow_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N) :
    0 ≤ transcostBadPartRow α T f χ row flow n s N := by
  unfold transcostBadPartRow
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  refine intervalIntegral.integral_nonneg (signH_pos'' row hN).le fun u hu => ?_
  refine integral_nonneg fun Z => ?_
  have hgI := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (s := s) (N := N) Z
  have hcut := oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
  have hleft : 0 ≤ 1 - goodIndRow α T f χ row flow s N Z := by linarith [hgI.1]
  have hmid : 0 ≤ (1 - transEta χ row N u * switchCij χ row N i j Z) *
      |predictionLT α T f χ row flow n s N i j u Z| :=
    mul_nonneg hcut.1 (abs_nonneg _)
  exact mul_nonneg hleft hmid

end RieszChaos.ProofsB.S11
