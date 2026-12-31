module

public import RieszChaos.ProofsB.CutBIII.BadInt

/-!
# Inner bad-event integral for `cut_LT` with explicit good-event measurability
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-- Inner-integral comparison on the one-row bad event for `cut_LT`. -/
lemma cut_bad_inner_integral_le_trial
    {α T : ℝ} {g : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T g}
    {n : ℕ} {s : ℝ} {N : ℕ} {a : ℕ → ℝ → Phase → Pos} (exp : ℕ)
    (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {hs : s ∈ Set.Icc (0 : ℝ) T} (hN : 1 ≤ N)
    (hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T g χ row flow s N Z})
    (i j : Fin N) (hij : i ≠ j) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (signH row N))
    {C0 K : ℝ} (hC0 : 0 ≤ C0)
    (hCrude : ∀ Z : Config N,
      |cut_LT flow (a N) χ row n s i j u Z| ≤
        C0 * (N : ℝ) ^ K * cutCrudeWeight exp Z * crudeH α Z)
    (hIntWeight : Integrable (fun Z : Config N =>
        cutCrudeWeight exp Z * crudeH α Z) (productLaw (F N) s N)) :
    (∫ Z : Config N,
        (1 - goodIndRow α T g χ row flow s N Z) *
          ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
            |cut_LT flow (a N) χ row n s i j u Z|)
        ∂(productLaw (F N) s N)) ≤
      C0 * (N : ℝ) ^ K *
        (∫ Z in {Z : Config N | ¬ PredictionGoodRow 1 α T g χ row flow s N Z},
          cutCrudeWeight exp Z * crudeH α Z ∂(productLaw (F N) s N)) := by
  let μ := productLaw (F N) s N
  let bad : Set (Config N) :=
    {Z | ¬ PredictionGoodRow 1 α T g χ row flow s N Z}
  let cut : Config N → ℝ := fun Z =>
    1 - cutEta χ row N u * cutSwitch χ row i j Z
  let LT : Config N → ℝ := fun Z => |cut_LT flow (a N) χ row n s i j u Z|
  let Wt : Config N → ℝ := fun Z => cutCrudeWeight exp Z * crudeH α Z
  let c : ℝ := C0 * (N : ℝ) ^ K
  have hc0 : 0 ≤ c := mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hbadmeas : MeasurableSet bad := hgoodmeas.compl
  let fbad : Config N → ℝ := fun Z =>
    (1 - goodIndRow α T g χ row flow s N Z) * (cut Z * LT Z)
  let gMaj : Config N → ℝ := fun Z =>
    (1 - goodIndRow α T g χ row flow s N Z) * (c * Wt Z)
  have hf_le_g : ∀ Z, fbad Z ≤ gMaj Z := by
    intro Z
    have hgI := goodIndRow_mem_Icc (α := α) (T := T) (f := g) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z
    have hcut := oneMinus_cut_mem_Icc (χ := χ) hχ row hN hu.1.le i j Z
    have hLTbound : LT Z ≤ c * Wt Z := by
      have h := hCrude Z
      calc LT Z = |cut_LT flow (a N) χ row n s i j u Z| := rfl
        _ ≤ C0 * (N : ℝ) ^ K * cutCrudeWeight exp Z * crudeH α Z := h
        _ = c * Wt Z := by dsimp [c, Wt]; ring
    have hmidle : cut Z * LT Z ≤ c * Wt Z := by
      simpa [cut] using mul_le_mul hcut.2 hLTbound (abs_nonneg _) zero_le_one
    have hleft0 : 0 ≤ 1 - goodIndRow α T g χ row flow s N Z := by
      linarith [hgI.1]
    have hprod := mul_le_mul_of_nonneg_left hmidle hleft0
    simpa [fbad, gMaj] using hprod
  have hgnn : ∀ Z, 0 ≤ gMaj Z := by
    intro Z
    have hgI := goodIndRow_mem_Icc (α := α) (T := T) (f := g) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z
    have hleft : 0 ≤ 1 - goodIndRow α T g χ row flow s N Z := by
      linarith [hgI.1]
    have hWt0 : 0 ≤ Wt Z := mul_nonneg (cutCrudeWeight_nonneg exp Z) (crudeH_nonneg α Z)
    exact mul_nonneg hleft (mul_nonneg hc0 hWt0)
  have hgoodInt : Integrable (fun Z : Config N =>
      (1 - goodIndRow α T g χ row flow s N Z) * Wt Z) μ :=
    one_sub_goodIndRow_mul_integrable_of_measure (μ := μ) hgoodmeas hIntWeight
  have hg_int : Integrable gMaj μ := by
    have h1 := hgoodInt.const_mul c
    refine h1.congr ?_
    filter_upwards with Z
    simp only [gMaj]
    ring
  have hle := integral_le_of_pointwise_le (μ := μ) hf_le_g hgnn hg_int
  have hEqBad : (fun Z : Config N =>
      (1 - goodIndRow α T g χ row flow s N Z) * Wt Z) =
      bad.indicator (fun Z => Wt Z) := by
    funext Z
    by_cases h : PredictionGoodRow 1 α T g χ row flow s N Z
    · have hnot : Z ∉ bad := by simp [bad, h]
      have hgval : goodIndRow α T g χ row flow s N Z = 1 :=
        goodIndRow_eq_one_of_mem h
      rw [Set.indicator_of_notMem hnot]
      simp [hgval]
    · have hmem : Z ∈ bad := by simp [bad, h]
      have hgval : goodIndRow α T g χ row flow s N Z = 0 :=
        goodIndRow_eq_zero_of_not_mem h
      rw [Set.indicator_of_mem hmem]
      simp [hgval]
  have hIntBadEq : (∫ Z : Config N,
      (1 - goodIndRow α T g χ row flow s N Z) * Wt Z ∂μ) =
      ∫ Z in bad, Wt Z ∂μ := by
    rw [hEqBad]
    exact integral_indicator hbadmeas
  have hIntG : (∫ Z : Config N, gMaj Z ∂μ) =
      c * (∫ Z in bad, Wt Z ∂μ) := by
    have hg_eq_mul : (fun Z : Config N => gMaj Z) =
        fun Z => c * ((1 - goodIndRow α T g χ row flow s N Z) * Wt Z) := by
      funext Z
      simp only [gMaj]
      ring
    rw [hg_eq_mul, integral_const_mul, hIntBadEq]
  have hfinal : ∫ Z : Config N, fbad Z ∂μ ≤
      c * (∫ Z in bad, Wt Z ∂μ) := by
    calc ∫ Z : Config N, fbad Z ∂μ ≤ ∫ Z : Config N, gMaj Z ∂μ := hle
      _ = c * (∫ Z in bad, Wt Z ∂μ) := hIntG
  simpa [fbad, cut, LT, Wt, c, μ, bad] using hfinal

end RieszChaos.ProofsB.CutBIII
