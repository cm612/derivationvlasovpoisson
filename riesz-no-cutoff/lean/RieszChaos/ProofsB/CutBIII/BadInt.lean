module

public import RieszChaos.ProofsB.CutBIII.BadHolder
public import RieszChaos.ProofsB.CutBIII.CrudeMainGen
public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.S11.GoodComplement.BadBoundCore

/-!
# Bad-part inner integral for the general-D `cut_LT`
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

lemma cutEta_mem_Icc
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu0 : 0 ≤ u) :
    0 ≤ cutEta χ row N u ∧ cutEta χ row N u ≤ 1 := by
  unfold cutEta
  have hm : 0 < signm row N := signm_pos row hN
  have hr : 0 ≤ u / (20 * signm row N) := div_nonneg hu0 (by positivity)
  have hmem := hχ.mem_Icc hr
  constructor <;> linarith [hmem.1, hmem.2]

lemma cutSwitch_mem_Icc
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (Z : Config N) :
    0 ≤ cutSwitch χ row i j Z ∧ cutSwitch χ row i j Z ≤ 1 := by
  unfold cutSwitch
  have hfac : ∀ k ∈ predictionIndexSet i j,
      0 ≤ (1 - switchC χ row N (Z i) (Z k)) * (1 - switchC χ row N (Z j) (Z k)) ∧
      (1 - switchC χ row N (Z i) (Z k)) * (1 - switchC χ row N (Z j) (Z k)) ≤ 1 := by
    intro k _
    have hi := switchC_mem_Icc hχ row hN (Z i) (Z k)
    have hj := switchC_mem_Icc hχ row hN (Z j) (Z k)
    constructor <;> nlinarith [hi.1, hi.2, hj.1, hj.2]
  have hprod0 : 0 ≤ ∏ k ∈ predictionIndexSet i j,
      (1 - switchC χ row N (Z i) (Z k)) * (1 - switchC χ row N (Z j) (Z k)) :=
    finset_prod_nonneg_real _ _ (fun k hk => (hfac k hk).1)
  have hprod1 : ∏ k ∈ predictionIndexSet i j,
      (1 - switchC χ row N (Z i) (Z k)) * (1 - switchC χ row N (Z j) (Z k)) ≤ 1 :=
    finset_prod_le_one_real _ _ (fun k hk => (hfac k hk).1) (fun k hk => (hfac k hk).2)
  constructor <;> linarith

lemma oneMinus_cut_mem_Icc
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu0 : 0 ≤ u) (i j : Fin N) (Z : Config N) :
    0 ≤ 1 - cutEta χ row N u * cutSwitch χ row i j Z ∧
      1 - cutEta χ row N u * cutSwitch χ row i j Z ≤ 1 := by
  have he := cutEta_mem_Icc hχ row hN hu0
  have hs := cutSwitch_mem_Icc hχ row hN i j Z
  constructor <;> nlinarith [he.1, he.2, hs.1, hs.2]

/-- Integrability against an arbitrary finite measure, for the one-row good
indicator (the measure is not tied to the profile law). -/
lemma one_sub_goodIndRow_mul_integrable_of_measure
    {α T : ℝ} {g : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T g} {s : ℝ} {N : ℕ}
    {μ : Measure (Config N)}
    (hmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T g χ row flow s N Z})
    {G : Config N → ℝ} (hG : Integrable G μ) :
    Integrable (fun Z => (1 - goodIndRow α T g χ row flow s N Z) * G Z) μ := by
  have hgm : AEStronglyMeasurable
      (fun Z : Config N => 1 - goodIndRow α T g χ row flow s N Z) μ :=
    (measurable_const.sub (goodIndRow_measurable hmeas)).aestronglyMeasurable
  have hb : ∀ᵐ Z ∂μ, ‖1 - goodIndRow α T g χ row flow s N Z‖ ≤ 1 := by
    filter_upwards with Z
    have h := goodIndRow_mem_Icc (α := α) (T := T) (f := g) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1])]
    linarith [h.2]
  have := hG.bdd_mul hgm hb
  refine this.congr (Filter.Eventually.of_forall (fun Z => ?_))
  ring

/-- Inner-integral comparison on the one-row bad event for `cut_LT`. -/
lemma cut_bad_inner_integral_le
    {α T : ℝ} {g : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T g}
    {n : ℕ} {s : ℝ} {N : ℕ} {a : ℕ → ℝ → Phase → Pos} (exp : ℕ)
    (hbase : BaseProfile α T g) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {hs : s ∈ Set.Icc (0 : ℝ) T} (hN : 1 ≤ N)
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
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T g χ row flow s N Z} :=
    oneRow_good_measurableSet 1 hα hbase.toC2 hχ row hrow flow hs N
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
