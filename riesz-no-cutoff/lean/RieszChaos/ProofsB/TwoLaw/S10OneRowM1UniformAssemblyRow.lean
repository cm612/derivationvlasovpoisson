module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.OneRow.M1UniformAssemblyRow
public import RieszChaos.ProofsB.TwoLaw.S10AllRS10AllRMeas
public import RieszChaos.ProofsB.TwoLaw.S10AllRS10Tail
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1AllRRow
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1GoodRowAux
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1R1RowUniformMain
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1TailRow
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1UniformDeltaFields
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Integrable
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Int
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbp
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbpMain
public import RieszChaos.ProofsB.TwoLaw.S10S10Rows

/-! Version for two laws of
`RieszChaos.ProofsB.S10.OneRow.M1UniformAssemblyRow`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.R1

theorem all_r_mean_field_row_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {η C0 : ℝ}
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hn : 2 ≤ n)
    (hC0 : 0 ≤ C0)
    (hmom : S10RowMomentInputsUniform_gen lawN α T f χ row flow n η)
    (hB0_unif : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
        Integrable (allRB0WMean α χ row N flow s i j) (productLaw (lawN N) s N) ∧
        (∫ Z, allRB0WMean α χ row N flow s i j Z ∂(productLaw (lawN N) s N)) ≤
          C0 * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
        ∀ r : ℕ, 2 ≤ r → r ≤ n - 2 →
          (∫ Z, allRPowMean α χ row N flow s i j r Z ∂(productLaw (lawN N) s N)) ≤
            (C0 + 1) * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  classical
  obtain ⟨p, hp1, Cm, hCm, CΔ, KΔ, hCΔ, hKΔη, hTailExp, hMom⟩ := hmom
  have hscalar_ev : ∀ᶠ N : ℕ in atTop,
      allRScalarSmall row N n 1 η Cm p :=
    allRScalarSmall_eventually row hrow hn (by norm_num : (0 : ℝ) ≤ 1) hCm hp1
  let Dall : ℝ := (allRBadExp row * ((n - 1 : ℕ) : ℝ) + |η| + 3) * (p / (p - 1))
  have hprob_ev : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (productLaw (lawN N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} ≤
        (N : ℝ) ^ (-Dall) :=
    prediction_good_probability_row_uniform_law hα hrow hd2 hbase hframe hχ Dall
  filter_upwards [hMom, hB0_unif, hscalar_ev, hprob_ev,
    eventually_ge_atTop (1 : ℕ)] with N hMomN hB0N hscalarN hprobN hNge
  intro s hs hN i j hij r hr2 hrn
  have hsprof : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2, hbase.hT.le]⟩
  have hμ : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
      hbase.lawN_prob N _ hsprof
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure (lawN N) s))
    infer_instance
  have hGmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    measurableSet_PredictionGoodRow_gen 1 hα hbase.toGPath hχ row hrow flow hs hN
  have hB0 := hB0N s hs hN i j hij
  have hWb := (hMomN s hs i j hij).1
  exact all_r_mean_field_row_probD_gen (lawN := lawN)
    (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
    (n := n) (s := s) (N := N) (i := i) (j := j) (η := η)
    (C0 := C0) (Cg := 1) (Cm := Cm) (p := p)
    hμ hframe hrow hN hn hs hC0 (by norm_num : (0 : ℝ) < 1)
    hGmeas (hprobN s hs) hB0.1 hB0.2
    hp1 hCm hWb.1 hWb.2 hscalarN r hr2 hrn

theorem tail_mean_field_row_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {η : ℝ}
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hn : 2 ≤ n)
    (hmom : S10RowMomentInputsUniform_gen lawN α T f χ row flow n η) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
        (∫ Z, allRTailMean α χ row N flow s i j n Z ∂(productLaw (lawN N) s N)) ≤
          2 * (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
  classical
  obtain ⟨p, hp1, Cm, hCm, CΔ, KΔ, hCΔ, hKΔη, hTailExp, hMom⟩ := hmom
  have hscalar_ev : ∀ᶠ N : ℕ in atTop,
      allRTailScalarSmall row N n 1 η Cm p CΔ KΔ :=
    allRTailScalarSmall_eventually row hrow hn (by norm_num : (0 : ℝ) ≤ 1)
      hCm hp1 hCΔ hTailExp hKΔη
  let Dtail : ℝ := (allRBadExp row * (n : ℝ) + |η| + 3) * (p / (p - 1))
  have hprob_ev : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (productLaw (lawN N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z} ≤
        (N : ℝ) ^ (-Dtail) :=
    prediction_good_probability_row_uniform_law hα hrow hd2 hbase hframe hχ Dtail
  filter_upwards [hMom, hscalar_ev, hprob_ev,
    eventually_ge_atTop (1 : ℕ)] with N hMomN hscalarN hprobN hNge
  intro s hs hN i j hij
  have hsprof : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2, hbase.hT.le]⟩
  have hμ : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
      hbase.lawN_prob N _ hsprof
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure (lawN N) s))
    infer_instance
  have hGmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    measurableSet_PredictionGoodRow_gen 1 hα hbase.toGPath hχ row hrow flow hs hN
  have hΔ := (hMomN s hs i j hij).2
  have hTailInt : Integrable (allRTailMean α χ row N flow s i j n)
      (productLaw (lawN N) s N) :=
    int_tail_S10RowInputs_gen (χ := χ) hbase hframe hrow hN hn hs hΔ.1
  exact tail_mean_field_row_probD_gen (lawN := lawN)
    (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
    (n := n) (s := s) (N := N) (i := i) (j := j) (η := η)
    (Cg := 1) (Cm := Cm) (p := p) (CΔ := CΔ) (KΔ := KΔ)
    hμ hframe hrow hN hn hs (by norm_num : (0 : ℝ) < 1)
    hGmeas (hprobN s hs) hΔ.1 hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2 hTailInt
    hp1 hCm hscalarN

theorem S10RowInputs_of_components_row_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {η : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hn : 2 ≤ n) (hη : 0 < η)
    (hTailExp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100)
    (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
        S10RowInputs_gen lawN α T f χ row flow n s N i j C0 η C := by
  classical
  have hα2 : α ≤ 2 := row_alpha_le_two_of_d_le hrow hd2
  obtain ⟨Cw, hCw0, hWbp_ev⟩ :=
    S10RowInputs_wbp_mean_gen hbase hχ hrow hα hd2 hη.le
  obtain ⟨Cr, hCr0, hR⟩ :=
    s10RowR0R1RowInputs_uniform_proved_gen hbase hframe hχ hrow hα hd2 (η := η) hη
  have hmom : S10RowMomentInputsUniform_gen lawN α T f χ row flow n η :=
    s10RowMomentInputs_uniform_of_moments_gen (T := T) hbase hframe hχ hrow hα hα2 hη hTailExp
  have hB0_unif : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
        Integrable (allRB0WMean α χ row N flow s i j) (productLaw (lawN N) s N) ∧
        (∫ Z, allRB0WMean α χ row N flow s i j Z ∂(productLaw (lawN N) s N)) ≤
          Cr * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    filter_upwards [hR] with N hRN
    intro s hs hN i j hij
    refine ⟨?_, ?_⟩
    · unfold allRB0WMean
      exact predictionBStar_W_mean_integrable_gen hbase hframe hχ hrow hα hs
        hN i j (Or.inl rfl)
    · unfold allRB0WMean
      exact (hRN s hs hN i j).2.1
  have hAllR_unif := all_r_mean_field_row_uniform_gen
    (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
    (n := n) (η := η) (C0 := Cr)
    hα hrow hd2 hbase hframe hχ hn hCr0 hmom hB0_unif
  have hTail_unif := tail_mean_field_row_uniform_gen
    (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
    (n := n) (η := η)
    hα hrow hd2 hbase hframe hχ hn hmom
  obtain ⟨p, hp1, Cm, hCm, CΔ, KΔ, hCΔ, hKΔη, hTailExp', hMom_ev⟩ := hmom
  let C : ℝ := Cw + Cr + Cr + 1 + 2
  have hC0' : 0 ≤ C := by dsimp [C]; positivity
  have hCw_le : Cw ≤ C := by dsimp [C]; linarith
  have hCr_le : Cr ≤ C := by dsimp [C]; linarith
  have hCr1_le : Cr + 1 ≤ C := by dsimp [C]; linarith
  have htwo_le : (2 : ℝ) ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC0', ?_⟩
  filter_upwards [hWbp_ev, hR, hAllR_unif, hTail_unif, hMom_ev,
    eventually_ge_atTop (1 : ℕ)] with N hWbpN hRN hAllRN hTailN hMomN hNge
  intro s hs hN i j hij
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hμ : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    haveI : IsProbabilityMeasure (oneParticleMeasure ((lawN N) s)) :=
      hbase.lawN_prob N _ hsprof
    exact isProbabilityMeasure_productLaw (f := lawN N) (t := s) (N := N) inferInstance
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNpow0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le η
  have hp_baseW : 0 ≤
      (signBPrime row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹ := by
    have h1 : 0 ≤ (signBPrime row N) ^ (1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signBPrime_pos' row hN).le _
    positivity
  have hp_base : 0 ≤
      (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹ := by
    have h1 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le _
    positivity
  have hWbp : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z)
        ∂(productLaw (lawN N) s N)) ≤
      C * (N : ℝ) ^ η *
        ((signBPrime row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    have h := hWbpN s hsprof i j
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCw_le hNpow0) hp_baseW)
  have hB1W : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw (lawN N) s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    have h := (hRN s hs hN i j).1
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCr_le hNpow0) hp_base)
  have hB0W : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw (lawN N) s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    have h := (hRN s hs hN i j).2.1
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCr_le hNpow0) hp_base)
  have hB1B0W : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
        ∂(productLaw (lawN N) s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    have h := (hRN s hs hN i j).2.2
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCr_le hNpow0) hp_base)
  have hAllR : ∀ r : ℕ, 2 ≤ r → r ≤ n - 2 →
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j) r
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
        ∂(productLaw (lawN N) s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    intro r hr2 hrn
    have h := hAllRN s hs hN i j hij r hr2 hrn
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCr1_le hNpow0) hp_base)
  have hTail : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1)
          (fun p => ‖predictionDelta α f s N Z p‖)) k)
        ∂(productLaw (lawN N) s N)) ≤
      C * (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
    have h := hTailN s hs hN i j hij
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htwo_le hNpow0) (by positivity))
  have hIntWbp : Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z))
      (productLaw (lawN N) s N) :=
    S10RowInputs_int_wbp_gen hbase hχ hrow hα hd2 i j hsprof
  have hIntPow : ∀ r ∈ Finset.range (n - 1),
      Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar
          (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j) r
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k))
        (productLaw (lawN N) s N) := by
    intro r hr
    have hrlt : r < n - 1 := Finset.mem_range.mp hr
    by_cases hr0 : r = 0
    · subst hr0
      simpa [predictionBStarPow] using
        (predictionBStar_W_mean_integrable_gen hbase hframe hχ hrow hα hs
          hN i j (Or.inr rfl))
    · by_cases hr1 : r = 1
      · subst hr1
        simpa [predictionBStarPow, r1RowMean] using
          (B1B0W_integrable_gen (f := f) (χ := χ) (flow := flow)
            hbase hframe hχ hrow hα hs N hN i j)
      · have h2r : 2 ≤ r := by omega
        have hler : r ≤ n - 2 := by omega
        exact int_pow_S10RowInputs_ge_two_gen (lawN := lawN) hframe hχ hrow hN hn hs hp1
          (hMomN s hs i j hij).1.1 hμ r h2r hler
  have hIntTail : Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar
        (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1)
          (fun p => ‖predictionDelta α f s N Z p‖)) k))
      (productLaw (lawN N) s N) :=
    int_tail_S10RowInputs_gen (χ := χ) hbase hframe hrow hN hn hs
      (hMomN s hs i j hij).2.1
  exact
    { Wbp_mean := hWbp
      B1W_mean := hB1W
      B0W_mean := hB0W
      B1B0W_mean := hB1B0W
      all_r_mean := hAllR
      tail_mean := hTail
      int_wbp := hIntWbp
      int_pow := hIntPow
      int_tail := hIntTail }

theorem eq_row_of_components_row_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {η : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hn : 2 ≤ n) (hη : 0 < η)
    (hTailExp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100)
    (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
        (signH row N) ^ 2 *
          (∫ Z, predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
            ∂(productLaw (lawN N) s N)) ≤
          (n + C0) * C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) +
              (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) +
              (N : ℝ)⁻¹) := by
  obtain ⟨C, hC0', hInEv⟩ :=
    S10RowInputs_of_components_row_uniform_gen hbase hframe hχ hrow hα hd2
      hn hη hTailExp C0 hC0
  refine ⟨C, hC0', ?_⟩
  filter_upwards [hInEv, eventually_ge_atTop (1 : ℕ)] with N hInN hNge
  intro s hs hN i j hij
  exact eq_row_of_rowInputs_gen (lawN := lawN) hC0' hC0 (by omega) hrow hN
    (hInN s hs hN i j hij)

end RieszChaos.ProofsB.S10.M1
