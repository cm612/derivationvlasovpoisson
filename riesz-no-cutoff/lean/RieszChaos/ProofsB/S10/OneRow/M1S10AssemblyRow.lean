module

public import RieszChaos.ProofsB.S10.OneRow.M1MomentAssembly
public import RieszChaos.ProofsB.S10.OneRow.M1AllRTailEventual
public import RieszChaos.ProofsB.S10.S10Rows
public import RieszChaos.ProofsB.S10.S10RowWbpMain
public import RieszChaos.ProofsB.S10.AllR.S10AllRMeas
public import RieszChaos.ProofsB.S10.AllR.S10Tail
public import RieszChaos.ProofsB.S10.R1.R1Bound03
public import RieszChaos.ProofsB.S10.R1.R1Int

/-!
# One-row S10 assembly without `α ≤ maxSubcriticalAlpha`

`S10RowInputs_of_components_row` assembles all nine fields of
`S10RowInputs` for a fixed row with `(row.d) ≤ 2 - α`:

* `Wbp_mean`, `int_wbp`: production `S10RowInputs_wbp_mean` /
  `S10RowInputs_int_wbp` (already one-row);
* `all_r_mean`, `tail_mean`: the one-row eventual theorems
  `all_r_mean_field_row_eventually` / `tail_mean_field_row_eventually`,
  whose bad-event probability is discharged directly from
  `prediction_good_probability_row`;
* the analytic moment bundle `S10RowMomentInputs` is discharged at
  `p = 4 / 3`, `KΔ = 0` by `s10RowMomentInputs_of_moments`;
* `B1W_mean`, `B0W_mean`, `B1B0W_mean` are the three S9-consuming mean
  bounds of the `r = 0` / `r = 1` fields.  They enter as the explicit
  pending-job hypothesis `S10RowR0R1RowInputs`, the output of the one-row
  S9 adapter (the production `s10RowInputsR0_eventually` and
  `B1B0W_S10RowInputs_fields` are stated with the both-row `S9JInput`,
  and the latter also assumes `α ≤ maxSubcriticalAlpha`).  The
  corresponding integrability fields `int_B1W`, `int_B0W`, `int_B1B0W`
  are unconditional in production (`predictionBStar_W_mean_integrable`,
  `B1B0W_integrable`) and are used directly below.

The scalar condition `hTailExp` on `n` is retained explicitly; it holds for
all `n ≥ n₀` by `exists_nat_tailExp`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.R1

/-- One-row assembly of `S10RowInputs` from the three pending `r = 0`/`r = 1`
mean bounds and the moment bundle discharged here. -/
theorem S10RowInputs_of_components_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {η : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n) (hη : 0 < η)
    (hTailExp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100)
    (hR0R1 : ∃ Cr : ℝ, 0 ≤ Cr ∧
      S10RowR0R1RowInputs α T f χ row flow s Cr η)
    (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
        S10RowInputs α T f χ row flow n s N i j C0 η C := by
  classical
  have hα2 : α ≤ 2 := row_alpha_le_two_of_d_le hrow hd2
  obtain ⟨Cw, hCw0, hCw_ev⟩ :=
    S10RowInputs_wbp_mean hbase hχ hrow hα hd2 hη.le
  obtain ⟨Cr, hCr0, hR⟩ := hR0R1
  have hmom : S10RowMomentInputs α T f χ row flow n s η :=
    s10RowMomentInputs_of_moments (T := T) hbase hframe hχ hrow hα hα2 hs hη hTailExp
  -- the `r = 0` `B0W` field feeds `all_r_mean`
  have hB0_ev : ∀ᶠ N : ℕ in atTop, ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
      Integrable (allRB0WMean α χ row N flow s i j) (productLaw f s N) ∧
      (∫ Z, allRB0WMean α χ row N flow s i j Z ∂(productLaw f s N)) ≤
        Cr * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    filter_upwards [hR.B0W_mean] with N hmean
    intro hN i j _hij
    refine ⟨?_, ?_⟩
    · unfold allRB0WMean
      exact predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs
        hN i j (Or.inl rfl)
    · unfold allRB0WMean
      exact hmean hN i j
  have hAllR_ev := all_r_mean_field_row_eventually
    (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
    (n := n) (s := s) (η := η) (C0 := Cr)
    hα hrow hd2 hbase hframe hχ hs hn hCr0 hmom hB0_ev
  have hTail_ev := tail_mean_field_row_eventually
    (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
    (n := n) (s := s) (η := η)
    hα hrow hd2 hbase hframe hχ hs hn hmom
  obtain ⟨p, hp1, Cm, hCm, CΔ, KΔ, hCΔ, hKΔη, hTailExp', hWb_ev, hΔ_ev⟩ := hmom
  -- combined constant for the row fields
  let C : ℝ := Cw + Cr + Cr + 1 + 2
  have hC0' : 0 ≤ C := by dsimp [C]; positivity
  have hCw_le : Cw ≤ C := by dsimp [C]; linarith
  have hCr_le : Cr ≤ C := by dsimp [C]; linarith
  have hCr1_le : Cr + 1 ≤ C := by dsimp [C]; linarith
  have htwo_le : (2 : ℝ) ≤ C := by dsimp [C]; linarith
  have hsprof : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2, hbase.hT.le]⟩
  -- collect the eventual components
  refine ⟨C, hC0', ?_⟩
  filter_upwards [hCw_ev, hR.B1W_mean, hR.B0W_mean, hR.B1B0W_mean,
    hAllR_ev, hTail_ev, hWb_ev, hΔ_ev, eventually_ge_atTop (1 : ℕ)] with
      N hCwN hB1W_N hB0W_N hB1B0W_N hAllR_N hTail_N hWbN hΔN hNge
  intro hN i j hij
  have hμ : IsProbabilityMeasure (productLaw f s N) := by
    haveI : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
      hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
    exact isProbabilityMeasure_productLaw (f := f) (t := s) (N := N) inferInstance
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
  -- Wbp field
  have hWbp : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signBPrime row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    have h := hCwN s hsprof i j
    calc _ ≤ Cw * (N : ℝ) ^ η *
          ((signBPrime row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := h
      _ ≤ C * (N : ℝ) ^ η *
          ((signBPrime row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCw_le hNpow0) hp_baseW
  -- B1W field
  have hB1W : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    calc _ ≤ Cr * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          hB1W_N hN i j
      _ ≤ C * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCr_le hNpow0) hp_base
  -- B0W field
  have hB0W : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    calc _ ≤ Cr * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          hB0W_N hN i j
      _ ≤ C * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCr_le hNpow0) hp_base
  -- B1B0W field
  have hB1B0W : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    calc _ ≤ Cr * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          hB1B0W_N hN i j
      _ ≤ C * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCr_le hNpow0) hp_base
  -- r ≥ 2 mean rows
  have hAllR : ∀ r : ℕ, 2 ≤ r → r ≤ n - 2 →
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j) r
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    intro r hr2 hrn
    have h := hAllR_N hN i j hij r hr2 hrn
    calc _ ≤ (Cr + 1) * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := h
      _ ≤ C * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCr1_le hNpow0) hp_base
  -- tail mean row
  have hTail : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1)
          (fun p => ‖predictionDelta α f s N Z p‖)) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
    have h := hTail_N hN i j hij
    calc _ ≤ 2 * (N : ℝ) ^ η * (N : ℝ)⁻¹ := h
      _ ≤ C * (N : ℝ) ^ η * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right htwo_le hNpow0) (by positivity)
  -- integrability fields
  have hIntWbp : Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z))
      (productLaw f s N) :=
    S10RowInputs_int_wbp hbase hχ hrow hα hd2 i j hsprof
  have hIntPow : ∀ r ∈ Finset.range (n - 1),
      Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
        (fun k => predictionBStar
          (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
            (predictionIndexSet i j) r
            (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k))
        (productLaw f s N) := by
    intro r hr
    have hrlt : r < n - 1 := Finset.mem_range.mp hr
    by_cases hr0 : r = 0
    · subst hr0
      simpa [predictionBStarPow] using
        (predictionBStar_W_mean_integrable hbase hframe hχ hrow hα hs
          hN i j (Or.inr rfl))
    · by_cases hr1 : r = 1
      · subst hr1
        simpa [predictionBStarPow, r1RowMean] using
          (B1B0W_integrable (f := f) (χ := χ) (flow := flow)
            hbase hframe hχ hrow hα hs N hN i j)
      · have h2r : 2 ≤ r := by omega
        have hler : r ≤ n - 2 := by omega
        exact int_pow_S10RowInputs_ge_two hframe hχ hrow hN hn hs hp1
          (hWbN i j hij).1 hμ r h2r hler
  have hIntTail : Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar
        (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1)
          (fun p => ‖predictionDelta α f s N Z p‖)) k))
      (productLaw f s N) :=
    int_tail_S10RowInputs (χ := χ) hbase hframe hrow hN hn hs (hΔN i j hij).1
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

/-- `eq:row` from the one-row assembled `S10RowInputs` (no
`α ≤ maxSubcriticalAlpha`, no both-row good event). -/
theorem eq_row_of_components_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {η : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n) (hη : 0 < η)
    (hTailExp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100)
    (hR0R1 : ∃ Cr : ℝ, 0 ≤ Cr ∧
      S10RowR0R1RowInputs α T f χ row flow s Cr η)
    (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
        (signH row N) ^ 2 *
          (∫ Z, predictionRowMean (predictionIndexSet i j)
            (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
            ∂(productLaw f s N)) ≤
          (n + C0) * C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) +
              (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) +
              (N : ℝ)⁻¹) := by
  obtain ⟨C, hC0', hInEv⟩ :=
    S10RowInputs_of_components_row hbase hframe hχ hrow hα hd2 hs hn hη
      hTailExp hR0R1 C0 hC0
  refine ⟨C, hC0', ?_⟩
  filter_upwards [hInEv, eventually_ge_atTop (1 : ℕ)] with N hInN hN
  intro hN1 i j hij
  exact eq_row_of_rowInputs hC0' hC0 (by omega) hrow hN1 (hInN hN1 i j hij)


/-- Frozen-statement-shaped corollary: the scalar `hTailExp` holds for all
`n ≥ n₀` with `3 ≤ n₀`. -/
theorem S10RowInputs_of_components_row_large_n
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {η : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hη : 0 < η)
    (hR0R1 : ∃ Cr : ℝ, 0 ≤ Cr ∧
      S10RowR0R1RowInputs α T f χ row flow s Cr η)
    (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n' : ℕ, n₀ ≤ n' → ∀ (_hn : 2 ≤ n'),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
          S10RowInputs α T f χ row flow n' s N i j C0 η C := by
  obtain ⟨n₀, hn3, htail⟩ := exists_nat_tailExp row hrow
  refine ⟨n₀, hn3, fun n' hn' hn2 => ?_⟩
  exact S10RowInputs_of_components_row hbase hframe hχ hrow hα hd2 hs hn2 hη
    (htail n' hn') hR0R1 C0 hC0

/-- `eq:row` corollary with the tail-exponent threshold absorbed. -/
theorem eq_row_of_components_row_large_n
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {η : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hη : 0 < η)
    (hR0R1 : ∃ Cr : ℝ, 0 ≤ Cr ∧
      S10RowR0R1RowInputs α T f χ row flow s Cr η)
    (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ (_hn : 2 ≤ n),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (_hN : 1 ≤ N) (i j : Fin N), i ≠ j →
          (signH row N) ^ 2 *
            (∫ Z, predictionRowMean (predictionIndexSet i j)
              (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
              ∂(productLaw f s N)) ≤
            (n + C0) * C * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) +
                (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) +
                (N : ℝ)⁻¹) := by
  obtain ⟨n₀, hn3, htail⟩ := exists_nat_tailExp row hrow
  refine ⟨n₀, hn3, fun n hn hn2 => ?_⟩
  exact eq_row_of_components_row hbase hframe hχ hrow hα hd2 hs hn2 hη
    (htail n hn) hR0R1 C0 hC0

end RieszChaos.ProofsB.S10.M1
