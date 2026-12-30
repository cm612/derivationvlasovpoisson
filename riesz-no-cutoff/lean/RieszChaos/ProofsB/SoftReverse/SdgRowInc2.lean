module

public import RieszChaos.ProofsB.SoftReverse.SdgRow
public import RieszChaos.ProofsB.SoftReverse.SdgRowInc
public import RieszChaos.ProofsB.SoftReverse.SdscFourth

/-! # Item (2) without hypotheses: row bounds and `L²` bounds of the increment (prefix `sdg_`)

`sdg_inc_row`: the row bounds of `P_{s,t'} - P_{s,t}` with the hypotheses of `sdg_row_inc` discharged by
`sdg_row` (item (1)) and `sdsc_kernel` (the kernel `X` of `U_{t,s} - 1`).
`sdg_L2_inc`: the `L²(μ⊗μ)` bounds `≤ C' √(Δ(1+ℓ))` and `≤ C' Δ/√d` of the increment.
`sdg_L2_P`: the same `L²` bounds for `P_{s,t}` itself. -/

@[expose] public section

open MeasureTheory Set

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

/-- A row bound with a constant `c` gives the `L²(μ⊗μ)` bound `√c`. -/
lemma sdg_N2_of_row {μ : Measure Phase} [IsProbabilityMeasure μ] (f : Phase → Phase → ℝ) {c : ℝ}
    (h : ∀ z, ∫ z', (f z z') ^ 2 ∂μ ≤ c) :
    Real.sqrt (∫ z, ∫ z', (f z z') ^ 2 ∂μ ∂μ) ≤ Real.sqrt c := by
  apply Real.sqrt_le_sqrt
  calc ∫ z, ∫ z', (f z z') ^ 2 ∂μ ∂μ ≤ ∫ _z, c ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun z' => sq_nonneg _)
          (integrable_const c) (ae_of_all _ h)
    _ = c := by simp

/-- **Item (2), row form, no hypotheses.** The row bounds of the increment `P_{s,t'} - P_{s,t}`. -/
theorem sdg_inc_row (C C₁ : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ t' ∈ softTimeInterval T, s ≤ t → t ≤ t' →
      ∀ z : Phase,
        ∫ z', (O.P s t' z z' - O.P s t z z') ^ 2 ∂(vlasovMeasure g 0)
            ≤ C' * (t' - t) * (1 + Real.log (1 / d)) ∧
        ∫ z', (O.P s t' z z' - O.P s t z z') ^ 2 ∂(vlasovMeasure g 0) ≤ C' * (t' - t) ^ 2 / d := by
  obtain ⟨R, hR0, hR⟩ := sdg_row C C₁
  obtain ⟨Kc, hKc0, hKc⟩ := sdsc_kernel C
  refine ⟨4 * (1 + Kc ^ 2) ^ 2 * R, by positivity, ?_⟩
  intro d T χ g Φ h O s hs t ht t' ht' hst htt' z
  have hRow := hR d T χ g Φ h O
  have hXL := hKc C₁ d T χ g Φ h O
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, h.T_pos.le⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := h.prob 0 h0
  have : (vlasovMeasure g 0).IsOpenPosMeasure :=
    RieszChaos.Proofs.be_openPos_of_pos (f := g) (sdk_cont h h0).measurable (h.pos 0 h0)
  have hT1 : T ≤ 1 := by nlinarith [h.C_one, h.T_pos, h.T_small]
  have hts : t - s ≤ 1 := by linarith [hs.1, ht.2, hs.2]
  have hst0 : 0 ≤ t - s := sub_nonneg.mpr hst
  have hd : 0 < d := h.d_pos
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).mpr h.d_le)
  have hΔ : 0 ≤ t' - t := sub_nonneg.mpr htt'
  obtain ⟨X, hXc, hXb, hXrep, hL1, hL2⟩ := hXL s hs t ht hst
  have hM1 : 0 ≤ R * (t' - t) * (1 + Real.log (1 / d)) :=
    mul_nonneg (mul_nonneg hR0 hΔ) (by linarith)
  have hM2 : 0 ≤ R * (t' - t) ^ 2 / d := div_nonneg (mul_nonneg hR0 (sq_nonneg _)) hd.le
  have hrow1 : ∀ z, ∫ z', (O.P t t' z z') ^ 2 ∂(vlasovMeasure g 0) ≤
      R * (t' - t) * (1 + Real.log (1 / d)) := fun z => (hRow t ht t' ht' htt' z).1
  have hrow2 : ∀ z, ∫ z', (O.P t t' z z') ^ 2 ∂(vlasovMeasure g 0) ≤ R * (t' - t) ^ 2 / d :=
    fun z => (hRow t ht t' ht' htt' z).2
  have c1 := sdg_row_inc_core (μ := vlasovMeasure g 0) O hs ht ht' hKc0 hM1 hst0 hts X hXc hXb hXrep
    hL1 hL2 htt' hrow1 z
  have c2 := sdg_row_inc_core (μ := vlasovMeasure g 0) O hs ht ht' hKc0 hM2 hst0 hts X hXc hXb hXrep
    hL1 hL2 htt' hrow2 z
  constructor
  · have e : 4 * (1 + Kc ^ 2) ^ 2 * (R * (t' - t) * (1 + Real.log (1 / d)))
        = 4 * (1 + Kc ^ 2) ^ 2 * R * (t' - t) * (1 + Real.log (1 / d)) := by ring
    linarith [c1, e]
  · have e : 4 * (1 + Kc ^ 2) ^ 2 * (R * (t' - t) ^ 2 / d)
        = 4 * (1 + Kc ^ 2) ^ 2 * R * (t' - t) ^ 2 / d := by ring
    linarith [c2, e]

/-- **Item (2), `L²` form, no hypotheses.** `‖P_{s,t'} - P_{s,t}‖_{L²(μ⊗μ)} ≤ C' min(√(Δ(1+ℓ)), Δ/√d)`
(both bounds are stated; `Δ = t' - t`). -/
theorem sdg_L2_inc (C C₁ : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ t' ∈ softTimeInterval T, s ≤ t → t ≤ t' →
      Real.sqrt (∫ z, ∫ z', (O.P s t' z z' - O.P s t z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
          ≤ C' * Real.sqrt ((t' - t) * (1 + Real.log (1 / d))) ∧
        Real.sqrt (∫ z, ∫ z', (O.P s t' z z' - O.P s t z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
          ≤ C' * ((t' - t) / Real.sqrt d) := by
  obtain ⟨C', hC'0, hC'⟩ := sdg_inc_row C C₁
  refine ⟨Real.sqrt C', Real.sqrt_nonneg _, ?_⟩
  intro d T χ g Φ h O s hs t ht t' ht' hst htt'
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, h.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := h.prob 0 h0
  have hd : 0 < d := h.d_pos
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).mpr h.d_le)
  have hΔ : 0 ≤ t' - t := sub_nonneg.mpr htt'
  have hA := sdg_N2_of_row (μ := vlasovMeasure g 0)
    (f := fun z z' => O.P s t' z z' - O.P s t z z') (c := C' * (t' - t) * (1 + Real.log (1 / d)))
    (fun z => (hC' d T χ g Φ h O s hs t ht t' ht' hst htt' z).1)
  have hB := sdg_N2_of_row (μ := vlasovMeasure g 0)
    (f := fun z z' => O.P s t' z z' - O.P s t z z') (c := C' * (t' - t) ^ 2 / d)
    (fun z => (hC' d T χ g Φ h O s hs t ht t' ht' hst htt' z).2)
  have e1 : C' * (t' - t) * (1 + Real.log (1 / d)) = C' * ((t' - t) * (1 + Real.log (1 / d))) := by
    ring
  have e2 : C' * (t' - t) ^ 2 / d = C' * ((t' - t) / Real.sqrt d) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hd.le]; ring
  rw [e1, Real.sqrt_mul hC'0] at hA
  rw [e2, Real.sqrt_mul hC'0, Real.sqrt_sq (div_nonneg hΔ (Real.sqrt_nonneg _))] at hB
  exact ⟨hA, hB⟩

/-- The `L²(μ⊗μ)` bounds of `P_{s,t}` itself (from item (1)). -/
theorem sdg_L2_P (C C₁ : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t →
      Real.sqrt (∫ z, ∫ z', (O.P s t z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
          ≤ C' * Real.sqrt ((t - s) * (1 + Real.log (1 / d))) ∧
        Real.sqrt (∫ z, ∫ z', (O.P s t z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
          ≤ C' * ((t - s) / Real.sqrt d) := by
  obtain ⟨C', hC'0, hC'⟩ := sdg_row C C₁
  refine ⟨Real.sqrt C', Real.sqrt_nonneg _, ?_⟩
  intro d T χ g Φ h O s hs t ht hst
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, h.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := h.prob 0 h0
  have hd : 0 < d := h.d_pos
  have hΔ : 0 ≤ t - s := sub_nonneg.mpr hst
  have hA := sdg_N2_of_row (μ := vlasovMeasure g 0) (f := fun z z' => O.P s t z z')
    (c := C' * (t - s) * (1 + Real.log (1 / d)))
    (fun z => (hC' d T χ g Φ h O s hs t ht hst z).1)
  have hB := sdg_N2_of_row (μ := vlasovMeasure g 0) (f := fun z z' => O.P s t z z')
    (c := C' * (t - s) ^ 2 / d) (fun z => (hC' d T χ g Φ h O s hs t ht hst z).2)
  have e1 : C' * (t - s) * (1 + Real.log (1 / d)) = C' * ((t - s) * (1 + Real.log (1 / d))) := by
    ring
  have e2 : C' * (t - s) ^ 2 / d = C' * ((t - s) / Real.sqrt d) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hd.le]; ring
  rw [e1, Real.sqrt_mul hC'0] at hA
  rw [e2, Real.sqrt_mul hC'0, Real.sqrt_sq (div_nonneg hΔ (Real.sqrt_nonneg _))] at hB
  exact ⟨hA, hB⟩

end RieszChaos.ProofsB
