module

public import RieszChaos.ProofsB.SoftReverse.SdgRow
public import RieszChaos.ProofsB.SoftReverse.SdgRowInc2
public import RieszChaos.ProofsB.SoftReverse.SdgSup
public import RieszChaos.ProofsB.SoftReverse.SdgGrad
public import RieszChaos.ProofsB.SoftReverse.SdgGradInc
public import RieszChaos.ProofsB.SoftReverse.SdscFourth
public import RieszChaos.Proofs.BeOpenPos

/-! # Items (1)-(5) of the Sdg block, without auxiliary hypotheses (prefix `sdg_`)

Each item is a statement `∃ C' ≥ 0, ∀ d T χ g Φ (h : SdyData C d T χ g Φ) (O : SdyOps C₁ …), …`; the constants
depend only on `C` and `C₁`.
* (1) `sdg_item1` = `sdg_row` (hypothesis-free).
* (2) `sdg_item2` (row bounds of the increment, `sdg_inc_row`) and `sdg_item2L2` (its `L²` form, `sdg_L2_inc`);
  the kernel `X` of `U_{t,s} - 1` is supplied by `sdsc_kernel` (from `sdu_X`).
* (3) `sdg_item3`: the sup bound of the increment, the kernel hypothesis of `sdg_sup_inc` supplied by `sdsc_kernel`;
  the sign of `C₁` is derived from `O.P_sup` (so the constant is `2|C₁| + (1+K)²|C₁|`).
* (4) `sdg_item4` = `sdg_grad` (SdgGrad.lean, item (4) of PART I; present, so no hypothesis is needed).
* (5) `sdg_item5` = `sdg_grad_inc` applied to `sdg_grad`. -/

@[expose] public section

open MeasureTheory Set

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

/-- **Item (1).** The row bounds of the two-point kernel. -/
alias sdg_item1 := sdg_row

/-- **Item (2), row form.** The row bounds of `P_{s,t'} - P_{s,t}`. -/
alias sdg_item2 := sdg_inc_row

/-- **Item (2), `L²` form.** `‖P_{s,t'} - P_{s,t}‖_{L²(μ⊗μ)} ≤ C' √(Δ(1+ℓ))` and `≤ C' Δ/√d`. -/
alias sdg_item2L2 := sdg_L2_inc

/-- **Item (3).** The sup bound of the increment, `|P_{s,t'} - P_{s,t}| ≤ C' min(1/d, Δ/d²)`. -/
theorem sdg_item3 (C C₁ : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ t' ∈ softTimeInterval T, s ≤ t → t ≤ t' →
      ∀ z z' : Phase, |O.P s t' z z' - O.P s t z z'| ≤ C' * min (1 / d) ((t' - t) / d ^ 2) := by
  obtain ⟨K, hK0, hKc⟩ := sdsc_kernel C
  refine ⟨2 * |C₁| + (1 + K) ^ 2 * |C₁|, by positivity, ?_⟩
  intro d T χ g Φ h O s hs t ht t' ht' hst htt' z z'
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, h.T_pos.le⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := h.prob 0 h0
  have : (vlasovMeasure g 0).IsOpenPosMeasure :=
    RieszChaos.Proofs.be_openPos_of_pos (f := g) (sdk_cont h h0).measurable (h.pos 0 h0)
  have hd : 0 < d := h.d_pos
  have hC₁ : 0 ≤ C₁ := by
    by_contra hneg
    push_neg at hneg
    have hb : 0 ≤ C₁ / d := (abs_nonneg _).trans (O.P_sup 0 h0 0 h0 z z')
    have : C₁ / d < 0 := div_neg_of_neg_of_pos hneg hd
    linarith
  rw [abs_of_nonneg hC₁]
  have hT1 : T ≤ 1 := by nlinarith [h.C_one, h.T_pos, h.T_small]
  have hts : t - s ≤ 1 := by linarith [hs.1, ht.2, hs.2]
  obtain ⟨X, hXc, hXb, hXrep, hL1, -⟩ := hKc C₁ d T χ g Φ h O s hs t ht hst
  have hpt := sdg_inc_pointwise O hs ht ht' hC₁ hK0 (sub_nonneg.mpr hst) htt' hts X hXc hXb hXrep hL1 z z'
  have hsup1 := O.P_sup s hs t' ht' z z'
  have hsup2 := O.P_sup s hs t ht z z'
  have hb1 : |O.P s t' z z' - O.P s t z z'| ≤ 2 * C₁ / d := by
    have e1 := abs_le.mp hsup1
    have e2 := abs_le.mp hsup2
    have e3 : 2 * C₁ / d = 2 * (C₁ / d) := by ring
    rw [e3]
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have hq : 0 ≤ (t' - t) / d ^ 2 := div_nonneg (sub_nonneg.mpr htt') (sq_nonneg d)
  have hM0 : 0 ≤ 2 * C₁ + (1 + K) ^ 2 * C₁ := add_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hC₁)
  have hP0 : 0 ≤ (1 + K) ^ 2 * C₁ := mul_nonneg (sq_nonneg _) hC₁
  have hM' : (1 + K) ^ 2 * C₁ ≤ 2 * C₁ + (1 + K) ^ 2 * C₁ := by linarith
  have hinv : 0 ≤ 1 / d := le_of_lt (one_div_pos.mpr hd)
  have h1 : |O.P s t' z z' - O.P s t z z'| ≤ (2 * C₁ + (1 + K) ^ 2 * C₁) * (1 / d) := by
    calc |O.P s t' z z' - O.P s t z z'| ≤ 2 * C₁ / d := hb1
      _ = (2 * C₁) * (1 / d) := by ring
      _ ≤ (2 * C₁ + (1 + K) ^ 2 * C₁) * (1 / d) :=
          mul_le_mul_of_nonneg_right (by linarith) hinv
  have h2 : |O.P s t' z z' - O.P s t z z'| ≤ (2 * C₁ + (1 + K) ^ 2 * C₁) * ((t' - t) / d ^ 2) := by
    calc |O.P s t' z z' - O.P s t z z'| ≤ (1 + K) ^ 2 * (C₁ * (t' - t) / d ^ 2) := hpt
      _ = (1 + K) ^ 2 * C₁ * ((t' - t) / d ^ 2) := by ring
      _ ≤ (2 * C₁ + (1 + K) ^ 2 * C₁) * ((t' - t) / d ^ 2) := mul_le_mul_of_nonneg_right hM' hq
  rw [mul_min_of_nonneg _ _ hM0]
  exact le_min h1 h2

/-- **Item (4).** The gradient bound of `O.P` in the first mark (`sdg_grad`, PART I). -/
alias sdg_item4 := sdg_grad

/-- **Item (5).** `N(P_{s,t'} - P_{s,t}) ≤ C' (1+ℓ)³ min(√Δ/d, Δ/d^{3/2})`, from item (4) and the item (2) bounds. -/
theorem sdg_item5 (C C₁ : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ t' ∈ softTimeInterval T, s ≤ t → t ≤ t' →
      Real.sqrt (∫ z, ∫ z', ‖fderiv ℝ (fun a => O.P s t' a z' - O.P s t a z') z‖ ^ 2
          ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
        ≤ C' * (1 + Real.log (1 / d)) ^ 3
          * min (Real.sqrt (t' - t) / d) ((t' - t) / d ^ ((3:ℝ) / 2)) :=
  sdg_grad_inc_free C C₁

end RieszChaos.ProofsB
