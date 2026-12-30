module

public import RieszChaos.ProofsB.SoftReverse.SdxInc
public import RieszChaos.ProofsB.SoftReverse.SdkCen1
public import RieszChaos.Proofs.BeOpenPos

/-! # Sup bound of the increment of the two-point kernel (prefix `sdg_`, item (3))

`|P_{s,t'} - P_{s,t}| ≤ C' min(1/d, Δ/d²)` with `Δ = t' - t`. The increment identity `sdx_increment` writes
`P_{s,t'} - P_{s,t}` through the kernel `X` of `U_{t,s} - 1`; the only property of `X` used here is its
`L¹` bound `∫ |X w z| dμ(w) ≤ K (t - s)` in the first variable. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

lemma sdg_integrable_of_bdd {μ : Measure Phase} [IsFiniteMeasure μ] {F : Phase → ℝ} (hF : Continuous F) {B : ℝ}
    (hB : ∀ w, |F w| ≤ B) : Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs]; exact hB w)

/-- The increment of `P` at a fixed pair of marks is bounded by `(1 + K)² A`, `A = C' Δ / d²`. -/
theorem sdg_inc_pointwise {μ : Measure Phase} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {C' d T K : ℝ} {W : ℝ → Phase → Phase → ℝ}
    (O : SdyOps C' d T μ W) {s t t' : ℝ} (hs : s ∈ softTimeInterval T)
    (ht : t ∈ softTimeInterval T) (ht' : t' ∈ softTimeInterval T)
    (hC : 0 ≤ C') (hK : 0 ≤ K) (hst0 : 0 ≤ t - s) (htt' : t ≤ t') (hts : t - s ≤ 1)
    (X : Phase → Phase → ℝ) (hXc : Continuous (fun p : Phase × Phase => X p.1 p.2))
    (hXb : ∃ B : ℝ, ∀ z z', |X z z'| ≤ B)
    (hX : RepresentsIntegralOperator X (O.U t s - 1))
    (hL1 : ∀ z, ∫ w, |X w z| ∂μ ≤ K * (t - s)) (z z' : Phase) :
    |O.P s t' z z' - O.P s t z z'| ≤ (1 + K) ^ 2 * (C' * (t' - t) / d ^ 2) := by
  obtain ⟨B, hB⟩ := hXb
  have hq : 0 ≤ (t' - t) / d ^ 2 := div_nonneg (sub_nonneg.mpr htt') (sq_nonneg d)
  have hA : 0 ≤ C' * (t' - t) / d ^ 2 := by
    rw [mul_div_assoc]; exact mul_nonneg hC hq
  set A := C' * (t' - t) / d ^ 2 with hAdef
  have hPb : ∀ a b : Phase, |O.P t t' a b| ≤ A := by
    intro a b
    have h := O.P_sup' t ht t' ht' a b
    rwa [abs_of_nonneg (sub_nonneg.mpr htt')] at h
  have hXz : ∀ z : Phase, Continuous (fun w => X w z) :=
    fun z => hXc.comp (continuous_id.prodMk continuous_const)
  have hXabs : ∀ z : Phase, Integrable (fun w => |X w z|) μ := fun z =>
    sdg_integrable_of_bdd (hXz z).abs (fun w => by rw [abs_abs]; exact hB w z)
  have hKu : 0 ≤ K * (t - s) := mul_nonneg hK hst0
  -- term 1 : `P t t' z z'`
  have h1 : |O.P t t' z z'| ≤ A := hPb z z'
  -- term 2 : `∫ w, X w z * P t t' w z'`
  have h2 : |∫ w, X w z * O.P t t' w z' ∂μ| ≤ A * (K * (t - s)) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ w, X w z * O.P t t' w z' ∂μ‖ ≤ ∫ w, A * |X w z| ∂μ := by
          refine norm_integral_le_of_norm_le ((hXabs z).const_mul A) (Filter.Eventually.of_forall fun w => ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          calc |X w z| * |O.P t t' w z'| ≤ |X w z| * A :=
                mul_le_mul_of_nonneg_left (hPb w z') (abs_nonneg _)
            _ = A * |X w z| := mul_comm _ _
      _ = A * ∫ w, |X w z| ∂μ := integral_const_mul _ _
      _ ≤ A * (K * (t - s)) := mul_le_mul_of_nonneg_left (hL1 z) hA
  -- term 3 : `∫ w', P t t' z w' * X w' z'`
  have h3 : |∫ w', O.P t t' z w' * X w' z' ∂μ| ≤ A * (K * (t - s)) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ w', O.P t t' z w' * X w' z' ∂μ‖ ≤ ∫ w', A * |X w' z'| ∂μ := by
          refine norm_integral_le_of_norm_le ((hXabs z').const_mul A) (Filter.Eventually.of_forall fun w => ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hPb z w) (abs_nonneg _)
      _ = A * ∫ w', |X w' z'| ∂μ := integral_const_mul _ _
      _ ≤ A * (K * (t - s)) := mul_le_mul_of_nonneg_left (hL1 z') hA
  -- term 4 : `∫ w, ∫ w', X w z * P t t' w w' * X w' z'`
  have hin : ∀ w : Phase, ‖∫ w', X w z * O.P t t' w w' * X w' z' ∂μ‖ ≤
      |X w z| * (A * (K * (t - s))) := by
    intro w
    calc ‖∫ w', X w z * O.P t t' w w' * X w' z' ∂μ‖
        ≤ ∫ w', (|X w z| * A) * |X w' z'| ∂μ := by
          refine norm_integral_le_of_norm_le ((hXabs z').const_mul _)
            (Filter.Eventually.of_forall fun w' => ?_)
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
          have := mul_le_mul_of_nonneg_left (hPb w w') (abs_nonneg (X w z))
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = (|X w z| * A) * ∫ w', |X w' z'| ∂μ := integral_const_mul _ _
      _ ≤ (|X w z| * A) * (K * (t - s)) :=
          mul_le_mul_of_nonneg_left (hL1 z') (mul_nonneg (abs_nonneg _) hA)
      _ = |X w z| * (A * (K * (t - s))) := by ring
  have h4 : |∫ w, ∫ w', X w z * O.P t t' w w' * X w' z' ∂μ ∂μ| ≤ (K * (t - s)) * (A * (K * (t - s))) := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ w, ∫ w', X w z * O.P t t' w w' * X w' z' ∂μ ∂μ‖
        ≤ ∫ w, |X w z| * (A * (K * (t - s))) ∂μ :=
          norm_integral_le_of_norm_le ((hXabs z).mul_const _) (Filter.Eventually.of_forall hin)
      _ = (∫ w, |X w z| ∂μ) * (A * (K * (t - s))) := integral_mul_const _ _
      _ ≤ (K * (t - s)) * (A * (K * (t - s))) :=
          mul_le_mul_of_nonneg_right (hL1 z) (mul_nonneg hA hKu)
  -- assemble
  have hid := sdx_increment O hs ht ht' X hXc ⟨B, hB⟩ hX z z'
  have e2 : A * (K * (t - s)) ≤ A * K := by
    calc A * (K * (t - s)) = (A * K) * (t - s) := by ring
      _ ≤ (A * K) * 1 := mul_le_mul_of_nonneg_left hts (mul_nonneg hA hK)
      _ = A * K := mul_one _
  have e4 : (K * (t - s)) * (A * (K * (t - s))) ≤ A * K ^ 2 := by
    have hu2 : (t - s) ^ 2 ≤ 1 := pow_le_one₀ hst0 hts
    calc (K * (t - s)) * (A * (K * (t - s))) = (A * K ^ 2) * (t - s) ^ 2 := by ring
      _ ≤ (A * K ^ 2) * 1 := mul_le_mul_of_nonneg_left hu2 (mul_nonneg hA (sq_nonneg K))
      _ = A * K ^ 2 := mul_one _
  have e5 : (1 + K) ^ 2 * A = A + A * K + A * K + A * K ^ 2 := by ring
  have key : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := by
    intro a b c e
    have := abs_add_le (a + b + c) e
    have := abs_add_le (a + b) c
    have := abs_add_le a b
    linarith
  rw [hid]
  refine (key _ _ _ _).trans ?_
  rw [e5]
  linarith [h1, h2, h3, h4, e2, e4]

/-- **Item (3): sup bound of the increment.** The hypothesis `hXL1` is the kernel `X` of `U_{t,s} - 1` with its
column `L¹` bound `K (t - s)`; it is the form in which the row bounds of `Sdx` enter. -/
theorem sdg_sup_inc (C₁ K : ℝ) (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (C d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
      (∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t → ∃ X : Phase → Phase → ℝ,
          Continuous (fun p : Phase × Phase => X p.1 p.2) ∧ (∃ B : ℝ, ∀ z z', |X z z'| ≤ B) ∧
          RepresentsIntegralOperator X (O.U t s - 1) ∧
          ∀ z, ∫ w, |X w z| ∂(vlasovMeasure g 0) ≤ K * (t - s)) →
      ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ t' ∈ softTimeInterval T, s ≤ t → t ≤ t' →
        ∀ z z' : Phase, |O.P s t' z z' - O.P s t z z'| ≤ C' * min (1 / d) ((t' - t) / d ^ 2) := by
  refine ⟨2 * C₁ + (1 + K) ^ 2 * C₁, add_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hC₁), ?_⟩
  intro C d T χ g Φ h O hXL s hs t ht t' ht' hst htt' z z'
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, h.T_pos.le⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := h.prob 0 h0
  have : (vlasovMeasure g 0).IsOpenPosMeasure :=
    be_openPos_of_pos (f := g) (sdk_cont h h0).measurable (h.pos 0 h0)
  have hT1 : T ≤ 1 := by nlinarith [h.C_one, h.T_pos, h.T_small]
  have hts : t - s ≤ 1 := by linarith [hs.1, ht.2, hs.2]
  have hd : 0 < d := h.d_pos
  obtain ⟨X, hXc, hXb, hXrep, hL1⟩ := hXL s hs t ht hst
  have hpt := sdg_inc_pointwise O hs ht ht' hC₁ hK (sub_nonneg.mpr hst) htt' hts X hXc hXb hXrep hL1 z z'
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
  have hM' : (1 + K) ^ 2 * C₁ ≤ 2 * C₁ + (1 + K) ^ 2 * C₁ := by linarith
  have hP0 : 0 ≤ (1 + K) ^ 2 * C₁ := mul_nonneg (sq_nonneg _) hC₁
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

end RieszChaos.ProofsB
