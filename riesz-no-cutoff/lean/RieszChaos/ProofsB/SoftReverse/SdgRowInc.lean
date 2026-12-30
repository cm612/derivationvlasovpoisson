module

public import RieszChaos.ProofsB.SoftReverse.SdgL2
public import RieszChaos.ProofsB.SoftReverse.SdgSup
public import RieszChaos.ProofsB.SoftReverse.SdxInc
public import RieszChaos.ProofsB.SoftReverse.SdkCen1
public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.Proofs.BeOpenPos

/-! # Row bound of the increment of the two-point kernel (prefix `sdg_`, item (2))

`∫ (P_{s,t'}(z,z') - P_{s,t}(z,z'))² dμ(z') ≤ 4 (1 + K²)² M`, where `M` bounds the row `∫ P_{t,t'}(z,·)²` and
`X` is a kernel of `U_{t,s} - 1` with `L¹` rows and columns `K (t - s)`. The increment identity `sdx_increment`
splits the difference into four terms, each bounded in `L²` by `sdg_L2_left` / `sdg_L2_right`. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

lemma sdg_four (a b c e : ℝ) : (a + b + c + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - e), sq_nonneg (b - c),
    sq_nonneg (b - e), sq_nonneg (c - e)]

/-- The row bound of the increment, from the row bound `M` of `P_{t,t'}` and the `L¹` bounds of `X`. -/
theorem sdg_row_inc_core {μ : Measure Phase} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {C' d T K M : ℝ} {W : ℝ → Phase → Phase → ℝ}
    (O : SdyOps C' d T μ W) {s t t' : ℝ} (hs : s ∈ softTimeInterval T)
    (ht : t ∈ softTimeInterval T) (ht' : t' ∈ softTimeInterval T)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hst0 : 0 ≤ t - s) (hts : t - s ≤ 1)
    (X : Phase → Phase → ℝ) (hXc : Continuous (fun p : Phase × Phase => X p.1 p.2))
    (hXb : ∃ B : ℝ, ∀ z z', |X z z'| ≤ B)
    (hX : RepresentsIntegralOperator X (O.U t s - 1))
    (hL1 : ∀ z, ∫ w, |X w z| ∂μ ≤ K * (t - s)) (hL2 : ∀ w, ∫ z', |X w z'| ∂μ ≤ K * (t - s))
    (htt' : t ≤ t')
    (hrow : ∀ z, ∫ z', (O.P t t' z z') ^ 2 ∂μ ≤ M) (z : Phase) :
    ∫ z', (O.P s t' z z' - O.P s t z z') ^ 2 ∂μ ≤ 4 * (1 + K ^ 2) ^ 2 * M := by
  obtain ⟨Bx, hB⟩ := hXb
  have hBx : 0 ≤ Bx := (abs_nonneg _).trans (hB z z)
  have hPc : Continuous (fun p : Phase × Phase => O.P t t' p.1 p.2) :=
    (O.P_C1 t ht t' ht').continuous
  have hPB : ∀ a b, |O.P t t' a b| ≤ C' / d := fun a b => O.P_sup t ht t' ht' a b
  have hBp : 0 ≤ C' / d := (abs_nonneg _).trans (hPB z z)
  set L := K * (t - s) with hLdef
  have hL0 : 0 ≤ L := mul_nonneg hK hst0
  have hLK : L ≤ K := by
    calc L = K * (t - s) := rfl
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hts hK
      _ = K := mul_one K
  have hLM : 0 ≤ L ^ 2 * M := mul_nonneg (sq_nonneg _) hM
  -- the kernel `Q(w, z') = ∫ P(w,w') X(w',z') dw'` and its continuity and bound
  obtain ⟨hQc, hQB⟩ := sdx_kc_props (μ := μ) (P := fun a b => O.P t t' a b) (Q := X)
    hPc hXc (CP := C' / d) (CQ := Bx) hPB hB
  have hQc' : Continuous (fun p : Phase × Phase => ∫ w, O.P t t' p.1 w * X w p.2 ∂μ) := hQc
  have hQB' : ∀ a b : Phase, |∫ w, O.P t t' a w * X w b ∂μ| ≤ C' / d * Bx := hQB
  -- the four terms
  have hsq1 : ∫ z', (O.P t t' z z') ^ 2 ∂μ ≤ M := hrow z
  have hsq2 : ∫ z', (∫ w, X w z * O.P t t' w z' ∂μ) ^ 2 ∂μ ≤ L ^ 2 * M :=
    sdg_L2_left (μ := μ) (G := fun a b => O.P t t' a b) hXc (fun a b => hB a b) hPc
      (Bg := C' / d) hPB hL0 hM hL1 hrow z
  have hsq3 : ∫ z', (∫ w', O.P t t' z w' * X w' z' ∂μ) ^ 2 ∂μ ≤ L ^ 2 * M :=
    sdg_L2_right (μ := μ) (G := fun a b => O.P t t' a b) hXc (fun a b => hB a b) hPc
      (Bg := C' / d) hPB hL0 hM hL1 hL2 (fun z => hrow z) z
  have hsqQ : ∀ w, ∫ z', (∫ w', O.P t t' w w' * X w' z' ∂μ) ^ 2 ∂μ ≤ L ^ 2 * M := fun w =>
    sdg_L2_right (μ := μ) (G := fun a b => O.P t t' a b) hXc (fun a b => hB a b) hPc
      (Bg := C' / d) hPB hL0 hM hL1 hL2 (fun z => hrow z) w
  have hsq4 : ∫ z', (∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ) ^ 2 ∂μ ≤ L ^ 2 * (L ^ 2 * M) :=
    sdg_L2_left (μ := μ) (G := fun a b => ∫ w, O.P t t' a w * X w b ∂μ) hXc (fun a b => hB a b)
      hQc' (Bg := C' / d * Bx) hQB' hL0 hLM hL1 hsqQ z
  -- the increment identity, with the fourth term rewritten through `Q`
  have hid := sdx_increment O hs ht ht' X hXc ⟨Bx, hB⟩ hX
  have hA4 : ∀ z', ∫ w, ∫ w', X w z * O.P t t' w w' * X w' z' ∂μ ∂μ
      = ∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ := fun z' => by
    congr 1; funext w
    rw [← integral_const_mul]
    congr 1; funext w'
    ring
  have hdiff : ∀ z', (O.P s t' z z' - O.P s t z z') ^ 2 =
      (O.P t t' z z' + (∫ w, X w z * O.P t t' w z' ∂μ) + (∫ w', O.P t t' z w' * X w' z' ∂μ)
        + ∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ) ^ 2 := fun z' => by
    rw [hid z z', hA4 z']
  -- integrability of the four squares
  have hS2c : Continuous (fun z' => ∫ w, X w z * O.P t t' w z' ∂μ) := by
    refine sdg_cont_param (μ := μ) (F := fun a b => X b z * O.P t t' b a) ?_
      (B := Bx * (C' / d)) ?_
    · have c1 : Continuous (fun p : Phase × Phase => X p.2 z) :=
        hXc.comp (continuous_snd.prodMk continuous_const)
      have c2 : Continuous (fun p : Phase × Phase => O.P t t' p.2 p.1) :=
        hPc.comp (continuous_snd.prodMk continuous_fst)
      exact Continuous.mul c1 c2
    · intro a b
      rw [abs_mul]
      exact mul_le_mul (hB b z) (hPB b a) (abs_nonneg _) hBx
  have hS3c : Continuous (fun z' => ∫ w', O.P t t' z w' * X w' z' ∂μ) := by
    refine sdg_cont_param (μ := μ) (F := fun a b => O.P t t' z b * X b a) ?_
      (B := (C' / d) * Bx) ?_
    · have c3 : Continuous (fun p : Phase × Phase => O.P t t' z p.2) :=
        hPc.comp (continuous_const.prodMk continuous_snd)
      have c4 : Continuous (fun p : Phase × Phase => X p.2 p.1) :=
        hXc.comp (continuous_snd.prodMk continuous_fst)
      exact Continuous.mul c3 c4
    · intro a b
      rw [abs_mul]
      exact mul_le_mul (hPB z b) (hB b a) (abs_nonneg _) hBp
  have hS4c : Continuous (fun z' => ∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ) := by
    refine sdg_cont_param (μ := μ) (F := fun a b => X b z * ∫ w, O.P t t' b w * X w a ∂μ) ?_
      (B := Bx * (C' / d * Bx)) ?_
    · have c5 : Continuous (fun p : Phase × Phase => X p.2 z) :=
        hXc.comp (continuous_snd.prodMk continuous_const)
      have c6 : Continuous (fun p : Phase × Phase => ∫ w, O.P t t' p.2 w * X w p.1 ∂μ) :=
        hQc'.comp (continuous_snd.prodMk continuous_fst)
      exact Continuous.mul c5 c6
    · intro a b
      rw [abs_mul]
      exact mul_le_mul (hB b z) (hQB' b a) (abs_nonneg _) hBx
  have hS2b : ∀ z', |∫ w, X w z * O.P t t' w z' ∂μ| ≤ Bx * (C' / d) := fun z' =>
    sdg_int_const_bound (μ := μ) (F := fun w => X w z * O.P t t' w z') (fun w => by
      rw [abs_mul]; exact mul_le_mul (hB w z) (hPB w z') (abs_nonneg _) hBx)
  have hS3b : ∀ z', |∫ w', O.P t t' z w' * X w' z' ∂μ| ≤ C' / d * Bx := fun z' =>
    sdg_int_const_bound (μ := μ) (F := fun w' => O.P t t' z w' * X w' z') (fun w' => by
      rw [abs_mul]; exact mul_le_mul (hPB z w') (hB w' z') (abs_nonneg _) hBp)
  have hS4b : ∀ z', |∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ| ≤ Bx * (C' / d * Bx) :=
    fun z' => sdg_int_const_bound (μ := μ) (F := fun w => X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ)
      (fun w => by
        rw [abs_mul]; exact mul_le_mul (hB w z) (hQB' w z') (abs_nonneg _) hBx)
  have i1 : Integrable (fun z' => (O.P t t' z z') ^ 2) μ :=
    sdg_integrable_of_bdd ((hPc.comp (continuous_const.prodMk continuous_id)).pow 2)
      (B := (C' / d) ^ 2) (fun z' => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hPB z z') 2)
  have i2 : Integrable (fun z' => (∫ w, X w z * O.P t t' w z' ∂μ) ^ 2) μ :=
    sdg_integrable_of_bdd (hS2c.pow 2) (B := (Bx * (C' / d)) ^ 2) (fun z' => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS2b z') 2)
  have i3 : Integrable (fun z' => (∫ w', O.P t t' z w' * X w' z' ∂μ) ^ 2) μ :=
    sdg_integrable_of_bdd (hS3c.pow 2) (B := (C' / d * Bx) ^ 2) (fun z' => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS3b z') 2)
  have i4 : Integrable (fun z' => (∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ) ^ 2) μ :=
    sdg_integrable_of_bdd (hS4c.pow 2) (B := (Bx * (C' / d * Bx)) ^ 2) (fun z' => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS4b z') 2)
  -- the sum of the four squares
  have hL2K : L ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hL0 hLK 2
  have hfinal : M + L ^ 2 * M + L ^ 2 * M + L ^ 2 * (L ^ 2 * M) ≤ (1 + K ^ 2) ^ 2 * M := by
    have e1 : L ^ 2 * M ≤ K ^ 2 * M := mul_le_mul_of_nonneg_right hL2K hM
    have e2 : L ^ 2 * (L ^ 2 * M) ≤ K ^ 2 * (K ^ 2 * M) :=
      mul_le_mul hL2K (mul_le_mul_of_nonneg_right hL2K hM) hLM (sq_nonneg K)
    calc M + L ^ 2 * M + L ^ 2 * M + L ^ 2 * (L ^ 2 * M)
        ≤ M + K ^ 2 * M + K ^ 2 * M + K ^ 2 * (K ^ 2 * M) := by linarith
      _ = (1 + K ^ 2) ^ 2 * M := by ring
  have j12 : Integrable (fun z' => (O.P t t' z z') ^ 2 + (∫ w, X w z * O.P t t' w z' ∂μ) ^ 2) μ :=
    i1.add i2
  have j123 : Integrable (fun z' => (O.P t t' z z') ^ 2 + (∫ w, X w z * O.P t t' w z' ∂μ) ^ 2
      + (∫ w', O.P t t' z w' * X w' z' ∂μ) ^ 2) μ := j12.add i3
  have j4 : Integrable (fun z' => 4 * ((O.P t t' z z') ^ 2 + (∫ w, X w z * O.P t t' w z' ∂μ) ^ 2
      + (∫ w', O.P t t' z w' * X w' z' ∂μ) ^ 2
      + (∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ) ^ 2)) μ :=
    (j123.add i4).const_mul 4
  have E : ∫ z', 4 * ((O.P t t' z z') ^ 2 + (∫ w, X w z * O.P t t' w z' ∂μ) ^ 2
      + (∫ w', O.P t t' z w' * X w' z' ∂μ) ^ 2
      + (∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ) ^ 2) ∂μ
      = 4 * ((∫ z', (O.P t t' z z') ^ 2 ∂μ) + (∫ z', (∫ w, X w z * O.P t t' w z' ∂μ) ^ 2 ∂μ)
          + (∫ z', (∫ w', O.P t t' z w' * X w' z' ∂μ) ^ 2 ∂μ)
          + (∫ z', (∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ) ^ 2 ∂μ)) := by
    rw [integral_const_mul, integral_add j123 i4, integral_add j12 i3, integral_add i1 i2]
  calc ∫ z', (O.P s t' z z' - O.P s t z z') ^ 2 ∂μ
      = ∫ z', (O.P t t' z z' + (∫ w, X w z * O.P t t' w z' ∂μ)
          + (∫ w', O.P t t' z w' * X w' z' ∂μ)
          + ∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ) ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hdiff)
    _ ≤ ∫ z', 4 * ((O.P t t' z z') ^ 2 + (∫ w, X w z * O.P t t' w z' ∂μ) ^ 2
          + (∫ w', O.P t t' z w' * X w' z' ∂μ) ^ 2
          + (∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ) ^ 2) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z' => sq_nonneg _) j4
          (Filter.Eventually.of_forall fun z' => sdg_four _ _ _ _)
    _ = 4 * ((∫ z', (O.P t t' z z') ^ 2 ∂μ) + (∫ z', (∫ w, X w z * O.P t t' w z' ∂μ) ^ 2 ∂μ)
          + (∫ z', (∫ w', O.P t t' z w' * X w' z' ∂μ) ^ 2 ∂μ)
          + (∫ z', (∫ w, X w z * ∫ w', O.P t t' w w' * X w' z' ∂μ ∂μ) ^ 2 ∂μ)) := E
    _ ≤ 4 * (M + L ^ 2 * M + L ^ 2 * M + L ^ 2 * (L ^ 2 * M)) := by
        linarith [hsq1, hsq2, hsq3, hsq4]
    _ ≤ 4 * ((1 + K ^ 2) ^ 2 * M) := by linarith [hfinal]
    _ = 4 * (1 + K ^ 2) ^ 2 * M := by ring

/-- **Item (2): row bound of the increment.** The row bound of `P_{t,t'}` (the statement of item (1), a
hypothesis `hRow` with constant `R`) and the `L¹` rows and columns of the kernel of `U_{t,s} - 1` (hypothesis
`hXL`, constant `K`) give the row bounds of `P_{s,t'} - P_{s,t}` with the constant `4 (1 + K²)² R`. -/
theorem sdg_row_inc (C₁ K R : ℝ) (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (C d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
      (∀ a ∈ softTimeInterval T, ∀ b ∈ softTimeInterval T, a ≤ b → ∀ z : Phase,
          ∫ z', (O.P a b z z') ^ 2 ∂(vlasovMeasure g 0) ≤ R * (b - a) * (1 + Real.log (1 / d)) ∧
          ∫ z', (O.P a b z z') ^ 2 ∂(vlasovMeasure g 0) ≤ R * (b - a) ^ 2 / d) →
      (∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t → ∃ X : Phase → Phase → ℝ,
          Continuous (fun p : Phase × Phase => X p.1 p.2) ∧ (∃ B : ℝ, ∀ z z', |X z z'| ≤ B) ∧
          RepresentsIntegralOperator X (O.U t s - 1) ∧
          (∀ z, ∫ w, |X w z| ∂(vlasovMeasure g 0) ≤ K * (t - s)) ∧
          (∀ w, ∫ z', |X w z'| ∂(vlasovMeasure g 0) ≤ K * (t - s))) →
      ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ t' ∈ softTimeInterval T, s ≤ t → t ≤ t' →
        ∀ z : Phase,
          ∫ z', (O.P s t' z z' - O.P s t z z') ^ 2 ∂(vlasovMeasure g 0)
              ≤ C' * (t' - t) * (1 + Real.log (1 / d)) ∧
          ∫ z', (O.P s t' z z' - O.P s t z z') ^ 2 ∂(vlasovMeasure g 0) ≤ C' * (t' - t) ^ 2 / d := by
  refine ⟨4 * (1 + K ^ 2) ^ 2 * R, by positivity, ?_⟩
  intro C d T χ g Φ h O hRow hXL s hs t ht t' ht' hst htt' z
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
    mul_nonneg (mul_nonneg hR hΔ) (by linarith)
  have hM2 : 0 ≤ R * (t' - t) ^ 2 / d := div_nonneg (mul_nonneg hR (sq_nonneg _)) hd.le
  have hrow1 : ∀ z, ∫ z', (O.P t t' z z') ^ 2 ∂(vlasovMeasure g 0) ≤
      R * (t' - t) * (1 + Real.log (1 / d)) := fun z => (hRow t ht t' ht' htt' z).1
  have hrow2 : ∀ z, ∫ z', (O.P t t' z z') ^ 2 ∂(vlasovMeasure g 0) ≤ R * (t' - t) ^ 2 / d :=
    fun z => (hRow t ht t' ht' htt' z).2
  have c1 := sdg_row_inc_core (μ := vlasovMeasure g 0) O hs ht ht' hK hM1 hst0 hts X hXc hXb hXrep
    hL1 hL2 htt' hrow1 z
  have c2 := sdg_row_inc_core (μ := vlasovMeasure g 0) O hs ht ht' hK hM2 hst0 hts X hXc hXb hXrep
    hL1 hL2 htt' hrow2 z
  constructor
  · have e : 4 * (1 + K ^ 2) ^ 2 * (R * (t' - t) * (1 + Real.log (1 / d)))
        = 4 * (1 + K ^ 2) ^ 2 * R * (t' - t) * (1 + Real.log (1 / d)) := by ring
    linarith [c1, e]
  · have e : 4 * (1 + K ^ 2) ^ 2 * (R * (t' - t) ^ 2 / d)
        = 4 * (1 + K ^ 2) ^ 2 * R * (t' - t) ^ 2 / d := by ring
    linarith [c2, e]

end RieszChaos.ProofsB
