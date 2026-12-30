module

public import RieszChaos.ProofsB.SoftReverse.Sde7M4c
public import RieszChaos.ProofsB.SoftReverse.SdkRow3
public import RieszChaos.ProofsB.SoftReverse.SdkBound
public import RieszChaos.ProofsB.SoftReverse.SdtMeas

/-! # M4d: `L²` bound of the pair kernel `sdeTQ` and the bound on `∫∫ Q W` (prefix `sde7_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

/-- `L²` bound for the pair kernel `T(z,z') = ∫ (W(w,z) Q(w,z') + Q(z,w) W(w,z')) dμ(w)`. -/
lemma sde7_TQ_L2 {μ : Measure Phase} [IsProbabilityMeasure μ] {W Q : Phase → Phase → ℝ}
    (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2)) {MW : ℝ}
    (hWb : ∀ a b, |W a b| ≤ MW)
    (hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQb : ∀ a b, |Q a b| ≤ MQ) (hQs : ∀ a b, Q a b = Q b a) {C' : ℝ}
    (hcol : ∀ z, ∫ w, |W w z| ∂μ ≤ C') (hrow : ∀ w, ∫ z, |W w z| ∂μ ≤ C') :
    ∫ z, ∫ z', (∫ w, (W w z * Q w z' + Q z w * W w z') ∂μ) ^ 2 ∂μ ∂μ
      ≤ 4 * (C' * C') * ∫ z, ∫ z', (Q z z') ^ 2 ∂μ ∂μ := by
  have hIm : Measurable (fun p : Phase × Phase => sde7_I μ W Q p.1 p.2) :=
    sde7_I_meas hWm hQm
  have hI' : Measurable (fun p : Phase × Phase => sde7_I μ W Q p.2 p.1) :=
    hIm.comp measurable_swap
  have hsplit : ∀ z z', ∫ w, (W w z * Q w z' + Q z w * W w z') ∂μ
      = sde7_I μ W Q z z' + sde7_I μ W Q z' z := by
    intro z z'
    have hA : Measurable (fun w => W w z * Q w z') :=
      (hWm.comp (measurable_id.prodMk measurable_const)).mul
        (hQm.comp (measurable_id.prodMk measurable_const))
    have hB : Measurable (fun w => Q z w * W w z') :=
      (hQm.comp (measurable_const.prodMk measurable_id)).mul
        (hWm.comp (measurable_id.prodMk measurable_const))
    have iA : Integrable (fun w => W w z * Q w z') μ :=
      sde5_integrable_of_bdd hA (M := MW * MQ) (fun w => by
        rw [abs_mul]
        exact mul_le_mul (hWb w z) (hQb w z') (abs_nonneg _) ((abs_nonneg _).trans (hWb w z)))
    have iB : Integrable (fun w => Q z w * W w z') μ :=
      sde5_integrable_of_bdd hB (M := MQ * MW) (fun w => by
        rw [abs_mul]
        exact mul_le_mul (hQb z w) (hWb w z') (abs_nonneg _) ((abs_nonneg _).trans (hQb z w)))
    refine (integral_add iA iB).trans ?_
    unfold sde7_I
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun w => by
      dsimp only
      rw [hQs z w]
      ring
  have hXm : Measurable (fun p : Phase × Phase =>
      (sde7_I μ W Q p.1 p.2 + sde7_I μ W Q p.2 p.1) ^ 2) := (hIm.add hI').pow_const 2
  have hXb : ∀ z z', |(sde7_I μ W Q z z' + sde7_I μ W Q z' z) ^ 2| ≤ (2 * (MW * MQ)) ^ 2 :=
    fun z z' => sde7_sq_bdd (by
      have h1 := sde7_I_bdd (μ := μ) hWb hQb z z'
      have h2 := sde7_I_bdd (μ := μ) hWb hQb z' z
      exact (abs_add_le _ _).trans (by linarith))
  have hYm : Measurable (fun p : Phase × Phase =>
      2 * (sde7_I μ W Q p.1 p.2) ^ 2 + 2 * (sde7_I μ W Q p.2 p.1) ^ 2) :=
    ((hIm.pow_const 2).const_mul 2).add ((hI'.pow_const 2).const_mul 2)
  have hYb : ∀ z z', |2 * (sde7_I μ W Q z z') ^ 2 + 2 * (sde7_I μ W Q z' z) ^ 2|
      ≤ 4 * (MW * MQ) ^ 2 := by
    intro z z'
    have q1 : (sde7_I μ W Q z z') ^ 2 ≤ (MW * MQ) ^ 2 :=
      (le_abs_self _).trans (sde7_sq_bdd (sde7_I_bdd (μ := μ) hWb hQb z z'))
    have q2 : (sde7_I μ W Q z' z) ^ 2 ≤ (MW * MQ) ^ 2 :=
      (le_abs_self _).trans (sde7_sq_bdd (sde7_I_bdd (μ := μ) hWb hQb z' z))
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hX2 : ∀ z z', (sde7_I μ W Q z z' + sde7_I μ W Q z' z) ^ 2
      ≤ 2 * (sde7_I μ W Q z z') ^ 2 + 2 * (sde7_I μ W Q z' z) ^ 2 :=
    fun z z' => by nlinarith [sq_nonneg (sde7_I μ W Q z z' - sde7_I μ W Q z' z)]
  have hXm2 : Measurable (fun p : Phase × Phase => 2 * (sde7_I μ W Q p.1 p.2) ^ 2) :=
    (hIm.pow_const 2).const_mul 2
  have hYm2 : Measurable (fun p : Phase × Phase => 2 * (sde7_I μ W Q p.2 p.1) ^ 2) :=
    (hI'.pow_const 2).const_mul 2
  have hXb2 : ∀ z z', |2 * (sde7_I μ W Q z z') ^ 2| ≤ 2 * (MW * MQ) ^ 2 := fun z z' => by
    have q1 : (sde7_I μ W Q z z') ^ 2 ≤ (MW * MQ) ^ 2 :=
      (le_abs_self _).trans (sde7_sq_bdd (sde7_I_bdd (μ := μ) hWb hQb z z'))
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hYb2 : ∀ z z', |2 * (sde7_I μ W Q z' z) ^ 2| ≤ 2 * (MW * MQ) ^ 2 := fun z z' => by
    have q2 : (sde7_I μ W Q z' z) ^ 2 ≤ (MW * MQ) ^ 2 :=
      (le_abs_self _).trans (sde7_sq_bdd (sde7_I_bdd (μ := μ) hWb hQb z' z))
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hsw : ∫ z, ∫ z', (sde7_I μ W Q z' z) ^ 2 ∂μ ∂μ = ∫ z, ∫ z', (sde7_I μ W Q z z') ^ 2 ∂μ ∂μ :=
    sde7_swap (f := fun a b => (sde7_I μ W Q a b) ^ 2) (hIm.pow_const 2)
      (fun z z' => sde7_sq_bdd (sde7_I_bdd (μ := μ) hWb hQb z z'))
  have hL := sde7_I_L2 hWm hWb hQm hQb hcol hrow
  calc ∫ z, ∫ z', (∫ w, (W w z * Q w z' + Q z w * W w z') ∂μ) ^ 2 ∂μ ∂μ
      = ∫ z, ∫ z', (sde7_I μ W Q z z' + sde7_I μ W Q z' z) ^ 2 ∂μ ∂μ := by
        simp only [hsplit]
    _ ≤ ∫ z, ∫ z', (2 * (sde7_I μ W Q z z') ^ 2 + 2 * (sde7_I μ W Q z' z) ^ 2) ∂μ ∂μ :=
        sde7_dbl_mono hXm hYm hXb hYb hX2
    _ = ∫ z, ∫ z', 2 * (sde7_I μ W Q z z') ^ 2 ∂μ ∂μ
        + ∫ z, ∫ z', 2 * (sde7_I μ W Q z' z) ^ 2 ∂μ ∂μ :=
        sde7_dbl_add hXm2 hYm2 hXb2 hYb2
    _ = 4 * ∫ z, ∫ z', (sde7_I μ W Q z z') ^ 2 ∂μ ∂μ := by
        simp only [integral_const_mul]
        rw [hsw]
        ring
    _ ≤ 4 * (C' * C' * ∫ z, ∫ z', (Q z z') ^ 2 ∂μ ∂μ) := by
        exact mul_le_mul_of_nonneg_left hL (by norm_num)
    _ = 4 * (C' * C') * ∫ z, ∫ z', (Q z z') ^ 2 ∂μ ∂μ := by ring

/-- Cauchy–Schwarz for the double integral `∫∫ Q W`. -/
lemma sde7_D_sq {μ : Measure Phase} [IsProbabilityMeasure μ] {W Q : Phase → Phase → ℝ}
    (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2)) {MW : ℝ}
    (hWb : ∀ a b, |W a b| ≤ MW)
    (hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQb : ∀ a b, |Q a b| ≤ MQ) :
    (∫ z, ∫ z', Q z z' * W z z' ∂μ ∂μ) ^ 2
      ≤ (∫ z, ∫ z', (W z z') ^ 2 ∂μ ∂μ) * ∫ z, ∫ z', (Q z z') ^ 2 ∂μ ∂μ := by
  have hf : Integrable (fun p : Phase × Phase => Q p.1 p.2 * W p.1 p.2) (μ.prod μ) :=
    sde5_integrable_of_bdd (hQm.mul hWm) (M := MQ * MW) (fun p => by
      rw [abs_mul]
      exact mul_le_mul (hQb p.1 p.2) (hWb p.1 p.2) (abs_nonneg _)
        ((abs_nonneg _).trans (hQb p.1 p.2)))
  have hq : Integrable (fun p : Phase × Phase => (Q p.1 p.2) ^ 2) (μ.prod μ) :=
    sde5_integrable_of_bdd (hQm.pow_const 2) (M := MQ ^ 2) (fun p => sde7_sq_bdd (hQb p.1 p.2))
  have hw : Integrable (fun p : Phase × Phase => (W p.1 p.2) ^ 2) (μ.prod μ) :=
    sde5_integrable_of_bdd (hWm.pow_const 2) (M := MW ^ 2) (fun p => sde7_sq_bdd (hWb p.1 p.2))
  have e1 : ∫ z, ∫ z', Q z z' * W z z' ∂μ ∂μ = ∫ p, Q p.1 p.2 * W p.1 p.2 ∂(μ.prod μ) :=
    (integral_prod _ hf).symm
  have e2 : ∫ z, ∫ z', (Q z z') ^ 2 ∂μ ∂μ = ∫ p, (Q p.1 p.2) ^ 2 ∂(μ.prod μ) :=
    (integral_prod _ hq).symm
  have e3 : ∫ z, ∫ z', (W z z') ^ 2 ∂μ ∂μ = ∫ p, (W p.1 p.2) ^ 2 ∂(μ.prod μ) :=
    (integral_prod _ hw).symm
  rw [e1, e2, e3]
  exact (sde7_cs (ν := μ.prod μ) (f := fun p : Phase × Phase => Q p.1 p.2)
    (g := fun p : Phase × Phase => W p.1 p.2) hQm hWm (Mf := MQ) (Mg := MW)
    (fun p => hQb p.1 p.2) (fun p => hWb p.1 p.2)).trans_eq (mul_comm _ _)

end RieszChaos.ProofsB
