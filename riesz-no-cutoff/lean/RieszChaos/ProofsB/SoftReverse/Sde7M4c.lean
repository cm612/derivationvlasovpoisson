module

public import RieszChaos.ProofsB.SoftReverse.Sde7M4b
public import RieszChaos.ProofsB.SoftReverse.SdxL2

/-! # M4c: Schur-type `L²` bound for the pair kernel `sdeTQ` (prefix `sde7_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

/-- First summand of the pair kernel: `I(z,z') = ∫ W(w,z) Q(w,z') dμ(w)`. -/
noncomputable def sde7_I (μ : Measure Phase) (W Q : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  ∫ w, W w z * Q w z' ∂μ

lemma sde7_I_meas {μ : Measure Phase} [SFinite μ] {W Q : Phase → Phase → ℝ}
    (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2))
    (hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2)) :
    Measurable (fun p : Phase × Phase => sde7_I μ W Q p.1 p.2) := by
  have hG : Measurable (fun q : (Phase × Phase) × Phase => W q.2 q.1.1 * Q q.2 q.1.2) :=
    (hWm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (hQm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact sde7_pm hG

lemma sde7_I_bdd {μ : Measure Phase} [IsProbabilityMeasure μ] {W Q : Phase → Phase → ℝ}
    {MW MQ : ℝ} (hWb : ∀ a b, |W a b| ≤ MW) (hQb : ∀ a b, |Q a b| ≤ MQ) (z z' : Phase) :
    |sde7_I μ W Q z z'| ≤ MW * MQ := by
  unfold sde7_I
  exact sde7_abs_int_le (fun w => by
    rw [abs_mul]
    exact mul_le_mul (hWb w z) (hQb w z') (abs_nonneg _) ((abs_nonneg _).trans (hWb w z)))

lemma sde7_sq_bdd {x M : ℝ} (h : |x| ≤ M) : |x ^ 2| ≤ M ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  have := pow_le_pow_left₀ (abs_nonneg x) h 2
  rwa [sq_abs] at this

/-- Schur bound: `∫∫ I² ≤ C'² ∫∫ Q²` under the row and column `L¹` bounds on `W`. -/
lemma sde7_I_L2 {μ : Measure Phase} [IsProbabilityMeasure μ] {W Q : Phase → Phase → ℝ}
    (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2)) {MW : ℝ}
    (hWb : ∀ a b, |W a b| ≤ MW)
    (hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQb : ∀ a b, |Q a b| ≤ MQ) {C' : ℝ}
    (hcol : ∀ z, ∫ w, |W w z| ∂μ ≤ C') (hrow : ∀ w, ∫ z, |W w z| ∂μ ≤ C') :
    ∫ z, ∫ z', (sde7_I μ W Q z z') ^ 2 ∂μ ∂μ ≤ C' * C' * ∫ z, ∫ z', (Q z z') ^ 2 ∂μ ∂μ := by
  have hkm : Measurable (fun p : Phase × Phase => |W p.1 p.2|) :=
    continuous_abs.measurable.comp hWm
  have hFm : Measurable (fun p : Phase × Phase => |Q p.1 p.2|) :=
    continuous_abs.measurable.comp hQm
  have hS := sdx_schur_L2 (μ := μ) (k := fun w z => |W w z|) (F := fun w z => |Q w z|)
    (B := MW) (C := MQ) (fun w z => abs_nonneg _) hkm
    (fun w z => by rw [abs_abs]; exact hWb w z)
    hFm (fun w z => by rw [abs_abs]; exact hQb w z) hcol hrow
  simp only [sq_abs] at hS
  have hX : ∀ z z', (sde7_I μ W Q z z') ^ 2 ≤ (∫ w, |W w z| * |Q w z'| ∂μ) ^ 2 := by
    intro z z'
    have hab : |sde7_I μ W Q z z'| ≤ ∫ w, |W w z| * |Q w z'| ∂μ := by
      unfold sde7_I
      exact abs_integral_le_integral_abs.trans
        (integral_congr_ae (ae_of_all _ fun w => abs_mul _ _)).le
    have := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rwa [sq_abs] at this
  have hXm : Measurable (fun p : Phase × Phase => (sde7_I μ W Q p.1 p.2) ^ 2) :=
    (sde7_I_meas hWm hQm).pow_const 2
  have hYm : Measurable (fun p : Phase × Phase => (∫ w, |W w p.1| * |Q w p.2| ∂μ) ^ 2) := by
    have hG : Measurable (fun q : (Phase × Phase) × Phase => |W q.2 q.1.1| * |Q q.2 q.1.2|) :=
      (hkm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
        (hFm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (sde7_pm hG).pow_const 2
  have hXb : ∀ z z', |(sde7_I μ W Q z z') ^ 2| ≤ (MW * MQ) ^ 2 :=
    fun z z' => sde7_sq_bdd (sde7_I_bdd hWb hQb z z')
  have hYb : ∀ z z', |(∫ w, |W w z| * |Q w z'| ∂μ) ^ 2| ≤ (MW * MQ) ^ 2 := fun z z' =>
    sde7_sq_bdd (sde7_abs_int_le (fun w => by
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact mul_le_mul (hWb w z) (hQb w z') (abs_nonneg _) ((abs_nonneg _).trans (hWb w z))))
  exact (sde7_dbl_mono hXm hYm hXb hYb hX).trans hS

end RieszChaos.ProofsB
