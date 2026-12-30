module

public import RieszChaos.ProofsB.Lead.CltMain6
public import RieszChaos.Setting.Empirical
public import RieszChaos.Setting.Linearised

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- Quantitative error bound for one particle number `n + 1`. -/
lemma clt_err_bound {n : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}
    {L R v t : ℝ} (hm : Measurable (Function.uncurry H)) (hs : ∀ x y, H x y = H y x)
    (hc1 : ∀ z, ∫ z', H z z' ∂μ = 0) (hc2 : ∀ y, ∫ x, H x y ∂μ = 0)
    (hL0 : 0 ≤ L) (hR0 : 0 ≤ R) (hb : ∀ x y, |H x y| ≤ L)
    (hrow : ∀ x, ∫ y, H x y ^ 2 ∂μ ≤ R) (hv : 0 ≤ v) :
    ‖(∫ Z, Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1), cltXk H k Z : ℝ) : ℂ))
        ∂(Measure.pi fun _ : Fin (n + 1) => μ))
        - ((Real.exp (-(t ^ 2 * v / 4)) : ℝ) : ℂ)‖
      ≤ cltG3 t v (cltDn μ H R v n) (cltFn L R n) (cltSn μ H L R v n) := by
  have h1 := clt_main_bound (n := n) hm hL0 hb hv hc1 (t := t) (v := v)
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hA : ∫ Z, ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2
      ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤ cltDn μ H R v n :=
    clt_D_le hm hL0 hb hc2 hrow v
  have hA0 : 0 ≤ ∫ Z, ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2
      ∂(Measure.pi fun _ : Fin (n + 1) => μ) := integral_nonneg fun _ => sq_nonneg _
  have hB : ∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ cltFn L R n := by
    unfold cltFn
    exact clt_X4_sum hm hs hc2 hL0 hR0 hb hrow
  have hX2 : ∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ v / 2 + Real.sqrt (cltDn μ H R v n) := by
    rw [clt_X2_sum hm hL0 hb]
    have := clt_Vt_le (μ := μ) (H := H) (n := n) hm hL0 hb v
    have hs' := Real.sqrt_le_sqrt hA
    linarith
  set s : ℝ := Real.sqrt (((n : ℝ) + 1)⁻¹) with hs_def
  have hspos : 0 < s := Real.sqrt_pos.mpr (inv_pos.mpr hN)
  have hs2 : s ^ 2 = ((n : ℝ) + 1)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hN.le)
  have hC := clt_X3_sum (n := n) (μ := μ) (H := H) hm hL0 hb hspos
  have hBs : (∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ))
      / (4 * s) ≤ cltFn L R n / (4 * s) :=
    div_le_div_of_nonneg_right hB (by positivity)
  have hid : cltFn L R n / (4 * s) = s * (L ^ 2 * R / ((n : ℝ) + 1) + 3 * R ^ 2) / 4 := by
    unfold cltFn
    have e : L ^ 2 * R / ((n : ℝ) + 1) ^ 2 + 3 * R ^ 2 / ((n : ℝ) + 1)
        = s ^ 2 * (L ^ 2 * R / ((n : ℝ) + 1) + 3 * R ^ 2) := by
      rw [hs2]; field_simp
    rw [e]
    field_simp
  have hCS : ∑ k : Fin (n + 1), ∫ Z, |cltXk H k Z| ^ 3 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ cltSn μ H L R v n := by
    unfold cltSn
    have hsD : s * ∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
        ≤ s * (v / 2 + Real.sqrt (cltDn μ H R v n)) :=
      mul_le_mul_of_nonneg_left hX2 hspos.le
    have hsD' : s * (v / 2 + Real.sqrt (cltDn μ H R v n)) = Real.sqrt (((n : ℝ) + 1)⁻¹) * (v / 2 + Real.sqrt (cltDn μ H R v n)) := rfl
    linarith [hC, hBs, hid, hsD, hsD']
  have hfin := h1
  unfold cltG3
  set A := ∫ Z, ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ) with hA_def
  set B := ∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) with hB_def
  set C := ∑ k : Fin (n + 1), ∫ Z, |cltXk H k Z| ^ 3 ∂(Measure.pi fun _ : Fin (n + 1) => μ) with hC_def
  set K := Real.exp (t ^ 2 * (v / 2 + 1) / 2) with hK_def
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hsqA : Real.sqrt A ≤ Real.sqrt (cltDn μ H R v n) := Real.sqrt_le_sqrt hA
  have hT1 : 2 * A + K * (t ^ 2 / 2 * (Real.sqrt A + (v + 1) * A))
      ≤ 2 * cltDn μ H R v n + K * (t ^ 2 / 2 * (Real.sqrt (cltDn μ H R v n) + (v + 1) * cltDn μ H R v n)) := by
    have ha : 0 ≤ t ^ 2 / 2 := by positivity
    have hv1 : 0 ≤ v + 1 := by linarith
    have hmid : t ^ 2 / 2 * (Real.sqrt A + (v + 1) * A)
        ≤ t ^ 2 / 2 * (Real.sqrt (cltDn μ H R v n) + (v + 1) * cltDn μ H R v n) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hA, hsqA, hA0]) ha
    nlinarith [mul_le_mul_of_nonneg_left hmid hK0]
  have hT2 : K * K * (t ^ 4 / 2 * B + 4 * |t| ^ 3 * C)
      ≤ K * K * (t ^ 4 / 2 * cltFn L R n + 4 * |t| ^ 3 * cltSn μ H L R v n) := by
    have hKK : 0 ≤ K * K := mul_nonneg hK0 hK0
    apply mul_le_mul_of_nonneg_left _ hKK
    have h4 : 0 ≤ t ^ 4 / 2 := by positivity
    have h3 : 0 ≤ 4 * |t| ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hB h4, mul_le_mul_of_nonneg_left hCS h3]
  linarith [hfin, hT1, hT2]

end RieszChaos.ProofsB
