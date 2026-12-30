module

public import RieszChaos.ProofsB.Lead.CltMain4
public import RieszChaos.ProofsB.Lead.CltVar5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

section Sums

variable {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ} {n : ℕ}

lemma clt_vk_eq_T (k : Fin (n + 1)) (Z : Fin (n + 1) → X) :
    cltVk μ H k Z = (((n : ℝ) + 1)⁻¹) ^ 2 * ∫ x, cltT (fun y => H y x) (k : ℕ) Z ^ 2 ∂μ := by
  unfold cltVk cltXk
  simp only [mul_pow, cltY_update]
  rw [integral_const_mul]

lemma clt_Vt_eq (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (Z : Fin (n + 1) → X) :
    ∑ k : Fin (n + 1), cltVk μ H k Z
      = cltSig μ H Z + (((n : ℝ) + 1)⁻¹) ^ 2 * (∑ a : Fin (n + 1), cltW a a) * cltVN μ H := by
  rw [Finset.sum_congr rfl fun k _ => clt_vk_eq_T (μ := μ) (H := H) k Z]
  exact clt_Vtot hm hL0 hb Z

/-- Bound on the centred total variance. -/
lemma clt_D_le (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (hc2 : ∀ w, ∫ x, H x w ∂μ = 0) {R : ℝ}
    (hrow : ∀ x, ∫ y, H x y ^ 2 ∂μ ≤ R) (v : ℝ) :
    ∫ Z, ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ 2 * (R ^ 2 / ((n : ℝ) + 1) + 2 * cltG2 μ H)
        + 2 * ((((n : ℝ) + 1)⁻¹) ^ 2 * (∑ a : Fin (n + 1), cltW a a) * cltVN μ H - v / 2) ^ 2 := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hP
  set m : ℝ := (((n : ℝ) + 1)⁻¹) ^ 2 * (∑ a : Fin (n + 1), cltW a a) * cltVN μ H with hm_def
  have hsig_eq : ∀ Z, cltSig μ H Z = (∑ k : Fin (n + 1), cltVk μ H k Z) - m := fun Z => by
    have := clt_Vt_eq (μ := μ) (H := H) hm hL0 hb Z
    rw [hm_def]; linarith
  have hVt_m : Measurable (fun Z : Fin (n + 1) → X => ∑ k : Fin (n + 1), cltVk μ H k Z) :=
    Finset.measurable_sum _ fun k _ => clt_vk_meas hm k
  have hsig_m : Measurable (cltSig (n := n) μ H) := by
    have hf : cltSig (n := n) μ H = fun Z => (∑ k : Fin (n + 1), cltVk μ H k Z) - m := funext hsig_eq
    rw [hf]
    exact hVt_m.sub measurable_const
  have hsig_b : ∀ Z, |cltSig μ H Z| ≤ ((n : ℝ) + 1) * L ^ 2 + |m| := fun Z => by
    rw [hsig_eq Z]
    have h1 := clt_vt_bdd (n := n) (μ := μ) hb hL0 Z
    calc |(∑ k : Fin (n + 1), cltVk μ H k Z) - m|
        ≤ |∑ k : Fin (n + 1), cltVk μ H k Z| + |m| := abs_sub _ _
      _ ≤ _ := by linarith
  have hsq_i : Integrable (fun Z => cltSig μ H Z ^ 2) P :=
    clt_integrable_bdd (hsig_m.pow_const 2) (C := (((n : ℝ) + 1) * L ^ 2 + |m|) ^ 2)
      (fun Z => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hsig_b Z) 2)
  have hpt : ∀ Z, ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2
      ≤ 2 * cltSig μ H Z ^ 2 + 2 * (m - v / 2) ^ 2 := fun Z => by
    have h : (∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2 = cltSig μ H Z + (m - v / 2) := by
      rw [hsig_eq Z]; ring
    rw [h]
    nlinarith [sq_nonneg (cltSig μ H Z - (m - v / 2))]
  have hsig := clt_sigma_sq (n := n) (μ := μ) (H := H) hm hL0 hb hc2 hrow
  calc ∫ Z, ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2 ∂P
      ≤ ∫ Z, (2 * cltSig μ H Z ^ 2 + 2 * (m - v / 2) ^ 2) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun Z => sq_nonneg _)
          ((hsq_i.const_mul 2).add (integrable_const _)) (ae_of_all _ hpt)
    _ = 2 * ∫ Z, cltSig μ H Z ^ 2 ∂P + 2 * (m - v / 2) ^ 2 := by
        rw [integral_add (hsq_i.const_mul 2) (integrable_const _), integral_const_mul]
        simp
    _ ≤ _ := by linarith

/-- Fourth moments summed over the coordinates. -/
lemma clt_X4_sum (hm : Measurable (Function.uncurry H)) (hs : ∀ x y, H x y = H y x)
    (hc2 : ∀ y, ∫ x, H x y ∂μ = 0) {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hb : ∀ x y, |H x y| ≤ L) (hrow : ∀ x, ∫ y, H x y ^ 2 ∂μ ≤ R) :
    ∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ L ^ 2 * R / ((n : ℝ) + 1) ^ 2 + 3 * R ^ 2 / ((n : ℝ) + 1) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk : ∀ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ (((n : ℝ) + 1)⁻¹) ^ 4 * (((n : ℝ) + 1) * (L ^ 2 * R) + 3 * ((n : ℝ) + 1) ^ 2 * R ^ 2) := by
    intro k
    have e : ∀ Z, cltXk H k Z ^ 4 = (((n : ℝ) + 1)⁻¹) ^ 4 * cltY H k Z ^ 4 := fun Z => by
      unfold cltXk; ring
    simp_rw [e]
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h4 := clt_fourth_term (μ := μ) hm hs hc2 hL0 hR0 hb hrow k
    have hk' : ((k : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      have := k.isLt
      exact_mod_cast this.le
    have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := by positivity
    have hLR : 0 ≤ L ^ 2 * R := mul_nonneg (sq_nonneg _) hR0
    calc _ ≤ _ := h4
      _ ≤ _ := by gcongr
  calc ∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ ∑ _k : Fin (n + 1), (((n : ℝ) + 1)⁻¹) ^ 4
          * (((n : ℝ) + 1) * (L ^ 2 * R) + 3 * ((n : ℝ) + 1) ^ 2 * R ^ 2) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = L ^ 2 * R / ((n : ℝ) + 1) ^ 2 + 3 * R ^ 2 / ((n : ℝ) + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        push_cast
        ring

/-- AM-GM summed over the coordinates. -/
lemma clt_X3_sum (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) {s : ℝ} (hs : 0 < s) :
    ∑ k : Fin (n + 1), ∫ Z, |cltXk H k Z| ^ 3 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ s * ∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
        + (∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ))
          / (4 * s) := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hP
  have hk : ∀ k : Fin (n + 1), ∫ Z, |cltXk H k Z| ^ 3 ∂P
      ≤ s * ∫ Z, cltXk H k Z ^ 2 ∂P + (∫ Z, cltXk H k Z ^ 4 ∂P) / (4 * s) := by
    intro k
    have hX := clt_xk_meas hm k
    have hXb : ∀ Z, |cltXk H k Z| ≤ L := fun Z => clt_xk_bdd hb hL0 k Z
    have hi2 : Integrable (fun Z => cltXk H k Z ^ 2) P :=
      clt_integrable_bdd (hX.pow_const 2) (C := L ^ 2) (fun Z => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hXb Z) 2)
    have hi4 : Integrable (fun Z => cltXk H k Z ^ 4) P :=
      clt_integrable_bdd (hX.pow_const 4) (C := L ^ 4) (fun Z => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hXb Z) 4)
    have hi3 : Integrable (fun Z => |cltXk H k Z| ^ 3) P :=
      clt_integrable_bdd ((continuous_abs.measurable.comp hX).pow_const 3) (C := L ^ 3)
        (fun Z => by
          rw [abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hXb Z) 3)
    calc ∫ Z, |cltXk H k Z| ^ 3 ∂P
        ≤ ∫ Z, (s * cltXk H k Z ^ 2 + cltXk H k Z ^ 4 / (4 * s)) ∂P :=
          integral_mono hi3 ((hi2.const_mul s).add (hi4.div_const _))
            (fun Z => clt_cube_amgm hs _)
      _ = s * ∫ Z, cltXk H k Z ^ 2 ∂P + (∫ Z, cltXk H k Z ^ 4 ∂P) / (4 * s) := by
          rw [integral_add (hi2.const_mul s) (hi4.div_const _), integral_const_mul,
            integral_div]
  calc ∑ k : Fin (n + 1), ∫ Z, |cltXk H k Z| ^ 3 ∂P
      ≤ ∑ k : Fin (n + 1), (s * ∫ Z, cltXk H k Z ^ 2 ∂P + (∫ Z, cltXk H k Z ^ 4 ∂P) / (4 * s)) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]

end Sums

end RieszChaos.ProofsB
