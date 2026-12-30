module

public import RieszChaos.ProofsB.SoftReverse.SdfSchur
public import RieszChaos.ProofsB.SoftReverse.SdyDefs

/-! # S2(a): Schatten-4 bound for the perturbation kernel `R` (prefix `sdf_`)

Given a kernel `R` with `|R z z'| ≤ C₁ (d E₃ + √d E₂ + √d)`, `E_a = sdyE a d (X_{z,z'})`, and the row/column
bounds `∫E₂ ≤ C₂`, `∫E₃ ≤ C₂(1+ℓ)` in both marks, the operator of `R` is in `S_4` with
`‖R‖_{S_4} ≤ C₃ d^{1/8}(1+ℓ)`, where `C₃` depends only on `C₁, C₂`.

Pointwise envelope facts: `d E₂² ≤ E₃` (since `max ≥ d`), `E₃ ≤ d^{-3}`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

lemma sdfE_measurable (a d : ℝ) (hd : 0 < d) : Measurable (sdyE a d) := by
  unfold sdyE
  apply Continuous.measurable
  apply Continuous.rpow_const (continuous_norm.max continuous_const)
  intro x
  left
  exact (lt_of_lt_of_le hd (le_max_right _ _)).ne'

lemma sdfE_nonneg (a d : ℝ) (x : Pos) : 0 ≤ sdyE a d x :=
  Real.rpow_nonneg ((norm_nonneg x).trans (le_max_left _ _)) _

lemma sdfE_le (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (x : Pos) : sdyE a d x ≤ d ^ (-a) := by
  unfold sdyE
  exact Real.rpow_le_rpow_of_nonpos hd (le_max_right _ _) (by linarith)

lemma sdfE_sq_eq (m : ℝ) (hm : 0 < m) : (m ^ (-(2:ℝ))) ^ 2 = m ^ (-(3:ℝ)) * m ^ (-(1:ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le, ← Real.rpow_add hm]
  congr 1
  norm_num

/-- `d E₂² ≤ E₃` pointwise. -/
lemma sdfE_sq_le (d : ℝ) (hd : 0 < d) (x : Pos) : d * (sdyE 2 d x) ^ 2 ≤ sdyE 3 d x := by
  unfold sdyE
  have hm : 0 < max ‖x‖ d := lt_of_lt_of_le hd (le_max_right _ _)
  have hdm : d ≤ max ‖x‖ d := le_max_right _ _
  rw [sdfE_sq_eq _ hm, Real.rpow_neg_one]
  have h2 : d * (max ‖x‖ d)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hm]
    linarith
  have h3 : 0 ≤ (max ‖x‖ d) ^ (-(3:ℝ)) := Real.rpow_nonneg hm.le _
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

lemma sdf_pow_neg_three {d : ℝ} (hd : 0 < d) : d ^ 2 * d ^ (-(3:ℝ)) = d⁻¹ := by
  rw [Real.rpow_neg hd.le]
  have h3 : d ^ (3:ℝ) = d ^ 3 := by norm_num
  rw [h3]
  field_simp

/-- The algebra of the final constant. -/
lemma sdf_alg_bound {C₁ C₂ L s : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hL : 1 ≤ L) (hs0 : 0 < s)
    (hs1 : s ≤ 1) :
    C₁ ^ 4 * C₂ ^ 3 * s ^ 2 * L ^ 3 + C₁ ^ 4 * C₂ ^ 2 * (C₂ + 1) * L ^ 2 * s
      + C₁ ^ 4 * C₂ * (C₂ + 1) * L * (C₂ * L + 2 * C₂ + 1) * s ^ 2 * s
      + C₁ ^ 4 * (C₂ + 1) ^ 2 * (C₂ * L + 2 * C₂ + 1) * s ^ 2
      ≤ 8 * C₁ ^ 4 * (C₂ + 1) ^ 3 * L ^ 3 * s := by
  have hB : C₂ ≤ C₂ + 1 := by linarith
  have hB0 : 0 ≤ C₂ + 1 := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hQ0 : 0 ≤ C₂ * L + 2 * C₂ + 1 := by nlinarith
  have hQ : C₂ * L + 2 * C₂ + 1 ≤ 3 * (C₂ + 1) * L := by nlinarith
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hC4 : 0 ≤ C₁ ^ 4 := by positivity
  have hs2' : 0 ≤ s ^ 2 := by positivity
  -- term 1
  have t1 : C₁ ^ 4 * C₂ ^ 3 * s ^ 2 * L ^ 3 ≤ C₁ ^ 4 * (C₂ + 1) ^ 3 * L ^ 3 * s := by
    have a1 : C₂ ^ 3 ≤ (C₂ + 1) ^ 3 := pow_le_pow_left₀ hC₂ hB 3
    have e1 : C₁ ^ 4 * C₂ ^ 3 ≤ C₁ ^ 4 * (C₂ + 1) ^ 3 := mul_le_mul_of_nonneg_left a1 hC4
    have e2 : (C₁ ^ 4 * C₂ ^ 3) * s ^ 2 ≤ (C₁ ^ 4 * (C₂ + 1) ^ 3) * s :=
      mul_le_mul e1 hs2 hs2' (mul_nonneg hC4 (pow_nonneg hB0 3))
    have e3 := mul_le_mul_of_nonneg_right e2 (pow_nonneg hL0 3)
    nlinarith [e3]
  -- term 2
  have t2 : C₁ ^ 4 * C₂ ^ 2 * (C₂ + 1) * L ^ 2 * s ≤ C₁ ^ 4 * (C₂ + 1) ^ 3 * L ^ 3 * s := by
    have a2 : C₂ ^ 2 * (C₂ + 1) ≤ (C₂ + 1) ^ 3 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₂ hB 2) hB0
      nlinarith [this]
    have e1 : C₁ ^ 4 * (C₂ ^ 2 * (C₂ + 1)) ≤ C₁ ^ 4 * (C₂ + 1) ^ 3 :=
      mul_le_mul_of_nonneg_left a2 hC4
    have e2 : C₁ ^ 4 * (C₂ ^ 2 * (C₂ + 1)) * L ^ 2 ≤ C₁ ^ 4 * (C₂ + 1) ^ 3 * L ^ 2 :=
      mul_le_mul_of_nonneg_right e1 (sq_nonneg L)
    have e3 : C₁ ^ 4 * (C₂ + 1) ^ 3 * L ^ 2 ≤ C₁ ^ 4 * (C₂ + 1) ^ 3 * L ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC4 (pow_nonneg hB0 3))
      exact pow_le_pow_right₀ hL (by norm_num)
    have e4 := mul_le_mul_of_nonneg_right (e2.trans e3) hs0.le
    nlinarith [e4]
  -- term 3
  have t3 : C₁ ^ 4 * C₂ * (C₂ + 1) * L * (C₂ * L + 2 * C₂ + 1) * s ^ 2 * s
      ≤ 3 * C₁ ^ 4 * (C₂ + 1) ^ 3 * L ^ 3 * s := by
    have hs3 : s ^ 2 * s ≤ s := by nlinarith
    have hs3' : 0 ≤ s ^ 2 * s := by positivity
    have a3 : C₂ * (C₂ + 1) * L * (C₂ * L + 2 * C₂ + 1) ≤ (C₂ + 1) ^ 2 * (3 * (C₂ + 1) * L) * L := by
      have u1 : C₂ * (C₂ + 1) ≤ (C₂ + 1) ^ 2 := by nlinarith
      have u2 : C₂ * L + 2 * C₂ + 1 ≤ 3 * (C₂ + 1) * L := hQ
      have u3 : C₂ * (C₂ + 1) * L ≤ (C₂ + 1) ^ 2 * L :=
        mul_le_mul_of_nonneg_right u1 hL0
      have u4 := mul_le_mul u3 u2 hQ0 (mul_nonneg (sq_nonneg _) hL0)
      nlinarith [u4]
    have e1 : C₁ ^ 4 * (C₂ * (C₂ + 1) * L * (C₂ * L + 2 * C₂ + 1))
        ≤ C₁ ^ 4 * ((C₂ + 1) ^ 2 * (3 * (C₂ + 1) * L) * L) :=
      mul_le_mul_of_nonneg_left a3 hC4
    have hb3 : 0 ≤ C₁ ^ 4 * ((C₂ + 1) ^ 2 * (3 * (C₂ + 1) * L) * L) :=
      mul_nonneg hC4 (mul_nonneg (mul_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hB0) hL0)) hL0)
    have e2 := mul_le_mul e1 hs3 hs3' hb3
    have e3 : C₁ ^ 4 * ((C₂ + 1) ^ 2 * (3 * (C₂ + 1) * L) * L) * s
        ≤ 3 * C₁ ^ 4 * (C₂ + 1) ^ 3 * L ^ 3 * s := by
      have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
      have hpos : 0 ≤ 3 * C₁ ^ 4 * (C₂ + 1) ^ 3 * s :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC4) (pow_nonneg hB0 3)) hs0.le
      nlinarith [mul_le_mul_of_nonneg_left hL23 hpos]
    nlinarith [e2, e3]
  -- term 4
  have t4 : C₁ ^ 4 * (C₂ + 1) ^ 2 * (C₂ * L + 2 * C₂ + 1) * s ^ 2
      ≤ 3 * C₁ ^ 4 * (C₂ + 1) ^ 3 * L ^ 3 * s := by
    have e1 : C₁ ^ 4 * (C₂ + 1) ^ 2 * (C₂ * L + 2 * C₂ + 1)
        ≤ C₁ ^ 4 * (C₂ + 1) ^ 2 * (3 * (C₂ + 1) * L) :=
      mul_le_mul_of_nonneg_left hQ (mul_nonneg hC4 (sq_nonneg _))
    have e2 := mul_le_mul e1 hs2 hs2' (mul_nonneg (mul_nonneg hC4 (sq_nonneg _))
      (mul_nonneg (by linarith) hL0))
    have e3 : C₁ ^ 4 * (C₂ + 1) ^ 2 * (3 * (C₂ + 1) * L) * s
        ≤ 3 * C₁ ^ 4 * (C₂ + 1) ^ 3 * L ^ 3 * s := by
      have : 0 ≤ C₁ ^ 4 * (C₂ + 1) ^ 3 * s := mul_nonneg (mul_nonneg hC4 (pow_nonneg hB0 3)) hs0.le
      nlinarith [mul_le_mul_of_nonneg_left (show L ≤ L ^ 3 by nlinarith) this]
    linarith [e2, e3]
  linarith [t1, t2, t3, t4]

set_option maxHeartbeats 800000 in
/-- **S2(a).** For a kernel `R` with the pointwise bound `|R| ≤ C₁ (d E₃ + √d (E₂ + 1))` and the row/column
bounds `∫E₂ ≤ C₂`, `∫E₃ ≤ C₂(1+ℓ)` (both marks), the operator represented by `R` is in `S_4` with
`‖R‖_{S_4} ≤ C₃ d^{1/8}(1+ℓ)`; `C₃` depends only on `C₁, C₂`. -/
theorem sdf_R_S4 {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (d ℓ : ℝ)
      (Xs : Phase → Phase → Pos) (R : Phase → Phase → ℝ),
      0 < d → d ≤ 1 → 0 ≤ ℓ → Measurable (Function.uncurry Xs) →
      Measurable (Function.uncurry R) →
      (∀ z z', |R z z'| ≤ C₁ * (d * sdyE 3 d (Xs z z') + Real.sqrt d * sdyE 2 d (Xs z z')
          + Real.sqrt d)) →
      (∀ w, ∫ z, sdyE 2 d (Xs w z) ∂μ ≤ C₂) → (∀ z, ∫ w, sdyE 2 d (Xs w z) ∂μ ≤ C₂) →
      (∀ w, ∫ z, sdyE 3 d (Xs w z) ∂μ ≤ C₂ * (1 + ℓ)) →
      (∀ z, ∫ w, sdyE 3 d (Xs w z) ∂μ ≤ C₂ * (1 + ℓ)) →
      ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, RepresentsIntegralOperator R T ∧
        ∃ h : IsSchatten4 T, schatten4Norm T h ≤ C₃ * d ^ ((1 : ℝ) / 8) * (1 + ℓ) := by
  refine ⟨32 * C₁ ^ 4 * (C₂ + 1) ^ 3 + 1, add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg hC₁ 4)) (pow_nonneg (by linarith) 3)) zero_le_one, ?_⟩
  intro μ _ d ℓ Xs R hd hd1 hℓ hXs hRm hRb hr2 hc2 hr3 hc3
  have hE2 : Measurable (Function.uncurry fun w z => sdyE 2 d (Xs w z)) :=
    (sdfE_measurable 2 d hd).comp hXs
  have hE3 : Measurable (Function.uncurry fun w z => sdyE 3 d (Xs w z)) :=
    (sdfE_measurable 3 d hd).comp hXs
  have hL1 : (1 : ℝ) ≤ 1 + ℓ := by linarith
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hs1 : Real.sqrt d ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hd1
  have hs2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  set s := Real.sqrt d with hs_def
  have hsne : s ≠ 0 := hs0.ne'
  -- measurability and integrability of the envelopes
  have hI2 : ∀ w, Integrable (fun z => sdyE 2 d (Xs w z)) μ := fun w =>
    sdf_integrable_of_bdd (sdf_meas_fix_fst hE2 w) (C := d ^ (-(2:ℝ))) (fun z => by
      rw [abs_of_nonneg (sdfE_nonneg _ _ _)]; exact sdfE_le 2 d (by norm_num) hd _)
  have hI2' : ∀ z, Integrable (fun w => sdyE 2 d (Xs w z)) μ := fun z =>
    sdf_integrable_of_bdd (sdf_meas_fix_snd hE2 z) (C := d ^ (-(2:ℝ))) (fun w => by
      rw [abs_of_nonneg (sdfE_nonneg _ _ _)]; exact sdfE_le 2 d (by norm_num) hd _)
  have hI3' : ∀ z, Integrable (fun w => sdyE 3 d (Xs w z)) μ := fun z =>
    sdf_integrable_of_bdd (sdf_meas_fix_snd hE3 z) (C := d ^ (-(3:ℝ))) (fun w => by
      rw [abs_of_nonneg (sdfE_nonneg _ _ _)]; exact sdfE_le 3 d (by norm_num) hd _)
  -- the two summands and their bounds
  have hg₁n : ∀ w z, 0 ≤ C₁ * d * sdyE 3 d (Xs w z) := fun w z =>
    mul_nonneg (mul_nonneg hC₁ hd.le) (sdfE_nonneg _ _ _)
  have hg₂n : ∀ w z, 0 ≤ C₁ * s * (sdyE 2 d (Xs w z) + 1) := fun w z =>
    mul_nonneg (mul_nonneg hC₁ hs0.le) (by linarith [sdfE_nonneg 2 d (Xs w z)])
  have hg₁b : ∀ w z, |C₁ * d * sdyE 3 d (Xs w z)| ≤ C₁ * d * d ^ (-(3:ℝ)) := fun w z => by
    rw [abs_of_nonneg (hg₁n w z)]
    exact mul_le_mul_of_nonneg_left (sdfE_le 3 d (by norm_num) hd _) (mul_nonneg hC₁ hd.le)
  have hg₂b : ∀ w z, |C₁ * s * (sdyE 2 d (Xs w z) + 1)| ≤ C₁ * s * (d ^ (-(2:ℝ)) + 1) :=
    fun w z => by
      rw [abs_of_nonneg (hg₂n w z)]
      exact mul_le_mul_of_nonneg_left (by linarith [sdfE_le 2 d (by norm_num) hd (Xs w z)])
        (mul_nonneg hC₁ hs0.le)
  have hRg : ∀ z z', |R z z'| ≤ C₁ * d * sdyE 3 d (Xs z z') + C₁ * s * (sdyE 2 d (Xs z z') + 1) :=
    fun z z' => by
      calc |R z z'| ≤ C₁ * (d * sdyE 3 d (Xs z z') + s * sdyE 2 d (Xs z z') + s) := hRb z z'
        _ = _ := by ring
  have hg₁m : Measurable (Function.uncurry fun w z => C₁ * d * sdyE 3 d (Xs w z)) :=
    measurable_const.mul hE3
  have hg₂m : Measurable (Function.uncurry fun w z => C₁ * s * (sdyE 2 d (Xs w z) + 1)) :=
    measurable_const.mul (hE2.add measurable_const)
  -- the constants
  obtain ⟨α₁, hα₁def⟩ : ∃ a : ℝ, a = C₁ ^ 2 * d⁻¹ * (C₂ * (1 + ℓ)) := ⟨_, rfl⟩
  obtain ⟨α₂, hα₂def⟩ : ∃ a : ℝ, a = C₁ ^ 2 * (C₂ * (1 + ℓ) + 2 * C₂ + 1) := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁def⟩ : ∃ a : ℝ, a = C₁ * d * (C₂ * (1 + ℓ)) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂def⟩ : ∃ a : ℝ, a = C₁ * s * (C₂ + 1) := ⟨_, rfl⟩
  have hL0 : (0:ℝ) ≤ 1 + ℓ := by linarith
  have hα₁0 : 0 ≤ α₁ := by
    rw [hα₁def]
    exact mul_nonneg (mul_nonneg (sq_nonneg C₁) (inv_nonneg.2 hd.le)) (mul_nonneg hC₂ hL0)
  have hα₂0 : 0 ≤ α₂ := by
    rw [hα₂def]
    have := mul_nonneg hC₂ hL0
    exact mul_nonneg (sq_nonneg C₁) (by linarith)
  have hb₁0 : 0 ≤ b₁ := by
    rw [hb₁def]; exact mul_nonneg (mul_nonneg hC₁ hd.le) (mul_nonneg hC₂ hL0)
  have hb₂0 : 0 ≤ b₂ := by
    rw [hb₂def]; exact mul_nonneg (mul_nonneg hC₁ hs0.le) (by linarith)
  -- the `L²` bound of the first constant
  have hα₁ : ∀ z, ∫ w, (C₁ * d * sdyE 3 d (Xs w z)) ^ 2 ∂μ ≤ α₁ := by
    intro z
    have hpt : ∀ w, (C₁ * d * sdyE 3 d (Xs w z)) ^ 2
        ≤ (C₁ ^ 2 * (d ^ 2 * d ^ (-(3:ℝ)))) * sdyE 3 d (Xs w z) := by
      intro w
      have hE := sdfE_nonneg 3 d (Xs w z)
      have hEb := sdfE_le 3 d (by norm_num) hd (Xs w z)
      have hK : 0 ≤ C₁ ^ 2 * d ^ 2 * sdyE 3 d (Xs w z) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hE
      calc (C₁ * d * sdyE 3 d (Xs w z)) ^ 2
          = (C₁ ^ 2 * d ^ 2 * sdyE 3 d (Xs w z)) * sdyE 3 d (Xs w z) := by ring
        _ ≤ (C₁ ^ 2 * d ^ 2 * sdyE 3 d (Xs w z)) * d ^ (-(3:ℝ)) :=
            mul_le_mul_of_nonneg_left hEb hK
        _ = (C₁ ^ 2 * (d ^ 2 * d ^ (-(3:ℝ)))) * sdyE 3 d (Xs w z) := by ring
    have hint1 : Integrable (fun w => (C₁ * d * sdyE 3 d (Xs w z)) ^ 2) μ := by
      refine sdf_integrable_of_bdd
        ((measurable_const.mul (sdf_meas_fix_snd hE3 z)).pow_const 2)
        (C := (C₁ * d * d ^ (-(3:ℝ))) ^ 2) (fun w => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      have := pow_le_pow_left₀ (abs_nonneg _) (hg₁b w z) 2
      rwa [sq_abs] at this
    calc ∫ w, (C₁ * d * sdyE 3 d (Xs w z)) ^ 2 ∂μ
        ≤ ∫ w, (C₁ ^ 2 * (d ^ 2 * d ^ (-(3:ℝ)))) * sdyE 3 d (Xs w z) ∂μ :=
          integral_mono hint1 ((hI3' z).const_mul _) (fun w => hpt w)
      _ = (C₁ ^ 2 * (d ^ 2 * d ^ (-(3:ℝ)))) * ∫ w, sdyE 3 d (Xs w z) ∂μ := integral_const_mul _ _
      _ ≤ (C₁ ^ 2 * (d ^ 2 * d ^ (-(3:ℝ)))) * (C₂ * (1 + ℓ)) :=
          mul_le_mul_of_nonneg_left (hc3 z)
            (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hd.le _)))
      _ = α₁ := by rw [hα₁def, sdf_pow_neg_three hd]
  -- the second constant
  have hα₂ : ∀ z, ∫ w, (C₁ * s * (sdyE 2 d (Xs w z) + 1)) ^ 2 ∂μ ≤ α₂ := by
    intro z
    have hpt : ∀ w, (C₁ * s * (sdyE 2 d (Xs w z) + 1)) ^ 2
        ≤ C₁ ^ 2 * (sdyE 3 d (Xs w z) + 2 * sdyE 2 d (Xs w z) + 1) := by
      intro w
      have hE2n := sdfE_nonneg 2 d (Xs w z)
      have hkey : d * (sdyE 2 d (Xs w z) + 1) ^ 2
          ≤ sdyE 3 d (Xs w z) + 2 * sdyE 2 d (Xs w z) + 1 := by
        have h1 := sdfE_sq_le d hd (Xs w z)
        have h2 : d * sdyE 2 d (Xs w z) ≤ sdyE 2 d (Xs w z) := mul_le_of_le_one_left hE2n hd1
        nlinarith [h1, h2]
      have h3 : (C₁ * s * (sdyE 2 d (Xs w z) + 1)) ^ 2
          = C₁ ^ 2 * (s ^ 2) * (sdyE 2 d (Xs w z) + 1) ^ 2 := by ring
      rw [h3, hs2]
      have := mul_le_mul_of_nonneg_left hkey (sq_nonneg C₁)
      nlinarith [this]
    have hint1 : Integrable (fun w => (C₁ * s * (sdyE 2 d (Xs w z) + 1)) ^ 2) μ := by
      refine sdf_integrable_of_bdd
        ((measurable_const.mul ((sdf_meas_fix_snd hE2 z).add measurable_const)).pow_const 2)
        (C := (C₁ * s * (d ^ (-(2:ℝ)) + 1)) ^ 2) (fun w => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      have := pow_le_pow_left₀ (abs_nonneg _) (hg₂b w z) 2
      rwa [sq_abs] at this
    have hint2 : Integrable (fun w => C₁ ^ 2 * (sdyE 3 d (Xs w z) + 2 * sdyE 2 d (Xs w z) + 1)) μ :=
      (((hI3' z).add ((hI2' z).const_mul 2)).add (integrable_const 1)).const_mul _
    have eqI : ∫ w, (sdyE 3 d (Xs w z) + 2 * sdyE 2 d (Xs w z) + 1) ∂μ
        = ∫ w, sdyE 3 d (Xs w z) ∂μ + 2 * ∫ w, sdyE 2 d (Xs w z) ∂μ + 1 := by
      have hA : Integrable (fun w => sdyE 3 d (Xs w z) + 2 * sdyE 2 d (Xs w z)) μ :=
        (hI3' z).add ((hI2' z).const_mul 2)
      have hB : Integrable (fun w => 2 * sdyE 2 d (Xs w z)) μ := (hI2' z).const_mul 2
      rw [integral_add hA (integrable_const 1), integral_add (hI3' z) hB, integral_const_mul]
      simp
    calc ∫ w, (C₁ * s * (sdyE 2 d (Xs w z) + 1)) ^ 2 ∂μ
        ≤ ∫ w, C₁ ^ 2 * (sdyE 3 d (Xs w z) + 2 * sdyE 2 d (Xs w z) + 1) ∂μ :=
          integral_mono hint1 hint2 (fun w => hpt w)
      _ = C₁ ^ 2 * (∫ w, sdyE 3 d (Xs w z) ∂μ + 2 * ∫ w, sdyE 2 d (Xs w z) ∂μ + 1) := by
          rw [integral_const_mul, eqI]
      _ ≤ C₁ ^ 2 * (C₂ * (1 + ℓ) + 2 * C₂ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hc3 z, hc2 z]) (sq_nonneg _)
      _ = α₂ := by rw [hα₂def]
  -- row and column integrals of the two summands
  have hint_one : ∀ w, ∫ z, (sdyE 2 d (Xs w z) + 1) ∂μ ≤ C₂ + 1 := fun w => by
    rw [integral_add (hI2 w) (integrable_const 1)]
    simp
    linarith [hr2 w]
  have hint_one' : ∀ z, ∫ w, (sdyE 2 d (Xs w z) + 1) ∂μ ≤ C₂ + 1 := fun z => by
    rw [integral_add (hI2' z) (integrable_const 1)]
    simp
    linarith [hc2 z]
  have hrow₁ : ∀ w, ∫ z, C₁ * d * sdyE 3 d (Xs w z) ∂μ ≤ b₁ := fun w => by
    rw [integral_const_mul, hb₁def]
    exact mul_le_mul_of_nonneg_left (hr3 w) (mul_nonneg hC₁ hd.le)
  have hrow₂ : ∀ w, ∫ z, C₁ * s * (sdyE 2 d (Xs w z) + 1) ∂μ ≤ b₂ := fun w => by
    rw [integral_const_mul, hb₂def]
    exact mul_le_mul_of_nonneg_left (hint_one w) (mul_nonneg hC₁ hs0.le)
  have hcol₁ : ∀ z, ∫ w, C₁ * d * sdyE 3 d (Xs w z) ∂μ ≤ b₁ := fun z => by
    rw [integral_const_mul, hb₁def]
    exact mul_le_mul_of_nonneg_left (hc3 z) (mul_nonneg hC₁ hd.le)
  have hcol₂ : ∀ z, ∫ w, C₁ * s * (sdyE 2 d (Xs w z) + 1) ∂μ ≤ b₂ := fun z => by
    rw [integral_const_mul, hb₂def]
    exact mul_le_mul_of_nonneg_left (hint_one' z) (mul_nonneg hC₁ hs0.le)
  obtain ⟨T, hT, hT4, hbd⟩ := sdf_schur_S4 (μ := μ) (R := R)
    (g₁ := fun w z => C₁ * d * sdyE 3 d (Xs w z))
    (g₂ := fun w z => C₁ * s * (sdyE 2 d (Xs w z) + 1))
    hRm hg₁m hg₂m hg₁n hg₂n hg₁b hg₂b hRg hα₁0 hα₂0 hb₁0 hb₂0 hb₁0 hb₂0 hα₁ hα₂
    hrow₁ hrow₂ hcol₁ hcol₂
  refine ⟨T, hT, hT4, ?_⟩
  -- the algebra of the constant
  have hKc : 4 * ((α₁ + α₁) / 2 * (b₁ * b₁) + (α₁ + α₂) / 2 * (b₁ * b₂)
      + (α₂ + α₁) / 2 * (b₂ * b₁) + (α₂ + α₂) / 2 * (b₂ * b₂))
      = 4 * (C₁ ^ 4 * C₂ ^ 3 * s ^ 2 * (1 + ℓ) ^ 3 + C₁ ^ 4 * C₂ ^ 2 * (C₂ + 1) * (1 + ℓ) ^ 2 * s
        + C₁ ^ 4 * C₂ * (C₂ + 1) * (1 + ℓ) * (C₂ * (1 + ℓ) + 2 * C₂ + 1) * s ^ 2 * s
        + C₁ ^ 4 * (C₂ + 1) ^ 2 * (C₂ * (1 + ℓ) + 2 * C₂ + 1) * s ^ 2) := by
    rw [hα₁def, hα₂def, hb₁def, hb₂def, ← hs2]
    field_simp
    ring
  have hKb := sdf_alg_bound hC₁ hC₂ hL1 hs0 hs1
  have hbd' : schatten4Norm T hT4 ^ 4 ≤ 4 * (8 * C₁ ^ 4 * (C₂ + 1) ^ 3 * (1 + ℓ) ^ 3 * s) := by
    rw [hKc] at hbd
    linarith [hKb]
  have hsch : 0 ≤ schatten4Norm T hT4 := schatten4Norm_nonneg T hT4
  have hK0 : 0 ≤ 32 * C₁ ^ 4 * (C₂ + 1) ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hC₁ 4)) (pow_nonneg (by linarith) 3)
  set K := 32 * C₁ ^ 4 * (C₂ + 1) ^ 3 with hK
  have hD4 : (d ^ ((1 : ℝ) / 8)) ^ 4 = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, hs_def, Real.sqrt_eq_rpow]
    norm_num
  have hC3 : (1 : ℝ) ≤ K + 1 := by linarith
  have hKC : K + 1 ≤ (K + 1) ^ 4 := le_self_pow₀ hC3 (by norm_num)
  have hL3 : (1 + ℓ) ^ 3 ≤ (1 + ℓ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have h1 : K * (1 + ℓ) ^ 3 ≤ (K + 1) ^ 4 * (1 + ℓ) ^ 4 :=
    mul_le_mul (by linarith [hKC]) hL3 (pow_nonneg hL0 3) (pow_nonneg (by linarith) 4)
  have h2 := mul_le_mul_of_nonneg_right h1 hs0.le
  have hbdK : 4 * (8 * C₁ ^ 4 * (C₂ + 1) ^ 3 * (1 + ℓ) ^ 3 * s) = K * (1 + ℓ) ^ 3 * s := by
    rw [hK]; ring
  have hrhs : ((K + 1) * d ^ ((1 : ℝ) / 8) * (1 + ℓ)) ^ 4
      = (K + 1) ^ 4 * (1 + ℓ) ^ 4 * s := by
    rw [mul_pow, mul_pow, hD4]; ring
  have hfin : schatten4Norm T hT4 ^ 4 ≤ ((K + 1) * d ^ ((1 : ℝ) / 8) * (1 + ℓ)) ^ 4 := by
    rw [hrhs]
    linarith [hbd', hbdK, h2]
  exact (pow_le_pow_iff_left₀ hsch
    (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hd.le _)) hL0) (by norm_num)).1 hfin

end RieszChaos.ProofsB
