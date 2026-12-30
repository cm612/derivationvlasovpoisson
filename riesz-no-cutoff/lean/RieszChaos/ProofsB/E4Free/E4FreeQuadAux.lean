module

public import RieszChaos.ProofsB.E4Free.E4FreeQuadDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- The row-`L²` time modulus with the logarithmic factor absorbed into the
target `min(√Δ, Δ/√d)` factor. -/
lemma row_min_le_log_mul_min
    {Δ d : ℝ} (hΔ0 : 0 ≤ Δ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    {N : ℕ} (hN1 : 1 ≤ N)
    (hlog_le : Real.log (1 / d) ≤ Real.log (N : ℝ)) :
    min (Real.sqrt (Δ * (1 + Real.log (1 / d)))) (Δ / Real.sqrt d) ≤
      (1 + Real.log (N : ℝ)) *
        min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hlogd_nonneg : 0 ≤ Real.log (1 / d) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hd0]
    linarith
  have h1log_nonneg : 0 ≤ 1 + Real.log (1 / d) := by linarith
  have hsqrt_le_L : Real.sqrt (1 + Real.log (1 / d)) ≤ L := by
    have h1 : 1 + Real.log (1 / d) ≤ 1 + Real.log (N : ℝ) := by linarith
    have h2 : Real.sqrt (1 + Real.log (1 / d)) ≤ Real.sqrt (1 + Real.log (N : ℝ)) :=
      Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (1 + Real.log (N : ℝ)) ≤ 1 + Real.log (N : ℝ) :=
      sqrt_one_add_log_le hN1
    exact h2.trans h3
  have hR1 : min (Real.sqrt (Δ * (1 + Real.log (1 / d)))) (Δ / Real.sqrt d) ≤
      L * Real.sqrt Δ := by
    refine (min_le_left _ _).trans ?_
    rw [Real.sqrt_mul hΔ0]
    calc Real.sqrt Δ * Real.sqrt (1 + Real.log (1 / d))
        ≤ Real.sqrt Δ * L :=
          mul_le_mul_of_nonneg_left hsqrt_le_L (Real.sqrt_nonneg _)
      _ = L * Real.sqrt Δ := by ring
  have hR2 : min (Real.sqrt (Δ * (1 + Real.log (1 / d)))) (Δ / Real.sqrt d) ≤
      L * (Δ / Real.sqrt d) := by
    refine (min_le_right _ _).trans ?_
    have hx0 : 0 ≤ Δ / Real.sqrt d := div_nonneg hΔ0 (Real.sqrt_nonneg _)
    have : (1 : ℝ) * (Δ / Real.sqrt d) ≤ L * (Δ / Real.sqrt d) :=
      mul_le_mul_of_nonneg_right hL1 hx0
    simpa using this
  by_cases hAB : Real.sqrt Δ ≤ Δ / Real.sqrt d
  · rw [min_eq_left hAB]
    exact hR1
  · rw [min_eq_right (le_of_not_ge hAB)]
    exact hR2

/-- `N^{-2} ≤ N^{-1} d^{-2}` for `N ≥ 1` and `0 < d ≤ 1`. -/
lemma inv_sq_le_inv_mul_rpow_neg_two {N : ℕ} (hN : 1 ≤ N)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    (N : ℝ)⁻¹ ^ 2 ≤ (N : ℝ) ^ (-1 : ℝ) * d ^ (-2 : ℝ) := by
  have hN0 : 0 < N := by omega
  have hx0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd2ge1 : 1 ≤ d ^ (-2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0 hd1 (by norm_num)
  have hNinv1 : (N : ℝ) ^ (-1 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ hNge
  have hN2le : (N : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) := by
    have hN2eq : (N : ℝ) ^ (-2 : ℝ) =
        (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    rw [hN2eq]
    calc (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-1 : ℝ)
        ≤ (N : ℝ) ^ (-1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hNinv1 (Real.rpow_nonneg hx0.le _)
      _ = (N : ℝ) ^ (-1 : ℝ) := mul_one _
  have hstep : (N : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) * d ^ (-2 : ℝ) := by
    calc (N : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) := hN2le
      _ = (N : ℝ) ^ (-1 : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) ^ (-1 : ℝ) * d ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left hd2ge1 (Real.rpow_nonneg hx0.le _)
  have hsq : (N : ℝ)⁻¹ ^ 2 = (N : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_neg_one (N : ℝ)]
    exact rpow_neg_one_sq hx0
  rw [hsq]
  exact hstep

/-- Two-term weighted Cauchy--Schwarz. -/
lemma sq_add_le_weighted (a b K1 K2 : ℝ) (h1 : 0 < K1) (h2 : 0 < K2) :
    (a + b) ^ 2 ≤ (K1 + K2) * (K1⁻¹ * a ^ 2 + K2⁻¹ * b ^ 2) := by
  have hid : (K1 + K2) * (K1⁻¹ * a ^ 2 + K2⁻¹ * b ^ 2) - (a + b) ^ 2 =
      K1 * K2 * (K1⁻¹ * a - K2⁻¹ * b) ^ 2 := by
    field_simp
    ring
  have hnn : 0 ≤ K1 * K2 * (K1⁻¹ * a - K2⁻¹ * b) ^ 2 := by positivity
  linarith

/-- Four-term weighted Cauchy--Schwarz, with weights `K1, …, K4 > 0`. -/
lemma sq_sum_four_le_weighted (a b c d K1 K2 K3 K4 : ℝ)
    (h1 : 0 < K1) (h2 : 0 < K2) (h3 : 0 < K3) (h4 : 0 < K4) :
    (a + b + c + d) ^ 2 ≤
      (K1 + K2 + K3 + K4) *
        (K1⁻¹ * a ^ 2 + K2⁻¹ * b ^ 2 + K3⁻¹ * c ^ 2 + K4⁻¹ * d ^ 2) := by
  have h12 : 0 < K1 + K2 := by linarith
  have h34 : 0 < K3 + K4 := by linarith
  have hA := sq_add_le_weighted (a + b) (c + d) (K1 + K2) (K3 + K4) h12 h34
  have hB := sq_add_le_weighted a b K1 K2 h1 h2
  have hC := sq_add_le_weighted c d K3 K4 h3 h4
  have hB' : (K1 + K2)⁻¹ * (a + b) ^ 2 ≤ K1⁻¹ * a ^ 2 + K2⁻¹ * b ^ 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ h12]
    calc (a + b) ^ 2 ≤ (K1 + K2) * (K1⁻¹ * a ^ 2 + K2⁻¹ * b ^ 2) := hB
      _ = (K1⁻¹ * a ^ 2 + K2⁻¹ * b ^ 2) * (K1 + K2) := by ring
  have hC' : (K3 + K4)⁻¹ * (c + d) ^ 2 ≤ K3⁻¹ * c ^ 2 + K4⁻¹ * d ^ 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ h34]
    calc (c + d) ^ 2 ≤ (K3 + K4) * (K3⁻¹ * c ^ 2 + K4⁻¹ * d ^ 2) := hC
      _ = (K3⁻¹ * c ^ 2 + K4⁻¹ * d ^ 2) * (K3 + K4) := by ring
  calc (a + b + c + d) ^ 2 = ((a + b) + (c + d)) ^ 2 := by ring
    _ ≤ ((K1 + K2) + (K3 + K4)) *
          ((K1 + K2)⁻¹ * (a + b) ^ 2 + (K3 + K4)⁻¹ * (c + d) ^ 2) := hA
    _ ≤ ((K1 + K2) + (K3 + K4)) *
          (K1⁻¹ * a ^ 2 + K2⁻¹ * b ^ 2 + K3⁻¹ * c ^ 2 + K4⁻¹ * d ^ 2) := by
        apply mul_le_mul_of_nonneg_left ?_ (by linarith)
        linarith [hB', hC']
    _ = (K1 + K2 + K3 + K4) *
          (K1⁻¹ * a ^ 2 + K2⁻¹ * b ^ 2 + K3⁻¹ * c ^ 2 + K4⁻¹ * d ^ 2) := by ring

/-- Assembly of four `L²` bounds into an `AEMeasurable` pointwise bound for
their pointwise sum and the corresponding `ENNReal` lintegral estimate. -/
lemma quad_lintegral_assembly
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F f1 f2 f3 f4 : Ω → ℝ} {K1 K2 K3 K4 X : ℝ}
    (hK1 : 0 < K1) (hK2 : 0 < K2) (hK3 : 0 < K3) (hK4 : 0 < K4)
    (hF : ∀ ω, F ω = f1 ω + f2 ω + f3 ω + f4 ω)
    (hm1 : Measurable f1) (hm2 : Measurable f2)
    (hm3 : Measurable f3) (hm4 : Measurable f4)
    (hi1 : Integrable (fun ω => f1 ω ^ 2) μ)
    (hi2 : Integrable (fun ω => f2 ω ^ 2) μ)
    (hi3 : Integrable (fun ω => f3 ω ^ 2) μ)
    (hi4 : Integrable (fun ω => f4 ω ^ 2) μ)
    (hb1 : ∫ ω, f1 ω ^ 2 ∂μ ≤ (K1 * X) ^ 2)
    (hb2 : ∫ ω, f2 ω ^ 2 ∂μ ≤ (K2 * X) ^ 2)
    (hb3 : ∫ ω, f3 ω ^ 2 ∂μ ≤ (K3 * X) ^ 2)
    (hb4 : ∫ ω, f4 ω ^ 2 ∂μ ≤ (K4 * X) ^ 2) :
    AEMeasurable F μ ∧
      ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂μ ≤
        ENNReal.ofReal (((K1 + K2 + K3 + K4) * X) ^ 2) := by
  have hFm : Measurable F := by
    have hsum : Measurable (fun ω => f1 ω + f2 ω + f3 ω + f4 ω) :=
      ((hm1.add hm2).add hm3).add hm4
    rw [show F = fun ω => f1 ω + f2 ω + f3 ω + f4 ω from funext hF]
    exact hsum
  let Ksum : ℝ := K1 + K2 + K3 + K4
  have hKsum0 : 0 ≤ Ksum := by dsimp [Ksum]; linarith
  let G : Ω → ℝ := fun ω => Ksum *
    (K1⁻¹ * f1 ω ^ 2 + K2⁻¹ * f2 ω ^ 2 + K3⁻¹ * f3 ω ^ 2 + K4⁻¹ * f4 ω ^ 2)
  have hpt : ∀ ω, F ω ^ 2 ≤ G ω := by
    intro ω
    dsimp only [G, Ksum]
    rw [hF ω]
    exact sq_sum_four_le_weighted _ _ _ _ _ _ _ _ hK1 hK2 hK3 hK4
  have h1i : Integrable (fun ω => K1⁻¹ * f1 ω ^ 2) μ := hi1.const_mul K1⁻¹
  have h2i : Integrable (fun ω => K2⁻¹ * f2 ω ^ 2) μ := hi2.const_mul K2⁻¹
  have h3i : Integrable (fun ω => K3⁻¹ * f3 ω ^ 2) μ := hi3.const_mul K3⁻¹
  have h4i : Integrable (fun ω => K4⁻¹ * f4 ω ^ 2) μ := hi4.const_mul K4⁻¹
  have hGint : Integrable G μ := by
    dsimp [G]
    exact (((h1i.add h2i).add h3i).add h4i).const_mul Ksum
  have hF2int : Integrable (fun ω => F ω ^ 2) μ := by
    refine Integrable.mono' hGint (hFm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt ω
  have h12i : Integrable (fun ω => K1⁻¹ * f1 ω ^ 2 + K2⁻¹ * f2 ω ^ 2) μ := h1i.add h2i
  have h123i : Integrable
      (fun ω => K1⁻¹ * f1 ω ^ 2 + K2⁻¹ * f2 ω ^ 2 + K3⁻¹ * f3 ω ^ 2) μ := h12i.add h3i
  have s12 : ∫ ω, (K1⁻¹ * f1 ω ^ 2 + K2⁻¹ * f2 ω ^ 2) ∂μ =
      K1⁻¹ * ∫ ω, f1 ω ^ 2 ∂μ + K2⁻¹ * ∫ ω, f2 ω ^ 2 ∂μ := by
    have h := integral_add h1i h2i
    simpa only [integral_const_mul] using h
  have s123 : ∫ ω, (K1⁻¹ * f1 ω ^ 2 + K2⁻¹ * f2 ω ^ 2 + K3⁻¹ * f3 ω ^ 2) ∂μ =
      K1⁻¹ * ∫ ω, f1 ω ^ 2 ∂μ + K2⁻¹ * ∫ ω, f2 ω ^ 2 ∂μ +
        K3⁻¹ * ∫ ω, f3 ω ^ 2 ∂μ := by
    have h := integral_add h12i h3i
    have h' : ∫ ω, (K1⁻¹ * f1 ω ^ 2 + K2⁻¹ * f2 ω ^ 2 + K3⁻¹ * f3 ω ^ 2) ∂μ =
        ∫ ω, (fun ω => K1⁻¹ * f1 ω ^ 2 + K2⁻¹ * f2 ω ^ 2) ω +
          (fun ω => K3⁻¹ * f3 ω ^ 2) ω ∂μ := rfl
    rw [h', h]
    simp only [integral_const_mul, s12]
  have s1234 : ∫ ω, (K1⁻¹ * f1 ω ^ 2 + K2⁻¹ * f2 ω ^ 2 + K3⁻¹ * f3 ω ^ 2 +
        K4⁻¹ * f4 ω ^ 2) ∂μ =
      (K1⁻¹ * ∫ ω, f1 ω ^ 2 ∂μ + K2⁻¹ * ∫ ω, f2 ω ^ 2 ∂μ +
        K3⁻¹ * ∫ ω, f3 ω ^ 2 ∂μ) + K4⁻¹ * ∫ ω, f4 ω ^ 2 ∂μ := by
    have h := integral_add h123i h4i
    have h' : ∫ ω, (K1⁻¹ * f1 ω ^ 2 + K2⁻¹ * f2 ω ^ 2 + K3⁻¹ * f3 ω ^ 2 +
          K4⁻¹ * f4 ω ^ 2) ∂μ =
        ∫ ω, (fun ω => K1⁻¹ * f1 ω ^ 2 + K2⁻¹ * f2 ω ^ 2 + K3⁻¹ * f3 ω ^ 2) ω +
          (fun ω => K4⁻¹ * f4 ω ^ 2) ω ∂μ := rfl
    rw [h', h]
    simp only [integral_const_mul, s123]
  have hGval : ∫ ω, G ω ∂μ = Ksum *
      (K1⁻¹ * ∫ ω, f1 ω ^ 2 ∂μ + K2⁻¹ * ∫ ω, f2 ω ^ 2 ∂μ +
        K3⁻¹ * ∫ ω, f3 ω ^ 2 ∂μ + K4⁻¹ * ∫ ω, f4 ω ^ 2 ∂μ) := by
    dsimp [G]
    rw [integral_const_mul]
    congr 1
  have hsum_bound : K1⁻¹ * ∫ ω, f1 ω ^ 2 ∂μ + K2⁻¹ * ∫ ω, f2 ω ^ 2 ∂μ +
      K3⁻¹ * ∫ ω, f3 ω ^ 2 ∂μ + K4⁻¹ * ∫ ω, f4 ω ^ 2 ∂μ ≤ Ksum * X ^ 2 := by
    have s1 : K1⁻¹ * ∫ ω, f1 ω ^ 2 ∂μ ≤ K1⁻¹ * (K1 * X) ^ 2 :=
      mul_le_mul_of_nonneg_left hb1 (inv_nonneg.mpr hK1.le)
    have s2 : K2⁻¹ * ∫ ω, f2 ω ^ 2 ∂μ ≤ K2⁻¹ * (K2 * X) ^ 2 :=
      mul_le_mul_of_nonneg_left hb2 (inv_nonneg.mpr hK2.le)
    have s3 : K3⁻¹ * ∫ ω, f3 ω ^ 2 ∂μ ≤ K3⁻¹ * (K3 * X) ^ 2 :=
      mul_le_mul_of_nonneg_left hb3 (inv_nonneg.mpr hK3.le)
    have s4 : K4⁻¹ * ∫ ω, f4 ω ^ 2 ∂μ ≤ K4⁻¹ * (K4 * X) ^ 2 :=
      mul_le_mul_of_nonneg_left hb4 (inv_nonneg.mpr hK4.le)
    have hEq : K1⁻¹ * (K1 * X) ^ 2 + K2⁻¹ * (K2 * X) ^ 2 +
        K3⁻¹ * (K3 * X) ^ 2 + K4⁻¹ * (K4 * X) ^ 2 = Ksum * X ^ 2 := by
      have h1 : K1⁻¹ * (K1 * X) ^ 2 = K1 * X ^ 2 := by
        field_simp
      have h2 : K2⁻¹ * (K2 * X) ^ 2 = K2 * X ^ 2 := by
        field_simp
      have h3 : K3⁻¹ * (K3 * X) ^ 2 = K3 * X ^ 2 := by
        field_simp
      have h4 : K4⁻¹ * (K4 * X) ^ 2 = K4 * X ^ 2 := by
        field_simp
      rw [h1, h2, h3, h4]
      dsimp [Ksum]
      ring
    linarith
  have hint_le : ∫ ω, F ω ^ 2 ∂μ ≤ (Ksum * X) ^ 2 := by
    have hmono : ∫ ω, F ω ^ 2 ∂μ ≤ ∫ ω, G ω ∂μ :=
      integral_mono hF2int hGint hpt
    calc ∫ ω, F ω ^ 2 ∂μ ≤ ∫ ω, G ω ∂μ := hmono
      _ = Ksum * (K1⁻¹ * ∫ ω, f1 ω ^ 2 ∂μ + K2⁻¹ * ∫ ω, f2 ω ^ 2 ∂μ +
            K3⁻¹ * ∫ ω, f3 ω ^ 2 ∂μ + K4⁻¹ * ∫ ω, f4 ω ^ 2 ∂μ) := hGval
      _ ≤ Ksum * (Ksum * X ^ 2) := mul_le_mul_of_nonneg_left hsum_bound hKsum0
      _ = (Ksum * X) ^ 2 := by ring
  refine ⟨hFm.aemeasurable, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hF2int
    (Filter.Eventually.of_forall fun ω => sq_nonneg (F ω))]
  exact ENNReal.ofReal_le_ofReal hint_le

end RieszChaos.ProofsB.E4Inc
