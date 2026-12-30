module

public import RieszChaos.ProofsB.Lead.LimNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB RieszChaos.LimJ RieszChaos.LimNorm

namespace RieszChaos.LimCovA

lemma sqrt_term_le {ℓ β q : ℝ} (hℓ : 1 ≤ ℓ) (hq : 0 ≤ q) :
    Real.sqrt (|ℓ * β| + q) / ℓ ≤ Real.sqrt (|β| + q) / Real.sqrt ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hsℓ : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ0
  have habs : |ℓ * β| = ℓ * |β| := by rw [abs_mul, abs_of_pos hℓ0]
  have hin : |ℓ * β| + q ≤ ℓ * (|β| + q) := by
    rw [habs]
    nlinarith [abs_nonneg β]
  have h1 : Real.sqrt (|ℓ * β| + q) ≤ Real.sqrt ℓ * Real.sqrt (|β| + q) := by
    rw [← Real.sqrt_mul hℓ0.le]
    exact Real.sqrt_le_sqrt hin
  rw [div_le_div_iff₀ hℓ0 hsℓ]
  have hℓs : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ0.le
  have h2 := mul_le_mul_of_nonneg_right h1 hsℓ.le
  have e2 : Real.sqrt ℓ * Real.sqrt (|β| + q) * Real.sqrt ℓ = Real.sqrt (|β| + q) * ℓ := by
    calc Real.sqrt ℓ * Real.sqrt (|β| + q) * Real.sqrt ℓ
        = Real.sqrt (|β| + q) * (Real.sqrt ℓ * Real.sqrt ℓ) := by ring
      _ = Real.sqrt (|β| + q) * ℓ := by rw [hℓs]
  linarith [h2, e2]

/-- Ordered version of (2a). -/
theorem lim_covA_ord {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {t u : ℝ} (ht0 : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ limT T0 B) :
    Tendsto (fun N : ℕ =>
        (∫ p : Phase × Phase, D.ops.Pkernel N 0 t p.1 p.2 * D.ops.Pkernel N 0 u p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) / softLogScale σ N)
      atTop (𝓝 (4 * softBeta f t)) := by
  obtain ⟨C, hC0, hC⟩ := lim_norm_bound h D
  have hσ : 0 < σ := D.base.hσ0
  have hℓ := tendsto_softLogScale_atTop hσ
  have hu0 : 0 ≤ u := ht0.trans htu
  have hA1 : Tendsto (fun N : ℕ => qfun t / softLogScale σ N) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hℓ
  have hA2 : Tendsto (fun N : ℕ =>
      Real.sqrt (|softBeta f u| + qfun u) / Real.sqrt (softLogScale σ N)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_sqrt_atTop.comp hℓ)
  have hA3 : Tendsto (fun N : ℕ =>
      Real.sqrt (|softBeta f t| + qfun t) / Real.sqrt (softLogScale σ N)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_sqrt_atTop.comp hℓ)
  have hA4 : Tendsto (fun N : ℕ => t ^ 2 * u ^ 2 / softLogScale σ N) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hℓ
  have hU : Tendsto (fun N : ℕ => C * (qfun t / softLogScale σ N
      + t ^ 2 * (Real.sqrt (|softBeta f u| + qfun u) / Real.sqrt (softLogScale σ N))
      + u ^ 2 * (Real.sqrt (|softBeta f t| + qfun t) / Real.sqrt (softLogScale σ N))
      + t ^ 2 * u ^ 2 / softLogScale σ N)) atTop (𝓝 0) := by
    have := (((hA1.add (hA2.const_mul (t ^ 2))).add (hA3.const_mul (u ^ 2))).add hA4).const_mul C
    simpa using this
  have hmain : Tendsto (fun N : ℕ =>
      (∫ p : Phase × Phase, D.ops.Pkernel N 0 t p.1 p.2 * D.ops.Pkernel N 0 u p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) / softLogScale σ N
        - 4 * softBeta f t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hU
    filter_upwards [hℓ.eventually_ge_atTop 1, Filter.eventually_ge_atTop 2] with N hN1 hN2
    have hℓpos : 0 < softLogScale σ N := lt_of_lt_of_le one_pos hN1
    have hR := (hC N hN2).2.2 t u ht0 htu hu
    have hq1 := qfun_nonneg ht0
    have hq2 := qfun_nonneg hu0
    set ℓ := softLogScale σ N with hℓdef
    set X := ∫ p : Phase × Phase, D.ops.Pkernel N 0 t p.1 p.2 * D.ops.Pkernel N 0 u p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) with hXdef
    have e : X / ℓ - 4 * softBeta f t = (X - 4 * ℓ * softBeta f t) / ℓ := by
      field_simp
    rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hℓpos]
    have hdiv : |X - 4 * ℓ * softBeta f t| / ℓ
        ≤ C * (qfun t + t ^ 2 * Real.sqrt (|ℓ * softBeta f u| + qfun u)
            + u ^ 2 * Real.sqrt (|ℓ * softBeta f t| + qfun t) + t ^ 2 * u ^ 2) / ℓ :=
      div_le_div_of_nonneg_right hR hℓpos.le
    have s1 : t ^ 2 * (Real.sqrt (|ℓ * softBeta f u| + qfun u) / ℓ)
        ≤ t ^ 2 * (Real.sqrt (|softBeta f u| + qfun u) / Real.sqrt ℓ) :=
      mul_le_mul_of_nonneg_left (sqrt_term_le hN1 hq2) (sq_nonneg t)
    have s2 : u ^ 2 * (Real.sqrt (|ℓ * softBeta f t| + qfun t) / ℓ)
        ≤ u ^ 2 * (Real.sqrt (|softBeta f t| + qfun t) / Real.sqrt ℓ) :=
      mul_le_mul_of_nonneg_left (sqrt_term_le hN1 hq1) (sq_nonneg u)
    have hexp : C * (qfun t + t ^ 2 * Real.sqrt (|ℓ * softBeta f u| + qfun u)
            + u ^ 2 * Real.sqrt (|ℓ * softBeta f t| + qfun t) + t ^ 2 * u ^ 2) / ℓ
        = C * (qfun t / ℓ) + C * (t ^ 2 * (Real.sqrt (|ℓ * softBeta f u| + qfun u) / ℓ))
          + C * (u ^ 2 * (Real.sqrt (|ℓ * softBeta f t| + qfun t) / ℓ))
          + C * (t ^ 2 * u ^ 2 / ℓ) := by
      ring
    have hUexp : C * (qfun t / ℓ
        + t ^ 2 * (Real.sqrt (|softBeta f u| + qfun u) / Real.sqrt ℓ)
        + u ^ 2 * (Real.sqrt (|softBeta f t| + qfun t) / Real.sqrt ℓ)
        + t ^ 2 * u ^ 2 / ℓ)
        = C * (qfun t / ℓ) + C * (t ^ 2 * (Real.sqrt (|softBeta f u| + qfun u) / Real.sqrt ℓ))
          + C * (u ^ 2 * (Real.sqrt (|softBeta f t| + qfun t) / Real.sqrt ℓ))
          + C * (t ^ 2 * u ^ 2 / ℓ) := by
      ring
    have c1 := mul_le_mul_of_nonneg_left s1 hC0
    have c2 := mul_le_mul_of_nonneg_left s2 hC0
    rw [hUexp]
    linarith [hdiv, hexp, c1, c2]
  have := tendsto_sub_nhds_zero_iff.mp hmain
  exact this

/-- (2a): the limit of the normalised covariance `(∫ P_t P_u)/ℓ_N`. -/
theorem lim_covA {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {t u : ℝ} (ht0 : 0 ≤ t) (hu0 : 0 ≤ u) (ht : t ≤ limT T0 B) (hu : u ≤ limT T0 B) :
    Tendsto (fun N : ℕ =>
        (∫ p : Phase × Phase, D.ops.Pkernel N 0 t p.1 p.2 * D.ops.Pkernel N 0 u p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) / softLogScale σ N)
      atTop (𝓝 (4 * softBeta f (min t u))) := by
  rcases le_total t u with htu | hut
  · rw [min_eq_left htu]
    exact lim_covA_ord h D ht0 htu hu
  · rw [min_eq_right hut]
    have key := lim_covA_ord h D hu0 hut ht
    refine key.congr (fun N => ?_)
    congr 2
    funext p
    ring

end RieszChaos.LimCovA
