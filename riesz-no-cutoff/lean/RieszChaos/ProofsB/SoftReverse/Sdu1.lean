module

public import RieszChaos.ProofsB.ECM1KernelBounds
public import RieszChaos.Infra.Schatten
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Uniqueness of a continuous bounded kernel representing an operator (prefix `sdu_`)

Two continuous, uniformly bounded kernels on `Phase × Phase` that represent the same bounded operator on
`L²(μ)` for a probability measure `μ` with open positive support coincide everywhere. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

/-- The integral of `g` against the indicator of a set equals the set integral. -/
lemma sdu_integral_mul_indicator {μ : Measure Phase} (g : Phase → ℝ) {A : Set Phase}
    (hA : MeasurableSet A) :
    ∫ y, g y * A.indicator (fun _ => (1:ℝ)) y ∂μ = ∫ y in A, g y ∂μ := by
  rw [← integral_indicator hA]
  congr 1
  funext y
  by_cases hy : y ∈ A <;> simp [hy, Set.indicator]

/-- Kernel identity: equal operators with continuous bounded kernels force equal kernels. -/
theorem sdu_kernel_eq {μ : Measure Phase} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {K1 K2 : Phase → Phase → ℝ} {B : ℝ}
    (hc1 : Continuous fun p : Phase × Phase => K1 p.1 p.2)
    (hc2 : Continuous fun p : Phase × Phase => K2 p.1 p.2)
    (hb1 : ∀ z z' : Phase, |K1 z z'| ≤ B) (hb2 : ∀ z z' : Phase, |K2 z z'| ≤ B)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (h1 : RepresentsIntegralOperator K1 T) (h2 : RepresentsIntegralOperator K2 T) :
    K1 = K2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hb1 (0 : Phase) (0 : Phase))
  have sec1 : ∀ x : Phase, Continuous fun y => K1 x y := fun x =>
    hc1.comp (continuous_const.prodMk continuous_id)
  have sec2 : ∀ x : Phase, Continuous fun y => K2 x y := fun x =>
    hc2.comp (continuous_const.prodMk continuous_id)
  have hcx1 : ∀ y : Phase, Continuous fun x => K1 x y := fun y =>
    hc1.comp (continuous_id.prodMk continuous_const)
  have hcx2 : ∀ y : Phase, Continuous fun x => K2 x y := fun y =>
    hc2.comp (continuous_id.prodMk continuous_const)
  have hint1 : ∀ x : Phase, Integrable (fun y => K1 x y) μ := fun x =>
    Integrable.mono' (integrable_const B) (sec1 x).measurable.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb1 x y)
  have hint2 : ∀ x : Phase, Integrable (fun y => K2 x y) μ := fun x =>
    Integrable.mono' (integrable_const B) (sec2 x).measurable.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb2 x y)
  -- Step 1: for measurable `A`, the set integrals of the two kernels agree at every point
  have hstep1 : ∀ A : Set Phase, MeasurableSet A → ∀ x : Phase,
      ∫ y in A, K1 x y ∂μ = ∫ y in A, K2 x y ∂μ := by
    intro A hA
    have hind : ∀ y, |A.indicator (fun _ => (1:ℝ)) y| ≤ 1 := fun y => by
      unfold Set.indicator; split_ifs <;> simp
    let f : Lp ℝ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1:ℝ)
    have hf : ⇑f =ᵐ[μ] A.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    have hae : ∀ᵐ x ∂μ, (∫ y, K1 x y * A.indicator (fun _ => (1:ℝ)) y ∂μ) =
        ∫ y, K2 x y * A.indicator (fun _ => (1:ℝ)) y ∂μ := by
      filter_upwards [h1 f, h2 f] with x hx1 hx2
      have e1 : ∫ y, K1 x y * (f : Phase → ℝ) y ∂μ = ∫ y, K1 x y * A.indicator (fun _ => (1:ℝ)) y ∂μ :=
        integral_congr_ae (hf.mono fun y hy => by simp only [hy])
      have e2 : ∫ y, K2 x y * (f : Phase → ℝ) y ∂μ = ∫ y, K2 x y * A.indicator (fun _ => (1:ℝ)) y ∂μ :=
        integral_congr_ae (hf.mono fun y hy => by simp only [hy])
      rw [← e1, ← e2, ← hx1, ← hx2]
    have hmeas : Measurable (A.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hA
    have cont1 : Continuous fun x => ∫ y, K1 x y * A.indicator (fun _ => (1:ℝ)) y ∂μ :=
      continuous_of_dominated (fun x => ((sec1 x).measurable.mul hmeas).aestronglyMeasurable)
        (fun x => ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hb1 x y) (hind y) (abs_nonneg _) hB0).trans_eq (mul_one B))
        (integrable_const B) (ae_of_all _ fun y => (hcx1 y).mul continuous_const)
    have cont2 : Continuous fun x => ∫ y, K2 x y * A.indicator (fun _ => (1:ℝ)) y ∂μ :=
      continuous_of_dominated (fun x => ((sec2 x).measurable.mul hmeas).aestronglyMeasurable)
        (fun x => ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hb2 x y) (hind y) (abs_nonneg _) hB0).trans_eq (mul_one B))
        (integrable_const B) (ae_of_all _ fun y => (hcx2 y).mul continuous_const)
    have hfun := (Continuous.ae_eq_iff_eq (μ := μ) cont1 cont2).1 (by
      filter_upwards [hae] with x hx using hx)
    intro x
    have := congrFun hfun x
    simp only at this
    rw [sdu_integral_mul_indicator (K1 x) hA, sdu_integral_mul_indicator (K2 x) hA] at this
    exact this
  -- Step 2: for each `x`, the kernels agree `μ`-a.e. in `y`, hence everywhere
  have hfun : ∀ x : Phase, (fun y => K1 x y) = (fun y => K2 x y) := by
    intro x
    have hD0 : (fun y => K1 x y - K2 x y) =ᵐ[μ] 0 := by
      refine MeasureTheory.ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
        (fun s _ _ => ((hint1 x).sub (hint2 x)).integrableOn) (fun s hs _ => ?_)
      rw [integral_sub (hint1 x).integrableOn (hint2 x).integrableOn]
      exact sub_eq_zero.mpr (hstep1 s hs x)
    have hae : (fun y => K1 x y) =ᵐ[μ] (fun y => K2 x y) :=
      hD0.mono fun y hy => by
        have h0 : K1 x y - K2 x y = 0 := hy
        linarith
    exact (Continuous.ae_eq_iff_eq (μ := μ) (sec1 x) (sec2 x)).1 hae
  funext x y
  exact congrFun (hfun x) y

end RieszChaos.ProofsB
