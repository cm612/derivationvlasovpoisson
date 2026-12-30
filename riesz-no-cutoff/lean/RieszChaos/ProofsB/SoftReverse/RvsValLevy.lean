module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open Complex (I)
open scoped NNReal

namespace RieszChaos.ProofsB

/-- A deterministic shift multiplies the characteristic function by `exp (i t s)`. -/
lemma rvsVal_charFun_shift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (s t : ℝ) :
    charFun (μ.map (fun ω => X ω + s)) t = Complex.exp (↑t * ↑s * I) * charFun (μ.map X) t := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (hX.add_const s).aemeasurable (by fun_prop),
    integral_map hX.aemeasurable (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Shifting a Gaussian mean multiplies its characteristic function by `exp (i t c)`. -/
lemma rvsVal_gauss_shift (c : ℝ) (w : ℝ≥0) (t : ℝ) :
    Complex.exp (↑t * ↑c * I) * charFun (gaussianReal 0 w) t = charFun (gaussianReal c w) t := by
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Shifted weak convergence.** If the characteristic functions of `X j` converge to those of
`N(0, w)` and `s j → c`, then `∫ h (X j + s j) dμ j → ∫ h dN(c, w)` for bounded continuous `h`. -/
lemma rvsVal_weak_conv {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : (j : ℕ) → Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (X : (j : ℕ) → Ω j → ℝ) (hX : ∀ j, Measurable (X j))
    (s : ℕ → ℝ) (c : ℝ) (w : ℝ≥0) (hs : Tendsto s atTop (𝓝 c))
    (hlim : ∀ t : ℝ, Tendsto (fun j => charFun ((μ j).map (X j)) t) atTop
      (𝓝 (charFun (gaussianReal 0 w) t)))
    (h : ℝ → ℝ) (hcont : Continuous h) (C : ℝ) (hC : ∀ y, ‖h y‖ ≤ C) :
    Tendsto (fun j => ∫ ω, h (X j ω + s j) ∂(μ j)) atTop
      (𝓝 (∫ x, h x ∂(gaussianReal c w))) := by
  have hWmeas : ∀ j, Measurable (fun ω => X j ω + s j) := fun j => (hX j).add_const (s j)
  have hcharW : ∀ t : ℝ, Tendsto (fun j => charFun ((μ j).map (fun ω => X j ω + s j)) t)
      atTop (𝓝 (charFun (gaussianReal c w) t)) := by
    intro t
    have hF : Continuous fun z : ℝ => Complex.exp (↑t * ↑z * I) := by fun_prop
    have hexp : Tendsto (fun j => Complex.exp (↑t * ↑(s j) * I)) atTop
        (𝓝 (Complex.exp (↑t * ↑c * I))) :=
      (hF.tendsto c).comp hs
    have hprod := hexp.mul (hlim t)
    rw [rvsVal_gauss_shift c w t] at hprod
    refine Tendsto.congr (fun j => ?_) hprod
    rw [rvsVal_charFun_shift (μ j) (hX j) (s j) t]
  have hTID : TendstoInDistribution (fun j ω => X j ω + s j) atTop id μ (gaussianReal c w) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun j => (hWmeas j).aemeasurable)
      measurable_id.aemeasurable ?_
    intro t
    rw [Measure.map_id]
    exact hcharW t
  have hint := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun j => (hWmeas j).aemeasurable) measurable_id.aemeasurable).mp hTID
    (BoundedContinuousFunction.ofNormedAddCommGroup h hcont C hC)
  simpa using hint

end RieszChaos.ProofsB
