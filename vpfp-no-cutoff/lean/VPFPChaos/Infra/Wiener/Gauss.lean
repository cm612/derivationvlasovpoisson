module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Gaussian fourth moments, tails and Borel-Cantelli

For a centred Gaussian law `gaussianReal 0 v` the fourth moment is `v^2` times the fourth moment
of the standard Gaussian (`gaussFourth`, a finite constant). This gives the tail bound
`P(|X| ≥ c) ≤ gaussFourth v^2 / c^4`, which is summable along the dyadic increments when
multiplied by the number of increments. The Borel-Cantelli lemma below turns summable event
bounds into eventual statements almost surely.
-/

@[expose] public section

namespace VPFPChaos.Wiener

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The fourth moment of the standard Gaussian law (a finite constant). -/
noncomputable def gaussFourth : ℝ := ∫ z, z ^ 4 ∂(gaussianReal 0 1)

/-- The centred Gaussian law of variance `v` is a rescaled standard Gaussian. -/
lemma gaussianReal_zero_eq_map (v : ℝ≥0) :
    gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt v * z) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    simp

/-- Integrability of the fourth power under a centred Gaussian law. -/
lemma integrable_pow_four_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
  have h1 : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by simp)
  have h2 : Integrable (fun x : ℝ => ‖x‖ ^ 4) (gaussianReal 0 1) :=
    h1.integrable_norm_pow' (p := 4)
  have h3 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs]
    exact Even.pow_abs (by decide) x
  rw [gaussianReal_zero_eq_map v]
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have h4 : (fun x : ℝ => (Real.sqrt v * x) ^ 4) = fun x => Real.sqrt v ^ 4 * x ^ 4 := by
    funext x; ring
  change Integrable ((fun x : ℝ => x ^ 4) ∘ (fun z : ℝ => Real.sqrt v * z)) (gaussianReal 0 1)
  simp only [Function.comp_def]
  rw [h4]
  exact h3.const_mul _

/-- The fourth moment of `gaussianReal 0 v` is `v^2 * gaussFourth`. -/
lemma integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂(gaussianReal 0 v) = (v : ℝ) ^ 2 * gaussFourth := by
  rw [gaussianReal_zero_eq_map v, integral_map (by fun_prop) (by fun_prop)]
  have h4 : Real.sqrt v ^ 4 = (v : ℝ) ^ 2 := by
    calc Real.sqrt v ^ 4 = (Real.sqrt v ^ 2) ^ 2 := by ring
      _ = (v : ℝ) ^ 2 := by rw [Real.sq_sqrt (NNReal.coe_nonneg v)]
  simp only [mul_pow]
  rw [integral_const_mul, h4, gaussFourth]

/-- Tail bound for a centred Gaussian variable: `P(c ≤ |X|) ≤ gaussFourth v^2 / c^4`. -/
lemma measureReal_abs_ge_le_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ |X ω|} ≤ (v : ℝ) ^ 2 * gaussFourth / c ^ 4 := by
  have hint : Integrable (fun ω => X ω ^ 4) P := by
    exact hX.integrable_comp (integrable_pow_four_gaussianReal v)
  have hI : ∫ ω, X ω ^ 4 ∂P = (v : ℝ) ^ 2 * gaussFourth := by
    rw [← integral_pow_four_gaussianReal v]
    exact hX.integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => X ω ^ 4)
    (Filter.Eventually.of_forall fun ω => by positivity) hint (c ^ 4)
  have hsub : P.real {ω | c ≤ |X ω|} ≤ P.real {ω | c ^ 4 ≤ X ω ^ 4} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    have hω' : c ≤ |X ω| := hω
    show c ^ 4 ≤ X ω ^ 4
    have h4 : X ω ^ 4 = |X ω| ^ 4 := (Even.pow_abs (by decide) (X ω)).symm
    rw [h4]
    exact pow_le_pow_left₀ hc.le hω' 4
  rw [hI] at hmk
  have hpos : (0 : ℝ) < c ^ 4 := by positivity
  have key : c ^ 4 * P.real {ω | c ≤ |X ω|} ≤ (v : ℝ) ^ 2 * gaussFourth := by
    calc c ^ 4 * P.real {ω | c ≤ |X ω|} ≤ c ^ 4 * P.real {ω | c ^ 4 ≤ X ω ^ 4} :=
          mul_le_mul_of_nonneg_left hsub hpos.le
      _ ≤ (v : ℝ) ^ 2 * gaussFourth := hmk
  rw [le_div_iff₀ hpos, mul_comm]
  exact key

/-- Borel-Cantelli: if the event probabilities are summable then almost surely the events
eventually fail. -/
lemma ae_eventually_notMem_of_summable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (A : ℕ → Set Ω) (b : ℕ → ℝ) (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    (hA : ∀ n, P (A n) ≤ ENNReal.ofReal (b n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' i, b i)) ENNReal.ofReal_ne_top
  calc ∑' i, P (A i) ≤ ∑' i, ENNReal.ofReal (b i) := tsum_le_tsum hA
    _ = ENNReal.ofReal (∑' i, b i) := (ENNReal.ofReal_tsum_of_nonneg hb0 hb).symm

end VPFPChaos.Wiener
