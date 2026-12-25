module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import RieszChaos.ProofsB.ReplacementEngine
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Integral

/-!
# Product-measure moments and replacement estimates for empirical sums

Finite-dimensional Hilbert-space tools used in the path-loss proof:
integrability and moment bounds for sums of independent centred vectors in
`EuclideanSpace ℝ (Fin l)`, and a one-coordinate replacement bound built from
a pointwise quadratic Taylor remainder estimate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal

namespace RieszChaos.PathLossMixture

noncomputable section

variable {l : ℕ}
section OneStep

variable {μ ν ρ : Measure (Euc l)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure ρ]

lemma integrable_of_abs_le_v3 {α : Type*} [MeasurableSpace α] {m : Measure α}
    [IsFiniteMeasure m] {g : α → ℝ} (hg : AEStronglyMeasurable g m) (C : ℝ)
    (hC : ∀ x, |g x| ≤ C) : Integrable g m := by
  refine Integrable.mono' (integrable_const C) hg ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using hC x

lemma integral_norm_pow_three_le_v3 (m : Measure (Euc l)) [IsProbabilityMeasure m]
    (h4 : Integrable (fun x : Euc l => ‖x‖ ^ 4) m) :
    (∫ x, ‖x‖ ^ 3 ∂m) ≤ 1 + ∫ x, ‖x‖ ^ 4 ∂m := by
  have h3 : Integrable (fun x : Euc l => ‖x‖ ^ 3) m :=
    integrable_norm_pow_le 3 4 (by norm_num) h4
  have h1 : Integrable (fun _ : Euc l => (1 : ℝ)) m := integrable_const 1
  have hle : (fun x : Euc l => ‖x‖ ^ 3) ≤ fun x => 1 + ‖x‖ ^ 4 := by
    intro x
    have hnn := norm_nonneg x
    by_cases hx : ‖x‖ ≤ 1
    · have : ‖x‖ ^ 3 ≤ 1 := pow_le_one₀ hnn hx
      nlinarith [pow_nonneg hnn 4]
    · push_neg at hx
      have : ‖x‖ ^ 3 ≤ ‖x‖ ^ 4 := pow_le_pow_right₀ hx.le (by norm_num)
      nlinarith [pow_nonneg hnn 4]
  calc (∫ x, ‖x‖ ^ 3 ∂m) ≤ ∫ x, (1 + ‖x‖ ^ 4) ∂m := integral_mono h3 (h1.add h4) hle
    _ = 1 + ∫ x, ‖x‖ ^ 4 ∂m := by rw [integral_add h1 h4, integral_const, probReal_univ,
        one_smul]

lemma integral_norm_le_v3 (m : Measure (Euc l)) [IsProbabilityMeasure m]
    (h4 : Integrable (fun x : Euc l => ‖x‖ ^ 4) m) :
    (∫ x, ‖x‖ ∂m) ≤ 1 + ∫ x, ‖x‖ ^ 4 ∂m := by
  have h1n : Integrable (fun x : Euc l => ‖x‖) m := by
    simpa using integrable_norm_pow_le 1 4 (by norm_num) h4
  have h1 : Integrable (fun _ : Euc l => (1 : ℝ)) m := integrable_const 1
  have hle : (fun x : Euc l => ‖x‖) ≤ fun x => 1 + ‖x‖ ^ 4 := by
    intro x
    have hnn := norm_nonneg x
    by_cases hx : ‖x‖ ≤ 1
    · nlinarith [pow_nonneg hnn 4]
    · push_neg at hx
      have : ‖x‖ ≤ ‖x‖ ^ 4 := by
        calc ‖x‖ = ‖x‖ * 1 := (mul_one _).symm
          _ ≤ ‖x‖ * ‖x‖ ^ 3 := by
              gcongr
              calc 1 ≤ ‖x‖ := hx.le
                _ ≤ ‖x‖ ^ 3 := by
                  nlinarith [pow_nonneg hnn 2, pow_nonneg hnn 3, hx]
          _ = ‖x‖ ^ 4 := by ring
      nlinarith [pow_nonneg hnn 4]
  calc (∫ x, ‖x‖ ∂m) ≤ ∫ x, (1 + ‖x‖ ^ 4) ∂m := integral_mono h1n (h1.add h4) hle
    _ = 1 + ∫ x, ‖x‖ ^ 4 ∂m := by rw [integral_add h1 h4, integral_const, probReal_univ,
        one_smul]

lemma integral_norm_pow_five_le_v3 (m : Measure (Euc l)) [IsProbabilityMeasure m]
    (h6 : Integrable (fun x : Euc l => ‖x‖ ^ 6) m) :
    (∫ x, ‖x‖ ^ 5 ∂m) ≤ 1 + ∫ x, ‖x‖ ^ 6 ∂m := by
  have h5 : Integrable (fun x : Euc l => ‖x‖ ^ 5) m :=
    integrable_norm_pow_le 5 6 (by norm_num) h6
  have h1 : Integrable (fun _ : Euc l => (1 : ℝ)) m := integrable_const 1
  have hle : (fun x : Euc l => ‖x‖ ^ 5) ≤ fun x => 1 + ‖x‖ ^ 6 := by
    intro x
    have hnn := norm_nonneg x
    by_cases hx : ‖x‖ ≤ 1
    · have : ‖x‖ ^ 5 ≤ 1 := pow_le_one₀ hnn hx
      nlinarith [pow_nonneg hnn 6]
    · push_neg at hx
      have : ‖x‖ ^ 5 ≤ ‖x‖ ^ 6 := pow_le_pow_right₀ hx.le (by norm_num)
      nlinarith [pow_nonneg hnn 6]
  calc (∫ x, ‖x‖ ^ 5 ∂m) ≤ ∫ x, (1 + ‖x‖ ^ 6) ∂m := integral_mono h5 (h1.add h6) hle
    _ = 1 + ∫ x, ‖x‖ ^ 6 ∂m := by rw [integral_add h1 h6, integral_const, probReal_univ,
        one_smul]



lemma cubic_add_bound_v3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have h : 0 ≤ (a - b) ^ 2 * (a + b) := by positivity
  nlinarith [h]

lemma taylor_envelope_abs_v3 {f : Euc l → ℝ} {ℓ q : Euc l → Euc l → ℝ} {s C1 C2 : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) {A z : Euc l}
    (hTaylor : |f (A + s • z) - f A - s * ℓ A z - s ^ 2 * q A z| ≤
      C1 * (‖A‖ + ‖s • z‖) ^ 3 * ‖s • z‖ ^ 3 +
        C2 * (‖A‖ + ‖s • z‖) * ‖s • z‖ ^ 3) :
    |f (A + s • z) - f A - s * ℓ A z - s ^ 2 * q A z| ≤
      C1 * (4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) +
        C2 * (‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4) := by
  have hb : 0 ≤ ‖s • z‖ := norm_nonneg _
  have hc := cubic_add_bound_v3 (norm_nonneg (A : Euc l)) hb
  have h1 : (‖A‖ + ‖s • z‖) ^ 3 * ‖s • z‖ ^ 3 ≤
      4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6 := by
    nlinarith [hc, pow_nonneg hb 3]
  have h2 : (‖A‖ + ‖s • z‖) * ‖s • z‖ ^ 3 =
      ‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4 := by ring
  have h1C : C1 * ((‖A‖ + ‖s • z‖) ^ 3 * ‖s • z‖ ^ 3) ≤
      C1 * (4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) :=
    mul_le_mul_of_nonneg_left h1 hC1
  have h2C : C2 * ((‖A‖ + ‖s • z‖) * ‖s • z‖ ^ 3) =
      C2 * (‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4) := by rw [h2]
  nlinarith [hTaylor, h1C, h2C]

lemma taylor_envelope_neg_v3 {f : Euc l → ℝ} {ℓ q : Euc l → Euc l → ℝ} {s C1 C2 : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) {A z : Euc l}
    (hTaylor : |f (A + s • z) - f A - s * ℓ A z - s ^ 2 * q A z| ≤
      C1 * (‖A‖ + ‖s • z‖) ^ 3 * ‖s • z‖ ^ 3 +
        C2 * (‖A‖ + ‖s • z‖) * ‖s • z‖ ^ 3) :
    -(f (A + s • z) - f A - s * ℓ A z - s ^ 2 * q A z) ≤
      C1 * (4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) +
        C2 * (‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4) := by
  have h := taylor_envelope_abs_v3 hC1 hC2 hTaylor
  exact (neg_le_abs _).trans h

lemma integral_norm_smul_pow_v3 (m : Measure (Euc l)) {s : ℝ} (hs : 0 ≤ s) (k : ℕ)
    (h : Euc l → Euc l := fun z => z) :
    ∫ z : Euc l, ‖s • z‖ ^ k ∂m = s ^ k * ∫ z : Euc l, ‖z‖ ^ k ∂m := by
  have hpoint : ∀ z : Euc l, ‖s • z‖ ^ k = s ^ k * ‖z‖ ^ k := by
    intro z
    rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
  simp_rw [hpoint]
  exact integral_const_mul (s ^ k) (fun z : Euc l => ‖z‖ ^ k)

/-- Iterated integral of a product of one-variable functions. -/
lemma integral_iterated_mul_v3 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {mα : Measure α} {mβ : Measure β} (g : α → ℝ) (h : β → ℝ) :
    ∫ a, ∫ b, g a * h b ∂mβ ∂mα =
      (∫ a, g a ∂mα) * (∫ b, h b ∂mβ) := by
  have hinner : ∀ a : α, (∫ b, g a * h b ∂mβ) = g a * ∫ b, h b ∂mβ := by
    intro a
    exact integral_const_mul (g a) h
  simp_rw [hinner]
  exact integral_mul_const (∫ b, h b ∂mβ) g

/-- One-coordinate replacement estimate.  If `μ` and `ν` have the same integrals
against the linear and quadratic Taylor coefficients `ℓ A` and `q A`, then the
expectations of `f(A + s z)` differ by at most the integrated Taylor remainder
bound. -/
lemma one_step_replacement_v3
    {μ ν ρ : Measure (Euc l)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    {f : Euc l → ℝ} (hf_cont : Continuous f) (hf_bdd : ∀ x, |f x| ≤ 1)
    {ℓ q : Euc l → Euc l → ℝ}
    (hℓ : ∀ A, (∫ z, ℓ A z ∂μ) = ∫ z, ℓ A z ∂ν)
    (hq : ∀ A, (∫ z, q A z ∂μ) = ∫ z, q A z ∂ν)
    (hintℓμ : ∀ A, Integrable (fun z => ℓ A z) μ)
    (hintℓν : ∀ A, Integrable (fun z => ℓ A z) ν)
    (hintqμ : ∀ A, Integrable (fun z => q A z) μ)
    (hintqν : ∀ A, Integrable (fun z => q A z) ν)
    {s C1 C2 : ℝ} (hs : 0 ≤ s) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hTaylor : ∀ A z : Euc l,
      |f (A + s • z) - f A - s * ℓ A z - s ^ 2 * q A z| ≤
        C1 * (‖A‖ + ‖s • z‖) ^ 3 * ‖s • z‖ ^ 3 +
          C2 * (‖A‖ + ‖s • z‖) * ‖s • z‖ ^ 3)
    (hintμ4 : Integrable (fun z : Euc l => ‖z‖ ^ 4) μ)
    (hintμ6 : Integrable (fun z : Euc l => ‖z‖ ^ 6) μ)
    (hintν4 : Integrable (fun z : Euc l => ‖z‖ ^ 4) ν)
    (hintν6 : Integrable (fun z : Euc l => ‖z‖ ^ 6) ν)
    (hintρ4 : Integrable (fun A : Euc l => ‖A‖ ^ 4) ρ) :
    |∫ A, ∫ z, f (A + s • z) ∂μ ∂ρ - ∫ A, ∫ z, f (A + s • z) ∂ν ∂ρ| ≤
      C1 * (4 * ((∫ A, ‖A‖ ^ 3 ∂ρ) *
              ((∫ z, ‖z‖ ^ 3 ∂μ) * s ^ 3)) +
            4 * ((∫ z, ‖z‖ ^ 6 ∂μ) * s ^ 6)) +
        C2 * ((∫ A, ‖A‖ ∂ρ) * ((∫ z, ‖z‖ ^ 3 ∂μ) * s ^ 3) +
          (∫ z, ‖z‖ ^ 4 ∂μ) * s ^ 4) +
        (C1 * (4 * ((∫ A, ‖A‖ ^ 3 ∂ρ) *
              ((∫ z, ‖z‖ ^ 3 ∂ν) * s ^ 3)) +
            4 * ((∫ z, ‖z‖ ^ 6 ∂ν) * s ^ 6)) +
        C2 * ((∫ A, ‖A‖ ∂ρ) * ((∫ z, ‖z‖ ^ 3 ∂ν) * s ^ 3) +
          (∫ z, ‖z‖ ^ 4 ∂ν) * s ^ 4)) := by
  classical
  -- basic moment integrability
  have hintμ3 : Integrable (fun z : Euc l => ‖z‖ ^ 3) μ :=
    integrable_norm_pow_le 3 4 (by norm_num) hintμ4
  have hintμ1 : Integrable (fun z : Euc l => ‖z‖) μ := by
    simpa using integrable_norm_pow_le 1 4 (by norm_num) hintμ4
  have hintμ5 : Integrable (fun z : Euc l => ‖z‖ ^ 5) μ :=
    integrable_norm_pow_le 5 6 (by norm_num) hintμ6
  have hintν3 : Integrable (fun z : Euc l => ‖z‖ ^ 3) ν :=
    integrable_norm_pow_le 3 4 (by norm_num) hintν4
  have hintν1 : Integrable (fun z : Euc l => ‖z‖) ν := by
    simpa using integrable_norm_pow_le 1 4 (by norm_num) hintν4
  have hintν5 : Integrable (fun z : Euc l => ‖z‖ ^ 5) ν :=
    integrable_norm_pow_le 5 6 (by norm_num) hintν6
  have hintρ3 : Integrable (fun A : Euc l => ‖A‖ ^ 3) ρ :=
    integrable_norm_pow_le 3 4 (by norm_num) hintρ4
  have hintρ1 : Integrable (fun A : Euc l => ‖A‖) ρ := by
    simpa using integrable_norm_pow_le 1 4 (by norm_num) hintρ4
  -- the two envelope functions
  let Fμ : Euc l → ℝ := fun A => ∫ z, f (A + s • z) ∂μ
  let Fν : Euc l → ℝ := fun A => ∫ z, f (A + s • z) ∂ν
  -- measurability of Fμ and Fν
  have hfμ_fun_cont : Continuous (fun p : Euc l × Euc l => f (p.1 + s • p.2)) := by
    fun_prop
  have hFμ_aesm : AEStronglyMeasurable Fμ ρ := by
    have hsm : StronglyMeasurable (Function.uncurry
        (fun (A z : Euc l) => f (A + s • z))) := by
      have hcont : Continuous (Function.uncurry
          (fun (A z : Euc l) => f (A + s • z))) := by fun_prop
      exact hcont.stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_right (ν := μ) hsm).aestronglyMeasurable
  have hFν_aesm : AEStronglyMeasurable Fν ρ := by
    have hsm : StronglyMeasurable (Function.uncurry
        (fun (A z : Euc l) => f (A + s • z))) := by
      have hcont : Continuous (Function.uncurry
          (fun (A z : Euc l) => f (A + s • z))) := by fun_prop
      exact hcont.stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_right (ν := ν) hsm).aestronglyMeasurable
  have hFμ_bdd : ∀ A, |Fμ A| ≤ 1 := by
    intro A
    have hcontz : Continuous (fun z : Euc l => f (A + s • z)) := by fun_prop
    have hintz : Integrable (fun z : Euc l => f (A + s • z)) μ :=
      integrable_of_abs_le_v3 hcontz.aestronglyMeasurable 1 (fun z => hf_bdd _)
    calc |Fμ A| = |∫ z, f (A + s • z) ∂μ| := rfl
      _ ≤ ∫ z, |f (A + s • z)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _z : Euc l, (1 : ℝ) ∂μ := by
            refine integral_mono hintz.abs (integrable_const 1) ?_
            intro z
            exact hf_bdd _
      _ = 1 := by simp
  have hFν_bdd : ∀ A, |Fν A| ≤ 1 := by
    intro A
    have hcontz : Continuous (fun z : Euc l => f (A + s • z)) := by fun_prop
    have hintz : Integrable (fun z : Euc l => f (A + s • z)) ν :=
      integrable_of_abs_le_v3 hcontz.aestronglyMeasurable 1 (fun z => hf_bdd _)
    calc |Fν A| = |∫ z, f (A + s • z) ∂ν| := rfl
      _ ≤ ∫ z, |f (A + s • z)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _z : Euc l, (1 : ℝ) ∂ν := by
            refine integral_mono hintz.abs (integrable_const 1) ?_
            intro z
            exact hf_bdd _
      _ = 1 := by simp
  have hFμ_int : Integrable Fμ ρ :=
    integrable_of_abs_le_v3 hFμ_aesm 1 hFμ_bdd
  have hFν_int : Integrable Fν ρ :=
    integrable_of_abs_le_v3 hFν_aesm 1 hFν_bdd
  -- pointwise difference bound
  let R : Euc l → Euc l → ℝ := fun A z =>
    f (A + s • z) - f A - s * ℓ A z - s ^ 2 * q A z
  let Bμ : Euc l → ℝ := fun A =>
    C1 * (4 * (‖A‖ ^ 3 * ((∫ z, ‖z‖ ^ 3 ∂μ) * s ^ 3)) +
      4 * ((∫ z, ‖z‖ ^ 6 ∂μ) * s ^ 6)) +
    C2 * (‖A‖ * ((∫ z, ‖z‖ ^ 3 ∂μ) * s ^ 3) +
      (∫ z, ‖z‖ ^ 4 ∂μ) * s ^ 4)
  let Bν : Euc l → ℝ := fun A =>
    C1 * (4 * (‖A‖ ^ 3 * ((∫ z, ‖z‖ ^ 3 ∂ν) * s ^ 3)) +
      4 * ((∫ z, ‖z‖ ^ 6 ∂ν) * s ^ 6)) +
    C2 * (‖A‖ * ((∫ z, ‖z‖ ^ 3 ∂ν) * s ^ 3) +
      (∫ z, ‖z‖ ^ 4 ∂ν) * s ^ 4)
  have hR_int : ∀ A, Integrable (R A) μ ∧ Integrable (R A) ν := by
    intro A
    constructor
    · have hfz : Integrable (fun z : Euc l => f (A + s • z)) μ := by
        have hcontz : Continuous (fun z : Euc l => f (A + s • z)) := by fun_prop
        exact integrable_of_abs_le_v3 hcontz.aestronglyMeasurable 1 (fun z => hf_bdd _)
      have hconst : Integrable (fun _z : Euc l => f A) μ := integrable_const _
      have hℓ : Integrable (fun z => s * ℓ A z) μ := (hintℓμ A).const_mul s
      have hq : Integrable (fun z => s ^ 2 * q A z) μ := (hintqμ A).const_mul (s ^ 2)
      have hsub : Integrable (fun z : Euc l =>
          f (A + s • z) - f A - s * ℓ A z - s ^ 2 * q A z) μ :=
        ((hfz.sub hconst).sub hℓ).sub hq
      simpa [R] using hsub
    · have hfz : Integrable (fun z : Euc l => f (A + s • z)) ν := by
        have hcontz : Continuous (fun z : Euc l => f (A + s • z)) := by fun_prop
        exact integrable_of_abs_le_v3 hcontz.aestronglyMeasurable 1 (fun z => hf_bdd _)
      have hconst : Integrable (fun _z : Euc l => f A) ν := integrable_const _
      have hℓ : Integrable (fun z => s * ℓ A z) ν := (hintℓν A).const_mul s
      have hq : Integrable (fun z => s ^ 2 * q A z) ν := (hintqν A).const_mul (s ^ 2)
      have hsub : Integrable (fun z : Euc l =>
          f (A + s • z) - f A - s * ℓ A z - s ^ 2 * q A z) ν :=
        ((hfz.sub hconst).sub hℓ).sub hq
      simpa [R] using hsub
  have hB_int : ∀ (m : Measure (Euc l)) [IsProbabilityMeasure m]
      (h4 : Integrable (fun z : Euc l => ‖z‖ ^ 4) m)
      (h6 : Integrable (fun z : Euc l => ‖z‖ ^ 6) m)
      (A : Euc l),
      Integrable (fun z : Euc l =>
        C1 * (4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) +
          C2 * (‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4)) m := by
    intro m hm h4 h6 A
    have h3 : Integrable (fun z : Euc l => ‖z‖ ^ 3) m :=
      integrable_norm_pow_le 3 4 (by norm_num) h4
    have h5 : Integrable (fun z : Euc l => ‖z‖ ^ 5) m :=
      integrable_norm_pow_le 5 6 (by norm_num) h6
    have hsmul3 : Integrable (fun z : Euc l => ‖s • z‖ ^ 3) m := by
      have heq : (fun z : Euc l => ‖s • z‖ ^ 3) = fun z => s ^ 3 * ‖z‖ ^ 3 := by
        funext z; rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
      rw [heq]
      exact h3.const_mul _
    have hsmul4 : Integrable (fun z : Euc l => ‖s • z‖ ^ 4) m := by
      have heq : (fun z : Euc l => ‖s • z‖ ^ 4) = fun z => s ^ 4 * ‖z‖ ^ 4 := by
        funext z; rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
      rw [heq]
      exact h4.const_mul _
    have hsmul5 : Integrable (fun z : Euc l => ‖s • z‖ ^ 5) m := by
      have heq : (fun z : Euc l => ‖s • z‖ ^ 5) = fun z => s ^ 5 * ‖z‖ ^ 5 := by
        funext z; rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
      rw [heq]
      exact h5.const_mul _
    have hsmul6 : Integrable (fun z : Euc l => ‖s • z‖ ^ 6) m := by
      have heq : (fun z : Euc l => ‖s • z‖ ^ 6) = fun z => s ^ 6 * ‖z‖ ^ 6 := by
        funext z; rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
      rw [heq]
      exact h6.const_mul _
    have hterm1 : Integrable (fun z : Euc l => 4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3)) m :=
      (hsmul3.const_mul (‖A‖ ^ 3)).const_mul 4
    have hterm2 : Integrable (fun z : Euc l => 4 * ‖s • z‖ ^ 6) m :=
      hsmul6.const_mul 4
    have hterm3 : Integrable (fun z : Euc l => ‖A‖ * ‖s • z‖ ^ 3) m :=
      hsmul3.const_mul ‖A‖
    have hterm4 : Integrable (fun z : Euc l => ‖s • z‖ ^ 4) m := hsmul4
    exact (hterm1.add hterm2).const_mul C1 |>.add ((hterm3.add hterm4).const_mul C2)
  -- Taylor envelope integral computation
  have hBformula : ∀ (m : Measure (Euc l)) [IsProbabilityMeasure m]
      (h4 : Integrable (fun z : Euc l => ‖z‖ ^ 4) m)
      (h6 : Integrable (fun z : Euc l => ‖z‖ ^ 6) m) (A : Euc l),
      (∫ z : Euc l,
        C1 * (4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) +
          C2 * (‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4) ∂m) =
        C1 * (4 * (‖A‖ ^ 3 * ((∫ z, ‖z‖ ^ 3 ∂m) * s ^ 3)) +
          4 * ((∫ z, ‖z‖ ^ 6 ∂m) * s ^ 6)) +
        C2 * (‖A‖ * ((∫ z, ‖z‖ ^ 3 ∂m) * s ^ 3) +
          (∫ z, ‖z‖ ^ 4 ∂m) * s ^ 4) := by
    intro m hm h4 h6 A
    have h3 : Integrable (fun z : Euc l => ‖z‖ ^ 3) m :=
      integrable_norm_pow_le 3 4 (by norm_num) h4
    have h5 : Integrable (fun z : Euc l => ‖z‖ ^ 5) m :=
      integrable_norm_pow_le 5 6 (by norm_num) h6
    have hsmul3 : Integrable (fun z : Euc l => ‖s • z‖ ^ 3) m := by
      have heq : (fun z : Euc l => ‖s • z‖ ^ 3) = fun z => s ^ 3 * ‖z‖ ^ 3 := by
        funext z; rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
      rw [heq]; exact h3.const_mul _
    have hsmul4 : Integrable (fun z : Euc l => ‖s • z‖ ^ 4) m := by
      have heq : (fun z : Euc l => ‖s • z‖ ^ 4) = fun z => s ^ 4 * ‖z‖ ^ 4 := by
        funext z; rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
      rw [heq]; exact h4.const_mul _
    have hsmul5 : Integrable (fun z : Euc l => ‖s • z‖ ^ 5) m := by
      have heq : (fun z : Euc l => ‖s • z‖ ^ 5) = fun z => s ^ 5 * ‖z‖ ^ 5 := by
        funext z; rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
      rw [heq]; exact h5.const_mul _
    have hsmul6 : Integrable (fun z : Euc l => ‖s • z‖ ^ 6) m := by
      have heq : (fun z : Euc l => ‖s • z‖ ^ 6) = fun z => s ^ 6 * ‖z‖ ^ 6 := by
        funext z; rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
      rw [heq]; exact h6.const_mul _
    have hterm1 : Integrable (fun z : Euc l => 4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3)) m :=
      (hsmul3.const_mul (‖A‖ ^ 3)).const_mul 4
    have hterm2 : Integrable (fun z : Euc l => 4 * ‖s • z‖ ^ 6) m :=
      hsmul6.const_mul 4
    have hterm3 : Integrable (fun z : Euc l => ‖A‖ * ‖s • z‖ ^ 3) m :=
      hsmul3.const_mul ‖A‖
    have hterm4 : Integrable (fun z : Euc l => ‖s • z‖ ^ 4) m := hsmul4
    have hA1 : Integrable (fun z : Euc l => 4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) m :=
      hterm1.add hterm2
    have hA2 : Integrable (fun z : Euc l => ‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4) m :=
      hterm3.add hterm4
    rw [integral_add (hA1.const_mul C1) (hA2.const_mul C2), integral_const_mul,
      integral_const_mul, integral_add hterm1 hterm2, integral_add hterm3 hterm4]
    -- evaluate each term using integration of scalar multiples
    have e1 : (∫ z : Euc l, 4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) ∂m) =
        4 * (‖A‖ ^ 3 * ((∫ z, ‖z‖ ^ 3 ∂m) * s ^ 3)) := by
      calc (∫ z : Euc l, 4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) ∂m)
          = ∫ z : Euc l, (4 * ‖A‖ ^ 3) * ‖s • z‖ ^ 3 ∂m := by
              apply integral_congr_ae
              filter_upwards with z
              ring
        _ = (4 * ‖A‖ ^ 3) * ∫ z : Euc l, ‖s • z‖ ^ 3 ∂m :=
              integral_const_mul _ _
        _ = (4 * ‖A‖ ^ 3) * (s ^ 3 * ∫ z : Euc l, ‖z‖ ^ 3 ∂m) := by
              rw [integral_norm_smul_pow_v3 m hs 3]
        _ = 4 * (‖A‖ ^ 3 * ((∫ z, ‖z‖ ^ 3 ∂m) * s ^ 3)) := by ring
    have e2 : (∫ z : Euc l, 4 * ‖s • z‖ ^ 6 ∂m) =
        4 * ((∫ z, ‖z‖ ^ 6 ∂m) * s ^ 6) := by
      rw [integral_const_mul, integral_norm_smul_pow_v3 m hs 6]
      ring
    have e3 : (∫ z : Euc l, ‖A‖ * ‖s • z‖ ^ 3 ∂m) =
        ‖A‖ * ((∫ z, ‖z‖ ^ 3 ∂m) * s ^ 3) := by
      rw [integral_const_mul, integral_norm_smul_pow_v3 m hs 3]
      ring
    have e4 : (∫ z : Euc l, ‖s • z‖ ^ 4 ∂m) =
        (∫ z, ‖z‖ ^ 4 ∂m) * s ^ 4 := by
      rw [integral_norm_smul_pow_v3 m hs 4]
      ring
    rw [e1, e2, e3, e4]
  -- pointwise bound on the difference
  have hpoint : ∀ A, |Fμ A - Fν A| ≤ Bμ A + Bν A := by
    intro A
    have hRμ : Integrable (R A) μ := (hR_int A).1
    have hRν : Integrable (R A) ν := (hR_int A).2
    have hfzμ : Integrable (fun z : Euc l => f (A + s • z)) μ := by
      have hcontz : Continuous (fun z : Euc l => f (A + s • z)) := by fun_prop
      exact integrable_of_abs_le_v3 hcontz.aestronglyMeasurable 1 (fun z => hf_bdd _)
    have hfzν : Integrable (fun z : Euc l => f (A + s • z)) ν := by
      have hcontz : Continuous (fun z : Euc l => f (A + s • z)) := by fun_prop
      exact integrable_of_abs_le_v3 hcontz.aestronglyMeasurable 1 (fun z => hf_bdd _)
    have hconstμ : Integrable (fun _z : Euc l => f A) μ := integrable_const _
    have hconstν : Integrable (fun _z : Euc l => f A) ν := integrable_const _
    have hℓμ : Integrable (fun z => s * ℓ A z) μ := (hintℓμ A).const_mul s
    have hℓν : Integrable (fun z => s * ℓ A z) ν := (hintℓν A).const_mul s
    have hqμ : Integrable (fun z => s ^ 2 * q A z) μ := (hintqμ A).const_mul (s ^ 2)
    have hqν : Integrable (fun z => s ^ 2 * q A z) ν := (hintqν A).const_mul (s ^ 2)
    have hbase1μ : Integrable (fun z : Euc l => f A + s * ℓ A z) μ :=
      hconstμ.add hℓμ
    have hbase1ν : Integrable (fun z : Euc l => f A + s * ℓ A z) ν :=
      hconstν.add hℓν
    have hbaseμ : Integrable (fun z : Euc l => f A + s * ℓ A z + s ^ 2 * q A z) μ :=
      hbase1μ.add hqμ
    have hbaseν : Integrable (fun z : Euc l => f A + s * ℓ A z + s ^ 2 * q A z) ν :=
      hbase1ν.add hqν
    have hdecompμ : Fμ A = f A + s * (∫ z, ℓ A z ∂μ) + s ^ 2 * (∫ z, q A z ∂μ) +
        ∫ z, R A z ∂μ := by
      have hsum : (fun z : Euc l => f (A + s • z)) =
          fun z => (f A + s * ℓ A z + s ^ 2 * q A z) + R A z := by
        funext z
        simp [R]
      rw [show Fμ A = ∫ z, f (A + s • z) ∂μ from rfl, hsum]
      rw [integral_add hbaseμ hRμ, integral_add hbase1μ hqμ,
        integral_add hconstμ hℓμ, integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, one_smul]
    have hdecompν : Fν A = f A + s * (∫ z, ℓ A z ∂ν) + s ^ 2 * (∫ z, q A z ∂ν) +
        ∫ z, R A z ∂ν := by
      have hsum : (fun z : Euc l => f (A + s • z)) =
          fun z => (f A + s * ℓ A z + s ^ 2 * q A z) + R A z := by
        funext z
        simp [R]
      rw [show Fν A = ∫ z, f (A + s • z) ∂ν from rfl, hsum]
      rw [integral_add hbaseν hRν, integral_add hbase1ν hqν,
        integral_add hconstν hℓν, integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, one_smul]
    have hdiff : Fμ A - Fν A = (∫ z, R A z ∂μ) - ∫ z, R A z ∂ν := by
      rw [hdecompμ, hdecompν, hℓ A, hq A]
      ring
    -- combine
    have htri : |∫ z, R A z ∂μ - ∫ z, R A z ∂ν| ≤
        |∫ z, R A z ∂μ| + |∫ z, R A z ∂ν| := abs_sub _ _
    have hμabs : |∫ z, R A z ∂μ| ≤
        ∫ z : Euc l, (C1 * (4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) +
          C2 * (‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4)) ∂μ := by
      have h1 := abs_integral_le_integral_abs (f := R A) (μ := μ)
      have h2 : (∫ z, |R A z| ∂μ) ≤
          ∫ z : Euc l, (C1 * (4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) +
            C2 * (‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4)) ∂μ := by
        refine integral_mono hRμ.abs (hB_int μ hintμ4 hintμ6 A) ?_
        intro z
        have hz := taylor_envelope_abs_v3 (f := f) (ℓ := ℓ) (q := q) (s := s)
          (C1 := C1) (C2 := C2) hC1 hC2 (A := A) (z := z) (hTaylor A z)
        simpa [R, abs_abs] using hz
      exact h1.trans h2
    have hνabs : |∫ z, R A z ∂ν| ≤
        ∫ z : Euc l, (C1 * (4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) +
          C2 * (‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4)) ∂ν := by
      have h1 := abs_integral_le_integral_abs (f := R A) (μ := ν)
      have h2 : (∫ z, |R A z| ∂ν) ≤
          ∫ z : Euc l, (C1 * (4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) +
            C2 * (‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4)) ∂ν := by
        refine integral_mono hRν.abs (hB_int ν hintν4 hintν6 A) ?_
        intro z
        have hz := taylor_envelope_abs_v3 (f := f) (ℓ := ℓ) (q := q) (s := s)
          (C1 := C1) (C2 := C2) hC1 hC2 (A := A) (z := z) (hTaylor A z)
        simpa [R, abs_abs] using hz
      exact h1.trans h2
    rw [hdiff]
    have hBμval : (∫ z : Euc l,
        (C1 * (4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) +
          C2 * (‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4)) ∂μ) = Bμ A :=
      hBformula μ hintμ4 hintμ6 A
    have hBνval : (∫ z : Euc l,
        (C1 * (4 * (‖A‖ ^ 3 * ‖s • z‖ ^ 3) + 4 * ‖s • z‖ ^ 6) +
          C2 * (‖A‖ * ‖s • z‖ ^ 3 + ‖s • z‖ ^ 4)) ∂ν) = Bν A :=
      hBformula ν hintν4 hintν6 A
    rw [hBμval] at hμabs
    rw [hBνval] at hνabs
    linarith [htri, hμabs, hνabs]
  -- integrate over ρ
  have hBμ_int : Integrable Bμ ρ := by
    let a3 : ℝ := (∫ z, ‖z‖ ^ 3 ∂μ) * s ^ 3
    let a6 : ℝ := (∫ z, ‖z‖ ^ 6 ∂μ) * s ^ 6
    let a4 : ℝ := (∫ z, ‖z‖ ^ 3 ∂μ) * s ^ 3
    let a5 : ℝ := (∫ z, ‖z‖ ^ 4 ∂μ) * s ^ 4
    have hfun : Bμ = fun A => C1 * (4 * (‖A‖ ^ 3 * a3) + 4 * a6) +
        C2 * (‖A‖ * a4 + a5) := by
      funext A; simp [Bμ, a3, a4, a5, a6]
    have h1 : Integrable (fun A : Euc l => C1 * (4 * (‖A‖ ^ 3 * a3) + 4 * a6)) ρ := by
      have hk : Integrable (fun A : Euc l => ‖A‖ ^ 3 * a3) ρ := hintρ3.mul_const a3
      have h4' : Integrable (fun A : Euc l => 4 * (‖A‖ ^ 3 * a3) + 4 * a6) ρ :=
        (hk.const_mul 4).add (integrable_const (4 * a6))
      exact h4'.const_mul C1
    have h2 : Integrable (fun A : Euc l => C2 * (‖A‖ * a4 + a5)) ρ := by
      have hk : Integrable (fun A : Euc l => ‖A‖ * a4) ρ := hintρ1.mul_const a4
      exact ((hk.add (integrable_const a5)).const_mul C2)
    rw [hfun]
    exact h1.add h2
  have hBν_int : Integrable Bν ρ := by
    let a3 : ℝ := (∫ z, ‖z‖ ^ 3 ∂ν) * s ^ 3
    let a6 : ℝ := (∫ z, ‖z‖ ^ 6 ∂ν) * s ^ 6
    let a4 : ℝ := (∫ z, ‖z‖ ^ 3 ∂ν) * s ^ 3
    let a5 : ℝ := (∫ z, ‖z‖ ^ 4 ∂ν) * s ^ 4
    have hfun : Bν = fun A => C1 * (4 * (‖A‖ ^ 3 * a3) + 4 * a6) +
        C2 * (‖A‖ * a4 + a5) := by
      funext A; simp [Bν, a3, a4, a5, a6]
    have h1 : Integrable (fun A : Euc l => C1 * (4 * (‖A‖ ^ 3 * a3) + 4 * a6)) ρ := by
      have hk : Integrable (fun A : Euc l => ‖A‖ ^ 3 * a3) ρ := hintρ3.mul_const a3
      have h4' : Integrable (fun A : Euc l => 4 * (‖A‖ ^ 3 * a3) + 4 * a6) ρ :=
        (hk.const_mul 4).add (integrable_const (4 * a6))
      exact h4'.const_mul C1
    have h2 : Integrable (fun A : Euc l => C2 * (‖A‖ * a4 + a5)) ρ := by
      have hk : Integrable (fun A : Euc l => ‖A‖ * a4) ρ := hintρ1.mul_const a4
      exact ((hk.add (integrable_const a5)).const_mul C2)
    rw [hfun]
    exact h1.add h2
  have hBμ_integral : (∫ A, Bμ A ∂ρ) =
      C1 * (4 * ((∫ A, ‖A‖ ^ 3 ∂ρ) * ((∫ z, ‖z‖ ^ 3 ∂μ) * s ^ 3)) +
        4 * ((∫ z, ‖z‖ ^ 6 ∂μ) * s ^ 6)) +
      C2 * ((∫ A, ‖A‖ ∂ρ) * ((∫ z, ‖z‖ ^ 3 ∂μ) * s ^ 3) +
        (∫ z, ‖z‖ ^ 4 ∂μ) * s ^ 4) := by
    let a3 : ℝ := (∫ z, ‖z‖ ^ 3 ∂μ) * s ^ 3
    let a6 : ℝ := (∫ z, ‖z‖ ^ 6 ∂μ) * s ^ 6
    let a4 : ℝ := (∫ z, ‖z‖ ^ 3 ∂μ) * s ^ 3
    let a5 : ℝ := (∫ z, ‖z‖ ^ 4 ∂μ) * s ^ 4
    have hfun : Bμ = fun A => C1 * (4 * (‖A‖ ^ 3 * a3) + 4 * a6) +
        C2 * (‖A‖ * a4 + a5) := by
      funext A; simp [Bμ, a3, a4, a5, a6]
    have hk3 : Integrable (fun A : Euc l => ‖A‖ ^ 3 * a3) ρ := hintρ3.mul_const a3
    have hk1 : Integrable (fun A : Euc l => ‖A‖ * a4) ρ := hintρ1.mul_const a4
    have h1 : Integrable (fun A : Euc l => C1 * (4 * (‖A‖ ^ 3 * a3) + 4 * a6)) ρ :=
      (((hk3.const_mul 4).add (integrable_const (4 * a6))).const_mul C1)
    have h2 : Integrable (fun A : Euc l => C2 * (‖A‖ * a4 + a5)) ρ :=
      ((hk1.add (integrable_const a5)).const_mul C2)
    rw [hfun, integral_add h1 h2, integral_const_mul, integral_const_mul]
    have e1 : (∫ A : Euc l, 4 * (‖A‖ ^ 3 * a3) + 4 * a6 ∂ρ) =
        4 * ((∫ A : Euc l, ‖A‖ ^ 3 ∂ρ) * a3) + 4 * a6 := by
      rw [integral_add (hk3.const_mul 4) (integrable_const (4 * a6)),
        integral_const_mul, integral_mul_const, integral_const, probReal_univ, one_smul]
    have e2 : (∫ A : Euc l, ‖A‖ * a4 + a5 ∂ρ) =
        (∫ A : Euc l, ‖A‖ ∂ρ) * a4 + a5 := by
      rw [integral_add hk1 (integrable_const a5), integral_mul_const,
        integral_const, probReal_univ, one_smul]
    rw [e1, e2]
  have hBν_integral : (∫ A, Bν A ∂ρ) =
      C1 * (4 * ((∫ A, ‖A‖ ^ 3 ∂ρ) * ((∫ z, ‖z‖ ^ 3 ∂ν) * s ^ 3)) +
        4 * ((∫ z, ‖z‖ ^ 6 ∂ν) * s ^ 6)) +
      C2 * ((∫ A, ‖A‖ ∂ρ) * ((∫ z, ‖z‖ ^ 3 ∂ν) * s ^ 3) +
        (∫ z, ‖z‖ ^ 4 ∂ν) * s ^ 4) := by
    let a3 : ℝ := (∫ z, ‖z‖ ^ 3 ∂ν) * s ^ 3
    let a6 : ℝ := (∫ z, ‖z‖ ^ 6 ∂ν) * s ^ 6
    let a4 : ℝ := (∫ z, ‖z‖ ^ 3 ∂ν) * s ^ 3
    let a5 : ℝ := (∫ z, ‖z‖ ^ 4 ∂ν) * s ^ 4
    have hfun : Bν = fun A => C1 * (4 * (‖A‖ ^ 3 * a3) + 4 * a6) +
        C2 * (‖A‖ * a4 + a5) := by
      funext A; simp [Bν, a3, a4, a5, a6]
    have hk3 : Integrable (fun A : Euc l => ‖A‖ ^ 3 * a3) ρ := hintρ3.mul_const a3
    have hk1 : Integrable (fun A : Euc l => ‖A‖ * a4) ρ := hintρ1.mul_const a4
    have h1 : Integrable (fun A : Euc l => C1 * (4 * (‖A‖ ^ 3 * a3) + 4 * a6)) ρ :=
      (((hk3.const_mul 4).add (integrable_const (4 * a6))).const_mul C1)
    have h2 : Integrable (fun A : Euc l => C2 * (‖A‖ * a4 + a5)) ρ :=
      ((hk1.add (integrable_const a5)).const_mul C2)
    rw [hfun, integral_add h1 h2, integral_const_mul, integral_const_mul]
    have e1 : (∫ A : Euc l, 4 * (‖A‖ ^ 3 * a3) + 4 * a6 ∂ρ) =
        4 * ((∫ A : Euc l, ‖A‖ ^ 3 ∂ρ) * a3) + 4 * a6 := by
      rw [integral_add (hk3.const_mul 4) (integrable_const (4 * a6)),
        integral_const_mul, integral_mul_const, integral_const, probReal_univ, one_smul]
    have e2 : (∫ A : Euc l, ‖A‖ * a4 + a5 ∂ρ) =
        (∫ A : Euc l, ‖A‖ ∂ρ) * a4 + a5 := by
      rw [integral_add hk1 (integrable_const a5), integral_mul_const,
        integral_const, probReal_univ, one_smul]
    rw [e1, e2]
  have hFdiff_int : Integrable (fun A => |Fμ A - Fν A|) ρ := by
    have hcont : AEStronglyMeasurable (fun A => |Fμ A - Fν A|) ρ :=
      (continuous_abs.comp_aestronglyMeasurable (hFμ_aesm.sub hFν_aesm))
    refine integrable_of_abs_le_v3 hcont 2 ?_
    intro A
    have h1 := hFμ_bdd A
    have h2 := hFν_bdd A
    rw [abs_abs]
    linarith [abs_sub (Fμ A) (Fν A)]
  have hstep1 : |∫ A, Fμ A ∂ρ - ∫ A, Fν A ∂ρ| ≤ ∫ A, |Fμ A - Fν A| ∂ρ := by
    rw [← integral_sub hFμ_int hFν_int]
    exact abs_integral_le_integral_abs
  have hstep2 : (∫ A, |Fμ A - Fν A| ∂ρ) ≤ ∫ A, (Bμ A + Bν A) ∂ρ := by
    refine integral_mono hFdiff_int (hBμ_int.add hBν_int) ?_
    intro A
    exact hpoint A
  have hfinal := hstep1.trans hstep2
  rw [integral_add hBμ_int hBν_int, hBμ_integral, hBν_integral] at hfinal
  exact hfinal


lemma stronglyMeasurable_integral_shift_v3 {μ : Measure (Euc l)} [SFinite μ]
    {f : Euc l → ℝ} (hf : Continuous f) (s : ℝ) :
    StronglyMeasurable (fun A : Euc l => ∫ z, f (A + s • z) ∂μ) := by
  have hcont : Continuous (Function.uncurry (fun (A z : Euc l) => f (A + s • z))) := by
    fun_prop
  exact hcont.stronglyMeasurable.integral_prod_right (ν := μ)

end OneStep

end

end RieszChaos.PathLossMixture