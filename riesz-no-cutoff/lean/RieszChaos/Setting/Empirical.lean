module

public import RieszChaos.Setting.Prelude
public import RieszChaos.Infra.Schatten
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Empirical fields, pair statistics and the pair second-moment identity

This module records the empirical-field and pair-kernel definitions of
`Coulomb-subcritical-rev1.tex` used in Sections 1–2:

* `empiricalField` is the normalised empirical field
  `N^{-1/2} ∑_i a(z_i)` (TeX 181–182);
* `vlasovPullback` and `pulledBackEmpiricalField` give the pulled-back
  time-`t` form `N^{-1/2} ∑_i a(Φ_{0,t} z_i)` (TeX 168–171, 181–182);
* `IsSeparatelyCentred` records separate centring of a two-point kernel under
  a one-particle measure `μ`; pointwise symmetry is the predicate
  `IsPointwiseSymmetricKernel` imported from `RieszChaos.Infra.Schatten`
  (TeX 185–186, 380–382, 883);
* `pairKernelAverage` is the pair average
  `\B_N(P) = N^{-1} ∑_{i<j} P(z_i,z_j)` (TeX 376–378);
* `kernelHSSq` is the squared Hilbert--Schmidt norm
  `‖P‖_HS^2 = ∫∫ |P(z,z')|^2 dμ(z) dμ(z')` of a real kernel
  (TeX 185–186, 381–383);
* `secondMoment_pairKernelAverage` states the unnumbered second-moment
  identity `‖\B_N(P)‖_2^2 = (N-1) ‖P‖_HS^2 / (2N)` under the product law
  `μ^{⊗N}` for bounded symmetric separately centred kernels (TeX 380–383).

The second-moment identity is a Phase-2 statement and its proof is left as
`sorry`.
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos

/-! ## Empirical fields (TeX 168–171, 181–182) -/

/-- The normalised empirical field `N^{-1/2} ∑_i a(Z i)` of TeX 181–182.
The definition is total: for `N = 0` both the coefficient and the empty sum
vanish. -/
noncomputable def empiricalField {N : ℕ} (a : Phase → ℝ) (Z : Config N) : ℝ :=
  (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N, a (Z i)

/-- Unfolding of `empiricalField`: `N^{-1/2} ∑_i a(Z i)` (TeX 181–182). -/
lemma empiricalField_eq_sum {N : ℕ} (a : Phase → ℝ) (Z : Config N) :
    empiricalField a Z = (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N, a (Z i) := rfl

/-- For one particle the empirical field is simply `a(Z 0)` (TeX 181–182). -/
@[simp] lemma empiricalField_one (a : Phase → ℝ) (Z : Config 1) :
    empiricalField a Z = a (Z 0) := by
  rw [empiricalField_eq_sum, Fin.sum_univ_one]
  simp

/-- Square-root form of the empirical-field normalisation: for `N ≥ 1`,
`N^{-1/2} = (√N)^{-1}` (TeX 181–182). -/
lemma empiricalField_eq_inv_sqrt {N : ℕ} (hN : 1 ≤ N) (a : Phase → ℝ)
    (Z : Config N) :
    empiricalField a Z =
      (Real.sqrt (N : ℝ))⁻¹ * ∑ i : Fin N, a (Z i) := by
  rw [empiricalField_eq_sum, Real.sqrt_eq_rpow]
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  rw [← Real.rpow_neg hN0]

/-- Pullback of a phase-space test `a` along the Vlasov characteristic
`Φ_{0,t}` (TeX 168–171): `a ↦ a ∘ Φ_{0,t}`. Here `Φ t` represents the
backward characteristic `Φ_{0,t}` from time `t` to time `0`. -/
def vlasovPullback (Φ : ℝ → Phase → Phase) (t : ℝ) (a : Phase → ℝ) : Phase → ℝ :=
  fun z => a (Φ t z)

/-- The time-`t` empirical field in pulled-back variables,
`X_{N,t}(a) = N^{-1/2} ∑_i a(Φ_{0,t} z_i)` (TeX 168–171, 181–182).
The configuration `Z` represents the time-`t` particle positions `z_i(t)`. -/
noncomputable def pulledBackEmpiricalField {N : ℕ} (Φ : ℝ → Phase → Phase)
    (t : ℝ) (a : Phase → ℝ) (Z : Config N) : ℝ :=
  empiricalField (vlasovPullback Φ t a) Z

/-- Unfolding of the pulled-back empirical field as a finite sum
(TeX 181–182). -/
lemma pulledBackEmpiricalField_eq_sum {N : ℕ} (Φ : ℝ → Phase → Phase) (t : ℝ)
    (a : Phase → ℝ) (Z : Config N) :
    pulledBackEmpiricalField Φ t a Z =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N, a (Φ t (Z i)) := rfl

/-! ## Symmetric and separately centred kernels (TeX 185–186, 380–382, 883) -/

/-- A kernel `P` is separately centred with respect to a one-particle measure
`μ` when both of its one-variable integrals vanish:
`∫ P(z,z') dμ(z') = 0` for every `z` and `∫ P(z,z') dμ(z) = 0` for every
`z'` (TeX 380–382; see also TeX 550–557 and 882–886). For `μ = f_s dz`
this is the separate centring under the product law `G_s = f_s^{⊗N}`. -/
def IsSeparatelyCentred (μ : Measure Phase) (P : Phase → Phase → ℝ) : Prop :=
  (∀ z : Phase, ∫ z' : Phase, P z z' ∂μ = 0) ∧
    (∀ z' : Phase, ∫ z : Phase, P z z' ∂μ = 0)

/-- The zero kernel is separately centred, proving `IsSeparatelyCentred`
non-vacuous (TeX 380–382). -/
theorem exists_isSeparatelyCentred (μ : Measure Phase) :
    ∃ P : Phase → Phase → ℝ, IsSeparatelyCentred μ P :=
  ⟨fun _ _ => 0, by simp [IsSeparatelyCentred]⟩

/-! ## Pair average and Hilbert--Schmidt norm (TeX 376–383) -/

/-- The squared Hilbert--Schmidt norm of the real integral kernel `P` with
respect to `μ`: `‖P‖_HS^2 = ∫∫ |P(z,z')|^2 dμ(z) dμ(z')`, in iterated-integral
form (TeX 185–186, 381–382); compare `kernelHSNormSq` of
`RieszChaos.Infra.Schatten` for the `μ ⊗ μ` form. -/
noncomputable def kernelHSSq (μ : Measure Phase) (P : Phase → Phase → ℝ) : ℝ :=
  ∫ z : Phase, (∫ z' : Phase, (P z z') ^ 2 ∂μ) ∂μ

/-- The pair statistic `\B_N(P) = N^{-1} ∑_{i<j} P(z_i,z_j)`
(TeX 376–378). The sum is over ordered index pairs `i < j` in `Fin N`;
for `N = 0` the total definition gives `0`. -/
noncomputable def pairKernelAverage {N : ℕ} (P : Phase → Phase → ℝ)
    (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then P (Z i) (Z j) else 0

/-- For `N ≤ 1` the pair statistic `\B_N(P)` vanishes (TeX 376–378). -/
@[simp] lemma pairKernelAverage_of_le_one {N : ℕ} (hN : N ≤ 1)
    (P : Phase → Phase → ℝ) (Z : Config N) : pairKernelAverage P Z = 0 := by
  unfold pairKernelAverage
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
      if i < j then P (Z i) (Z j) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hnot : ¬ i < j := by
      intro hij
      have hi : (i : ℕ) < N := i.isLt
      have hj : (j : ℕ) < N := j.isLt
      have hij' : (i : ℕ) < (j : ℕ) := hij
      omega
    simp [hnot]
  simp [hsum]

/-- For `N = 1` the pair statistic `\B_1(P)` vanishes (TeX 376–378). -/
@[simp] lemma pairKernelAverage_one (P : Phase → Phase → ℝ) (Z : Config 1) :
    pairKernelAverage P Z = 0 :=
  pairKernelAverage_of_le_one le_rfl P Z

/-- The pair statistic of the zero kernel vanishes identically (TeX 376–378). -/
@[simp] lemma pairKernelAverage_zero_kernel {N : ℕ} (Z : Config N) :
    pairKernelAverage (fun (_ _ : Phase) => (0 : ℝ)) Z = 0 := by
  simp [pairKernelAverage]

/-- The squared Hilbert--Schmidt norm of the zero kernel vanishes
(TeX 381–382). -/
@[simp] lemma kernelHSSq_zero (μ : Measure Phase) :
    kernelHSSq μ (fun (_ _ : Phase) => (0 : ℝ)) = 0 := by
  simp [kernelHSSq]

/-- The pair statistic `\B_N(P)` is bounded by `N` times the supremum norm of
`P` (TeX 376–383). -/
lemma pairKernelAverage_abs_le {N : ℕ} {P : Phase → Phase → ℝ} {C : ℝ}
    (hC : ∀ z z', |P z z'| ≤ C) (Z : Config N) :
    |pairKernelAverage P Z| ≤ (N : ℝ) * C := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 0)
  by_cases hN0 : N = 0
  · subst hN0
    simp [pairKernelAverage]
  · have hNpos : (0 : ℝ) < N := by
      exact_mod_cast Nat.pos_of_ne_zero hN0
    have hInv : |(N : ℝ)⁻¹| = (N : ℝ)⁻¹ := abs_of_pos (inv_pos.mpr hNpos)
    have hsum : |∑ i : Fin N, ∑ j : Fin N,
        (if i < j then P (Z i) (Z j) else 0)| ≤ (N : ℝ) * (N : ℝ) * C := by
      calc
        |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
            ≤ ∑ i : Fin N, |∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, |if i < j then P (Z i) (Z j) else 0| := by
              apply Finset.sum_le_sum
              intro i _
              exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, C := by
              apply Finset.sum_le_sum
              intro i _
              apply Finset.sum_le_sum
              intro j _
              split_ifs with hij
              · exact hC (Z i) (Z j)
              · simpa using hC0
        _ = (N : ℝ) * (N : ℝ) * C := by
              simp [Finset.card_univ, mul_assoc]
    rw [pairKernelAverage, abs_mul, hInv]
    calc
      (N : ℝ)⁻¹ * |∑ i : Fin N, ∑ j : Fin N,
          (if i < j then P (Z i) (Z j) else 0)|
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (N : ℝ) * C) :=
            mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hNpos))
      _ = (N : ℝ) * C := by
            field_simp [hNpos.ne']

/-- The pair statistic `\B_N(P)` is measurable when the kernel `P` is jointly
measurable on `Phase × Phase` (TeX 376–383). -/
lemma measurable_pairKernelAverage {N : ℕ} {P : Phase → Phase → ℝ}
    (hP_meas : Measurable (Function.uncurry P)) :
    Measurable (fun Z : Config N => pairKernelAverage P Z) := by
  unfold pairKernelAverage
  have heval : ∀ i j : Fin N, Measurable (fun Z : Config N => P (Z i) (Z j)) := by
    intro i j
    have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hcomp := hP_meas.comp hpair
    simpa [Function.uncurry, Function.comp_def] using hcomp
  have hsum : Measurable (fun Z : Config N =>
      ∑ i : Fin N, ∑ j : Fin N, if i < j then P (Z i) (Z j) else 0) := by
    apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    split_ifs with hij
    · exact heval i j
    · exact measurable_const
  exact measurable_const.mul hsum

/-- Under the measurability and boundedness hypotheses of
`secondMoment_pairKernelAverage`, the square of `\B_N(P)` is integrable for
the product law `μ^{⊗N}` when `μ` is a probability measure; in particular the
real integral in the second-moment identity is not a junk value
(TeX 376–383). -/
lemma integrable_pairKernelAverage_sq {N : ℕ} {μ : Measure Phase}
    [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C) :
    Integrable (fun Z : Config N => (pairKernelAverage P Z) ^ 2)
      (Measure.pi fun _ : Fin N => μ) := by
  rcases hP_bdd with ⟨C, hC0, hC⟩
  have hmeas : Measurable (fun Z : Config N => (pairKernelAverage P Z) ^ 2) :=
    (measurable_pairKernelAverage hP_meas).pow_const 2
  have hbound : ∀ Z : Config N,
      ‖(pairKernelAverage P Z) ^ 2‖ ≤ ((N : ℝ) * C) ^ 2 := by
    intro Z
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (pairKernelAverage_abs_le hC Z) 2
  exact Integrable.of_bound hmeas.aestronglyMeasurable (((N : ℝ) * C) ^ 2)
    (Filter.Eventually.of_forall hbound)

/-- The squared kernel `(z,z') ↦ P(z,z')^2` is integrable on the product
space `Phase × Phase` under `μ ⊗ μ` when `μ` is a probability measure and `P`
is bounded and jointly measurable; in particular `kernelHSSq μ P` is not a
junk value (TeX 185–186, 381–383). -/
lemma integrable_kernelSq_prod {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ} (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C) :
    Integrable (fun p : Phase × Phase => (P p.1 p.2) ^ 2) (μ.prod μ) := by
  rcases hP_bdd with ⟨C, hC0, hC⟩
  have hmeas : Measurable (fun p : Phase × Phase => (P p.1 p.2) ^ 2) := by
    simpa [Function.uncurry] using hP_meas.pow_const 2
  have hbound : ∀ p : Phase × Phase, ‖(P p.1 p.2) ^ 2‖ ≤ C ^ 2 := by
    intro p
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC p.1 p.2) 2
  exact Integrable.of_bound hmeas.aestronglyMeasurable (C ^ 2)
    (Filter.Eventually.of_forall hbound)

/-- Fubini form of the squared Hilbert--Schmidt norm: under the
measurability and boundedness hypotheses of
`secondMoment_pairKernelAverage`, the iterated integral defining
`kernelHSSq` equals the integral against `μ ⊗ μ` (TeX 185–186, 381–383). -/
lemma kernelHSSq_eq_integral_prod {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ} (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C) :
    kernelHSSq μ P = ∫ p : Phase × Phase, (P p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  unfold kernelHSSq
  exact (integral_prod (fun p : Phase × Phase => (P p.1 p.2) ^ 2)
    (integrable_kernelSq_prod hP_meas hP_bdd)).symm

/-- The unnumbered second-moment identity of TeX 380–383: for a bounded
pointwise symmetric (`IsPointwiseSymmetricKernel`) separately centred kernel
`P` and a probability measure `μ`, the
second moment of `\B_N(P)` under the product law `μ^{⊗N}` is
`(N - 1) ‖P‖_HS^2 / (2N)`:
`∫ (B_N(P))^2 dμ^{⊗N} = (N - 1) ‖P‖_HS^2 / (2N)`.

The hypotheses `1 ≤ N`, `IsProbabilityMeasure μ`, joint measurability and
boundedness of `P` make all the real integrals genuine (in particular
integrable), so no junk values occur. The proof is a Phase-2 obligation. -/
theorem secondMoment_pairKernelAverage
    {N : ℕ} (hN : 1 ≤ N) {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ}
    (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C)
    (hP_sym : IsPointwiseSymmetricKernel P)
    (hP_centre : IsSeparatelyCentred μ P) :
    ∫ Z : Config N, (pairKernelAverage P Z) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) =
      ((N : ℝ) - 1) * kernelHSSq μ P / (2 * (N : ℝ)) := by
  sorry

end RieszChaos
