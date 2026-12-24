module

public import RieszChaos.Setting.Prelude
public import RieszChaos.Infra.Schatten
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Data.Nat.Choose.Cast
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

The second-moment identity is proved below.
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

/-! ## Auxiliary lemmas for the pair second-moment identity -/

section PairSecondMomentHelpersN

variable {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
variable {P : Phase → Phase → ℝ}

lemma measurable_pair_eval
    (hP_meas : Measurable (Function.uncurry P)) (i j : Fin N) :
    Measurable (fun Z : Config N => P (Z i) (Z j)) := by
  have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  simpa [Function.uncurry, Function.comp_def] using hP_meas.comp hpair

lemma integrable_pair_eval
    (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C)
    (i j : Fin N) :
    Integrable (fun Z : Config N => P (Z i) (Z j))
      (Measure.pi fun _ : Fin N => μ) := by
  rcases hP_bdd with ⟨C, hC0, hC⟩
  refine Integrable.of_bound (measurable_pair_eval hP_meas i j).aestronglyMeasurable C ?_
  filter_upwards with Z
  rw [Real.norm_eq_abs]
  exact hC (Z i) (Z j)

lemma integrable_pair_eval_mul
    (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C)
    (i j k l : Fin N) :
    Integrable (fun Z : Config N => P (Z i) (Z j) * P (Z k) (Z l))
      (Measure.pi fun _ : Fin N => μ) := by
  rcases hP_bdd with ⟨C, hC0, hC⟩
  have hmeas : Measurable (fun Z : Config N => P (Z i) (Z j) * P (Z k) (Z l)) :=
    (measurable_pair_eval hP_meas i j).mul (measurable_pair_eval hP_meas k l)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C * C) ?_
  filter_upwards with Z
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC (Z i) (Z j)) (hC (Z k) (Z l)) (abs_nonneg _) hC0

lemma integral_pair_mul_eq_zero_of_first_arg_centre
    {m : ℕ} {r s u v : Fin (m + 1)}
    (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C)
    (hrs : r ≠ s) (hru : r ≠ u) (hrv : r ≠ v)
    (hcentre : ∀ c : Phase, ∫ x : Phase, P x c ∂μ = 0) :
    ∫ Z : Config (m + 1),
        P (Z r) (Z s) * P (Z u) (Z v)
        ∂(Measure.pi fun _ : Fin (m + 1) => μ) = 0 := by
  let α : Fin (m + 1) → Type := fun _ => Phase
  let e := MeasurableEquiv.piFinSuccAbove α r
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) r
  obtain ⟨s', hs'⟩ := Fin.exists_succAbove_eq (show s ≠ r from Ne.symm hrs)
  obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq (show u ≠ r from Ne.symm hru)
  obtain ⟨v', hv'⟩ := Fin.exists_succAbove_eq (show v ≠ r from Ne.symm hrv)
  let g : Phase × (Fin m → Phase) → ℝ :=
    fun p => P p.1 (p.2 s') * P (p.2 u') (p.2 v')
  have hcomp : (fun Z : Config (m + 1) =>
      P (Z r) (Z s) * P (Z u) (Z v)) = fun Z => g (e Z) := by
    funext Z
    simp [g, e, Fin.removeNth_apply, hs', hu', hv']
  have hF_int : Integrable (fun Z : Config (m + 1) =>
      P (Z r) (Z s) * P (Z u) (Z v))
      (Measure.pi fun _ : Fin (m + 1) => μ) :=
    integrable_pair_eval_mul hP_meas hP_bdd r s u v
  have hg_int : Integrable g
      (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
    simpa [Function.comp_def, hcomp, e] using hF_int
  rw [hcomp, hmp.integral_comp' g, integral_prod_symm g hg_int]
  have hinner : ∀ rest : Fin m → Phase,
      ∫ x : Phase, g (x, rest) ∂μ = 0 := by
    intro rest
    simp only [g]
    rw [integral_mul_const, hcentre (rest s'), zero_mul]
  simp_rw [hinner]
  simp

lemma integral_pair_mul_eq_zero_of_second_arg_centre
    {m : ℕ} {r s u v : Fin (m + 1)}
    (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C)
    (hrs : r ≠ s) (hru : r ≠ u) (hrv : r ≠ v)
    (hcentre : ∀ c : Phase, ∫ x : Phase, P c x ∂μ = 0) :
    ∫ Z : Config (m + 1),
        P (Z s) (Z r) * P (Z u) (Z v)
        ∂(Measure.pi fun _ : Fin (m + 1) => μ) = 0 := by
  let α : Fin (m + 1) → Type := fun _ => Phase
  let e := MeasurableEquiv.piFinSuccAbove α r
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) r
  obtain ⟨s', hs'⟩ := Fin.exists_succAbove_eq (show s ≠ r from Ne.symm hrs)
  obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq (show u ≠ r from Ne.symm hru)
  obtain ⟨v', hv'⟩ := Fin.exists_succAbove_eq (show v ≠ r from Ne.symm hrv)
  let g : Phase × (Fin m → Phase) → ℝ :=
    fun p => P (p.2 s') p.1 * P (p.2 u') (p.2 v')
  have hcomp : (fun Z : Config (m + 1) =>
      P (Z s) (Z r) * P (Z u) (Z v)) = fun Z => g (e Z) := by
    funext Z
    simp [g, e, Fin.removeNth_apply, hs', hu', hv']
  have hF_int : Integrable (fun Z : Config (m + 1) =>
      P (Z s) (Z r) * P (Z u) (Z v))
      (Measure.pi fun _ : Fin (m + 1) => μ) :=
    integrable_pair_eval_mul hP_meas hP_bdd s r u v
  have hg_int : Integrable g
      (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
    simpa [Function.comp_def, hcomp, e] using hF_int
  rw [hcomp, hmp.integral_comp' g, integral_prod_symm g hg_int]
  have hinner : ∀ rest : Fin m → Phase,
      ∫ x : Phase, g (x, rest) ∂μ = 0 := by
    intro rest
    simp only [g]
    rw [integral_mul_const, hcentre (rest s'), zero_mul]
  simp_rw [hinner]
  simp

lemma integral_pair_eval_sq
    {m : ℕ} {r s : Fin (m + 1)}
    (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C)
    (hrs : r ≠ s) :
    ∫ Z : Config (m + 1), (P (Z r) (Z s)) ^ 2
        ∂(Measure.pi fun _ : Fin (m + 1) => μ) = kernelHSSq μ P := by
  let α : Fin (m + 1) → Type := fun _ => Phase
  let e := MeasurableEquiv.piFinSuccAbove α r
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) r
  obtain ⟨s', hs'⟩ := Fin.exists_succAbove_eq (show s ≠ r from Ne.symm hrs)
  let g : Phase × (Fin m → Phase) → ℝ :=
    fun p => (P p.1 (p.2 s')) ^ 2
  have hcomp : (fun Z : Config (m + 1) => (P (Z r) (Z s)) ^ 2) =
      fun Z => g (e Z) := by
    funext Z
    simp [g, e, Fin.removeNth_apply, hs']
  have hF_int : Integrable (fun Z : Config (m + 1) => (P (Z r) (Z s)) ^ 2)
      (Measure.pi fun _ : Fin (m + 1) => μ) := by
    simpa [sq] using integrable_pair_eval_mul hP_meas hP_bdd r s r s
  have hg_int : Integrable g
      (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
    simpa [Function.comp_def, hcomp, e] using hF_int
  rw [hcomp, hmp.integral_comp' g, integral_prod g hg_int]
  have hm_pos : 0 < m := by
    have := s'.isLt
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let β : Fin (n + 1) → Type := fun _ => Phase
  let e2 := MeasurableEquiv.piFinSuccAbove β s'
  have hmp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) s'
  have hinner : ∀ x : Phase,
      ∫ rest : Fin (n + 1) → Phase, (P x (rest s')) ^ 2
          ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
        ∫ y : Phase, (P x y) ^ 2 ∂μ := by
    intro x
    let h : Phase × (Fin n → Phase) → ℝ := fun q => (P x q.1) ^ 2
    have hcomp2 : (fun rest : Fin (n + 1) → Phase => (P x (rest s')) ^ 2) =
        fun rest => h (e2 rest) := by
      funext rest
      simp [h, e2]
    rw [hcomp2, hmp2.integral_comp' h]
    rw [integral_fun_fst (fun y : Phase => (P x y) ^ 2)]
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ) :=
      Measure.pi.instIsProbabilityMeasure _
    simp
  simp_rw [g, hinner]
  rfl

end PairSecondMomentHelpersN

section PairSecondMomentHelpersM

variable {m : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
variable {P : Phase → Phase → ℝ}

lemma integral_eval_pair_mul_of_lt
    {i j k l : Fin (m + 1)}
    (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C)
    (hP_centre : IsSeparatelyCentred μ P)
    (hij : i < j) (hkl : k < l) :
    ∫ Z : Config (m + 1), P (Z i) (Z j) * P (Z k) (Z l)
        ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
      if i = k ∧ j = l then kernelHSSq μ P else 0 := by
  rcases hP_centre with ⟨hcentre_snd, hcentre_fst⟩
  by_cases hpair : i = k ∧ j = l
  · rcases hpair with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    simpa [sq] using integral_pair_eval_sq hP_meas hP_bdd (ne_of_lt hij)
  · rw [ite_eq_right hpair]
    by_cases hik : i = k
    · subst k
      have hjl : j ≠ l := by
        intro h
        exact hpair ⟨rfl, h⟩
      exact integral_pair_mul_eq_zero_of_second_arg_centre hP_meas hP_bdd
        (r := j) (s := i) (u := i) (v := l)
        (ne_of_gt hij) (ne_of_gt hij) hjl hcentre_snd
    · by_cases hil : i = l
      · subst l
        have hkj : k < j := lt_trans hkl hij
        have hjl : j ≠ i := ne_of_gt hij
        exact integral_pair_mul_eq_zero_of_second_arg_centre hP_meas hP_bdd
          (r := j) (s := i) (u := k) (v := i)
          (ne_of_gt hij) (ne_of_gt hkj) hjl hcentre_snd
      · exact integral_pair_mul_eq_zero_of_first_arg_centre hP_meas hP_bdd
          (r := i) (s := j) (u := k) (v := l)
          (ne_of_lt hij) hik hil hcentre_fst

end PairSecondMomentHelpersM

/-- The unnumbered second-moment identity of TeX 380–383: for a bounded
pointwise symmetric (`IsPointwiseSymmetricKernel`) separately centred kernel
`P` and a probability measure `μ`, the
second moment of `\B_N(P)` under the product law `μ^{⊗N}` is
`(N - 1) ‖P‖_HS^2 / (2N)`:
`∫ (B_N(P))^2 dμ^{⊗N} = (N - 1) ‖P‖_HS^2 / (2N)`.

The hypotheses `1 ≤ N`, `IsProbabilityMeasure μ`, joint measurability and
boundedness of `P` make all the real integrals genuine (in particular
integrable), so no junk values occur. The identity is proved below. -/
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
  have _ := hP_sym
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let pairs : Finset (Fin (m + 1) × Fin (m + 1)) :=
    {p ∈ Finset.univ ×ˢ Finset.univ | p.1 < p.2}
  have hpairs_sum : ∀ Z : Config (m + 1),
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i < j then P (Z i) (Z j) else 0) =
        ∑ p ∈ pairs, P (Z p.1) (Z p.2) := by
    intro Z
    dsimp only [pairs]
    rw [Finset.sum_filter]
    rw [Finset.sum_product]
  have hB : ∀ Z : Config (m + 1), pairKernelAverage P Z =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairs, P (Z p.1) (Z p.2) := by
    intro Z
    rw [pairKernelAverage, hpairs_sum Z]
  have hsq : ∀ Z : Config (m + 1),
      (pairKernelAverage P Z) ^ 2 =
        ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
          ∑ p ∈ pairs, ∑ q ∈ pairs,
            P (Z p.1) (Z p.2) * P (Z q.1) (Z q.2) := by
    intro Z
    calc
      (pairKernelAverage P Z) ^ 2
          = ((((m + 1 : ℕ) : ℝ)⁻¹)) ^ 2 *
              (∑ p ∈ pairs, P (Z p.1) (Z p.2)) ^ 2 := by
              rw [hB Z, mul_pow]
      _ = ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
              ((∑ p ∈ pairs, P (Z p.1) (Z p.2)) *
                (∑ q ∈ pairs, P (Z q.1) (Z q.2))) := by
              rw [inv_pow]; congr 1; exact sq _
      _ = ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
              ∑ p ∈ pairs, ∑ q ∈ pairs,
                P (Z p.1) (Z p.2) * P (Z q.1) (Z q.2) := by
              rw [Finset.sum_mul_sum]
  have hterm_int (p q : Fin (m + 1) × Fin (m + 1))
      (hp : p ∈ pairs) (hq : q ∈ pairs) :
      ∫ Z : Config (m + 1),
          P (Z p.1) (Z p.2) * P (Z q.1) (Z q.2)
          ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
        if q = p then kernelHSSq μ P else 0 := by
    have hp' : p.1 < p.2 := by
      simpa [pairs] using hp
    have hq' : q.1 < q.2 := by
      simpa [pairs] using hq
    have h := integral_eval_pair_mul_of_lt (μ := μ) (P := P)
      hP_meas hP_bdd hP_centre hp' hq'
    rw [h]
    by_cases hpq : q = p
    · subst q
      simp
    · have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) := by
        rintro ⟨h1, h2⟩
        exact hpq (Prod.ext h1.symm h2.symm)
      rw [ite_eq_right hne, ite_eq_right hpq]
  have h_int_sum :
      ∫ Z : Config (m + 1), (∑ p ∈ pairs, ∑ q ∈ pairs,
          P (Z p.1) (Z p.2) * P (Z q.1) (Z q.2))
          ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
        ∑ p ∈ pairs, ∑ q ∈ pairs,
          ∫ Z : Config (m + 1),
            P (Z p.1) (Z p.2) * P (Z q.1) (Z q.2)
            ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [integral_finsetSum]
      intro q hq
      exact integrable_pair_eval_mul hP_meas hP_bdd p.1 p.2 q.1 q.2
    · intro p hp
      exact integrable_finsetSum pairs
        (fun q hq => integrable_pair_eval_mul hP_meas hP_bdd p.1 p.2 q.1 q.2)
  have hmain : ∫ Z : Config (m + 1), (pairKernelAverage P Z) ^ 2
        ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
      (((m + 1 : ℕ) : ℝ) - 1) *
          kernelHSSq μ P / (2 * (m + 1 : ℕ)) := by
   calc
    ∫ Z : Config (m + 1), (pairKernelAverage P Z) ^ 2
        ∂(Measure.pi fun _ : Fin (m + 1) => μ)
        = ∫ Z : Config (m + 1),
            ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
              (∑ p ∈ pairs, ∑ q ∈ pairs,
                P (Z p.1) (Z p.2) * P (Z q.1) (Z q.2))
            ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
            simp_rw [hsq]
    _ = ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
          ∫ Z : Config (m + 1),
            (∑ p ∈ pairs, ∑ q ∈ pairs,
              P (Z p.1) (Z p.2) * P (Z q.1) (Z q.2))
            ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
            rw [integral_const_mul]
    _ = ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
          ∑ p ∈ pairs, ∑ q ∈ pairs,
            ∫ Z : Config (m + 1),
              P (Z p.1) (Z p.2) * P (Z q.1) (Z q.2)
              ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
            rw [h_int_sum]
    _ = ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
          ∑ p ∈ pairs, kernelHSSq μ P := by
            congr 1
            apply Finset.sum_congr rfl
            intro p hp
            calc
              ∑ q ∈ pairs,
                  ∫ Z : Config (m + 1),
                    P (Z p.1) (Z p.2) * P (Z q.1) (Z q.2)
                    ∂(Measure.pi fun _ : Fin (m + 1) => μ)
                  = ∑ q ∈ pairs,
                      (if q = p then kernelHSSq μ P else 0) := by
                    apply Finset.sum_congr rfl
                    intro q hq
                    exact hterm_int p q hp hq
              _ = kernelHSSq μ P := by simp [hp]
    _ = ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
          ((pairs.card : ℕ) : ℝ) * kernelHSSq μ P := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
    _ = (((m + 1 : ℕ) : ℝ) - 1) *
          kernelHSSq μ P / (2 * (m + 1 : ℕ)) := by
            have hcard : pairs.card = (m + 1).choose 2 := by
              simpa [pairs] using
                (Finset.card_product_filter_lt
                  (s := (Finset.univ : Finset (Fin (m + 1)))))
            rw [hcard, Nat.cast_choose_two ℝ]
            have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            field_simp [hpos.ne']

  simpa [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hmain

end RieszChaos
