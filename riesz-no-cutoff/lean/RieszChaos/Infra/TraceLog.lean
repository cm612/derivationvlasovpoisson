module

public import RieszChaos.Infra.Schatten
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Trace-log functional `m(A)` for Hilbert--Schmidt operators

This module implements the spectral foundations of the trace-log functional
`m(A) = (1/2) tr(A - log (I + A))` used in `Coulomb-subcritical-rev1.tex`
(TeX 184–194 and TeX 530–532).

## Main definitions

* `IsStrictlyPositive T`: strict positivity of the quadratic form of `T`, used
  for `I + A` (TeX 189–192, 530–533).
* `HasSpectralResolution A`: an explicit spectral resolution of a real bounded
  operator `A` by a Hilbert basis `b`, real eigenvalues `λ i` with
  `A (b i) = λ i • b i`, `∑ i, (λ i)^2 < ∞`, and `1 + λ i > 0` for all `i`.
  This assumes only the Hilbert--Schmidt condition on the eigenvalues; `A`
  itself is not assumed trace-class (TeX 184–194).
* `spectralLogMass res`: the spectral series
  `(1/2) ∑ i, (λ i - log (1 + λ i))` computed on a resolution (TeX 189–192).
* `m A`: the chosen scalar `m(A)`, defined by choosing a spectral resolution
  when one exists; it equals `spectralLogMass res` for every resolution `res`
  by `m_eq_spectralLogMass` (TeX 189–192). The fallback value `0` outside the
  existence locus is the same total-function convention as `tsum`; all
  theorems are stated under explicit resolution or existence hypotheses.
* `spectralLogTerm_eq_integral`: the scalar integral representation
  `t - log (1 + t) = ∫_0^1 r t² (1 + r t)⁻¹ dr` of TeX 530–532.

The module also proves absolute summability of the eigenvalue series of
`A - log (I + A)` along any spectral resolution
(`HasSpectralResolution.summable_abs_logTerm`), which is the trace-class
statement in diagonal form, and provides non-vacuity examples for the zero
operator (`m_zero`) and nonzero rank-one operators (`m_rankOne_self`,
`m_rankOne_self_pos`).

## Proof status

Both `exists_hasSpectralResolution` and `spectralLogMass_eq_of_resolution`
are proved. The resolution existence uses the compact self-adjoint spectral
theorem; independence follows by comparing finite nonzero eigenspaces and
summing by eigenvalue fibres.

No other declarations in this module use `sorry`; all remaining proofs use
standard axioms only.
-/

@[expose] public section

namespace RieszChaos

open Filter MeasureTheory
open scoped Topology
open scoped InnerProduct InnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `T` is strictly positive in quadratic form if `⟪T x, x⟫ > 0` for every nonzero
`x`. This is the positivity condition on `I + A` needed so that `log (I + A)`
is defined in TeX 189–192 and TeX 530–533. -/
def IsStrictlyPositive (T : E →L[ℝ] E) : Prop :=
  ∀ x : E, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ

/-- A real bounded operator `A` on a real Hilbert space admits a spectral resolution
if there are a Hilbert basis `b` of `E` and real eigenvalues `λ i` with
`A (b i) = λ i • b i`, `∑ i, (λ i)^2 < ∞`, and `1 + λ i > 0` for every `i`.
This is the eigenbasis datum underlying the spectral series for `m(A)` in
TeX 184–194. It does not assume that `A` is trace-class; only `(λ i)^2` is
summable. -/
structure HasSpectralResolution (A : E →L[ℝ] E) where
  /-- Index type of the Hilbert basis, in the same universe as the space.
  (TeX 184–194.) -/
  ι : Type u
  /-- Hilbert basis of the space. (TeX 184–194.) -/
  b : HilbertBasis ι ℝ E
  /-- Real eigenvalues of `A`. (TeX 184–194.) -/
  lam : ι → ℝ
  /-- Eigenvector relation `A (b i) = lam i • b i`. (TeX 184–194.) -/
  eigen : ∀ i, A (b i) = lam i • b i
  /-- Square-summability of the eigenvalues (Hilbert–Schmidt condition).
  (TeX 184–194.) -/
  summable_sq : Summable fun i => (lam i) ^ 2
  /-- Positivity of `I + A` on the eigenbasis. (TeX 189–192.) -/
  one_add_pos : ∀ i, 0 < 1 + lam i

/-! ### Elementary bounds for the scalar spectral energy `t - log (1 + t)` (TeX 189–192) -/

/-- The scalar spectral energy `t - log (1 + t)` is nonnegative for `t > -1`.
(TeX 189–192.) -/
lemma spectralLogTerm_nonneg {t : ℝ} (ht : -1 < t) :
    0 ≤ t - Real.log (1 + t) := by
  linarith [Real.log_one_add_le_self ht]

/-- For `t ≥ 0`, the scalar spectral energy is bounded by `t²`.
(TeX 189–192.) -/
lemma spectralLogTerm_le_sq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t - Real.log (1 + t) ≤ t ^ 2 := by
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + t by linarith)
  have h1 : t - (1 - (1 + t)⁻¹) = t ^ 2 / (1 + t) := by
    field_simp [show (1 + t) ≠ 0 by linarith]
    ring
  have h' : t - Real.log (1 + t) ≤ t ^ 2 / (1 + t) := by linarith
  have hden : 1 ≤ 1 + t := by linarith
  have hdiv : t ^ 2 / (1 + t) ≤ t ^ 2 := div_le_self (sq_nonneg t) hden
  exact h'.trans hdiv

/-- For `0 < u ≤ 1/2`, the scalar spectral energy at `-u` is bounded by `2u²`.
(TeX 189–192.) -/
lemma spectralLogTerm_le_two_mul_sq_of_neg {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    -u - Real.log (1 - u) ≤ 2 * u ^ 2 := by
  have h1u : 0 < 1 - u := by linarith
  have hlog : -Real.log (1 - u) = Real.log ((1 - u)⁻¹) := by
    rw [Real.log_inv]
  have hle : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  have hupper : (1 - u)⁻¹ - 1 = u / (1 - u) := by
    field_simp [ne_of_gt h1u]; ring
  have hval : -u + u / (1 - u) = u ^ 2 / (1 - u) := by
    field_simp [ne_of_gt h1u]; ring
  have hbound : -u - Real.log (1 - u) ≤ u ^ 2 / (1 - u) := by
    have : -u - Real.log (1 - u) = -u + Real.log ((1 - u)⁻¹) := by linarith
    rw [this, ← hval]
    linarith
  have hden : (1 / 2 : ℝ) ≤ 1 - u := by linarith
  have hfrac : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by
    rw [div_le_iff₀ h1u]
    nlinarith [sq_nonneg u]
  exact hbound.trans hfrac

/-- For `t > -1` with `|t| ≤ 1/2`, the scalar spectral energy satisfies the
quadratic bound `|t - log (1 + t)| ≤ 2 t²`. (TeX 189–192.) -/
lemma abs_spectralLogTerm_le_two_mul_sq {t : ℝ} (ht : -1 < t) (habs : |t| ≤ 1 / 2) :
    |t - Real.log (1 + t)| ≤ 2 * t ^ 2 := by
  rw [abs_of_nonneg (spectralLogTerm_nonneg ht)]
  rcases le_or_gt 0 t with ht0 | htneg
  · have h1 := spectralLogTerm_le_sq_of_nonneg ht0
    nlinarith [sq_nonneg t]
  · have hnegabs : |t| = -t := abs_of_neg htneg
    rw [hnegabs] at habs
    obtain ⟨u, rfl⟩ : ∃ u : ℝ, t = -u := ⟨-t, by ring⟩
    have hu0 : 0 < u := by linarith
    have hu1 : u ≤ 1 / 2 := by linarith
    have h := spectralLogTerm_le_two_mul_sq_of_neg hu0 hu1
    have h' : -u - Real.log (1 + -u) = -u - Real.log (1 - u) := by ring_nf
    rw [h']
    simpa using h

/-- Scalar integral representation of the spectral energy, from TeX 530–532:
for `t > -1`,
`t - log (1 + t) = ∫_0^1 r t² (1 + r t)⁻¹ dr`.
This is the eigenvalue-wise form of `A - log (I + A) = ∫_0^1 r A² (I + r A)⁻¹ dr`.
(TeX 530–532.) -/
lemma spectralLogTerm_eq_integral {t : ℝ} (ht : -1 < t) :
    t - Real.log (1 + t) = ∫ r in (0 : ℝ)..1, r * t ^ 2 / (1 + r * t) := by
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => r * t - Real.log (1 + r * t))
        (r * t ^ 2 / (1 + r * t)) r := by
    intro r hr
    have hr' : 0 ≤ r ∧ r ≤ 1 := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      exact hr
    have hden : 0 < 1 + r * t := by
      rcases le_or_gt 0 t with ht0 | htneg
      · nlinarith [mul_nonneg hr'.1 ht0]
      · nlinarith [mul_nonneg (show 0 ≤ 1 - r by linarith) (show 0 ≤ -t by linarith)]
    have h1 : HasDerivAt (fun r : ℝ => 1 + r * t) t r := by
      simpa using ((hasDerivAt_id r).mul_const t).const_add 1
    have h2 : HasDerivAt (fun r : ℝ => Real.log (1 + r * t)) (t / (1 + r * t)) r := by
      simpa [div_eq_mul_inv] using h1.log (ne_of_gt hden)
    have h3 : HasDerivAt (fun r : ℝ => r * t) t r := by
      simpa using (hasDerivAt_id r).mul_const t
    convert h3.sub h2 using 1
    field_simp [ne_of_gt hden]
    ring
  have hint : IntervalIntegrable (fun r : ℝ => r * t ^ 2 / (1 + r * t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuous_id.mul continuous_const).continuousOn
    · exact (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    · intro r hr
      change 1 + r * t ≠ 0
      have hr' : 0 ≤ r ∧ r ≤ 1 := hr
      have hpos : 0 < 1 + r * t := by
        rcases le_or_gt 0 t with ht0 | htneg
        · nlinarith [mul_nonneg hr'.1 ht0]
        · nlinarith [mul_nonneg (show 0 ≤ 1 - r by linarith) (show 0 ≤ -t by linarith)]
      exact ne_of_gt hpos
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun r : ℝ => r * t - Real.log (1 + r * t))
    (f' := fun r : ℝ => r * t ^ 2 / (1 + r * t)) hderiv hint
  rw [h]
  norm_num

namespace HasSpectralResolution

variable {A : E →L[ℝ] E}

/-- Each scalar term `λ i - log (1 + λ i)` of a spectral resolution is
nonnegative. (TeX 189–192.) -/
lemma term_nonneg (res : HasSpectralResolution A) (i : res.ι) :
    0 ≤ res.lam i - Real.log (1 + res.lam i) :=
  spectralLogTerm_nonneg (by linarith [res.one_add_pos i])

/-- The spectral series `∑ i, (λ i - log (1 + λ i))` of a spectral resolution is
summable. Only square-summability of `λ` is used, not summability of `λ` itself.
(TeX 189–192.) -/
lemma summable_logTerm (res : HasSpectralResolution A) :
    Summable fun i => res.lam i - Real.log (1 + res.lam i) := by
  have h2 : Tendsto (fun i => (res.lam i) ^ 2) cofinite (𝓝 0) :=
    res.summable_sq.tendsto_cofinite_zero
  have hsqrt : Tendsto (fun i => Real.sqrt ((res.lam i) ^ 2)) cofinite (𝓝 0) := by
    simpa using h2.sqrt
  have ht : Tendsto (fun i => |res.lam i|) cofinite (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hsqrt
  have hev : ∀ᶠ i in cofinite, |res.lam i| ≤ 1 / 2 :=
    ht.eventually_le_const (by norm_num)
  refine Summable.of_norm_bounded_eventually (g := fun i => 2 * (res.lam i) ^ 2)
    (res.summable_sq.mul_left 2) ?_
  filter_upwards [hev] with i hi
  have hbound : |res.lam i - Real.log (1 + res.lam i)| ≤ 2 * (res.lam i) ^ 2 := by
    have ht' : -1 < res.lam i := by linarith [res.one_add_pos i]
    exact abs_spectralLogTerm_le_two_mul_sq ht' hi
  simpa [Real.norm_eq_abs] using hbound

/-- The spectral eigenvalues of `A - log (I + A)` are absolutely summable along
a spectral resolution, even though the eigenvalues of `A` itself need not be.
This is the trace-class statement for `A - log (I + A)` in diagonal form
(TeX 189–192, 530–532). -/
lemma summable_abs_logTerm (res : HasSpectralResolution A) :
    Summable fun i => |res.lam i - Real.log (1 + res.lam i)| :=
  (res.summable_logTerm).abs

end HasSpectralResolution

/-- The spectral scalar `m(A) = (1/2) ∑ i, (λ i - log (1 + λ i))` evaluated on
a spectral resolution `res` of `A`. (TeX 189–192.) -/
noncomputable def spectralLogMass {A : E →L[ℝ] E} (res : HasSpectralResolution A) : ℝ :=
  (1 / 2) * ∑' i, (res.lam i - Real.log (1 + res.lam i))

section SpectralResolutionAux

variable {ι : Type*}

private lemma norm_sq_finset_sum_orthonormal_specRes {v : ι → E} (hv : Orthonormal ℝ v)
    (s : Finset ι) (c : ι → ℝ) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Orthonormal.inner_sum hv c c s]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [show ((starRingEnd ℝ) (c i)) = c i by simp]
  ring

private lemma norm_sq_sub_finset_proj_specRes (b : HilbertBasis ι ℝ E) (s : Finset ι) (y : E) :
    ‖y - ∑ i ∈ s, ⟪b i, y⟫_ℝ • b i‖ ^ 2
      = ∑' i : {i : ι // i ∉ s}, ‖⟪b i, y⟫_ℝ‖ ^ 2 := by
  set p : E := ∑ i ∈ s, ⟪b i, y⟫_ℝ • b i with hp
  have hpn : ‖p‖ ^ 2 = ∑ i ∈ s, ‖⟪b i, y⟫_ℝ‖ ^ 2 := by
    rw [hp, norm_sq_finset_sum_orthonormal_specRes b.orthonormal]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Real.norm_eq_abs, sq_abs]
  have hpy : ⟪p, y⟫_ℝ = ∑ i ∈ s, ‖⟪b i, y⟫_ℝ‖ ^ 2 := by
    rw [hp, sum_inner]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [Real.norm_eq_abs, sq_abs]
    ring
  have hpp : ⟪p, p⟫_ℝ = ∑ i ∈ s, ‖⟪b i, y⟫_ℝ‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hpn]
  have horth : ⟪p, y - p⟫_ℝ = 0 := by
    rw [inner_sub_right, hpy, hpp, sub_self]
  have hdecomp : ‖y‖ ^ 2 = ‖y - p‖ ^ 2 + ‖p‖ ^ 2 := by
    have hzero : ⟪y - p, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (x := y - p) (y := p) hzero
    have h2 : (y - p) + p = y := sub_add_cancel y p
    rw [h2] at h
    calc ‖y‖ ^ 2 = ‖y‖ * ‖y‖ := by ring
      _ = ‖y - p‖ * ‖y - p‖ + ‖p‖ * ‖p‖ := h
      _ = ‖y - p‖ ^ 2 + ‖p‖ ^ 2 := by ring
  have hpar := b.hasSum_norm_inner_sq y
  have hsplit := hpar.summable.sum_add_tsum_compl (s := s)
  have htot : ∑' i, ‖⟪b i, y⟫_ℝ‖ ^ 2 = ‖y‖ ^ 2 := b.tsum_norm_inner_sq y
  rw [htot] at hsplit
  have hcomp : ∑' i : {i : ι // i ∉ s}, ‖⟪b i, y⟫_ℝ‖ ^ 2
      = ‖y‖ ^ 2 - ∑ i ∈ s, ‖⟪b i, y⟫_ℝ‖ ^ 2 := by
    have hsplit' : ∑ i ∈ s, ‖⟪b i, y⟫_ℝ‖ ^ 2 +
        ∑' i : {i : ι // i ∉ s}, ‖⟪b i, y⟫_ℝ‖ ^ 2 = ‖y‖ ^ 2 := hsplit
    linarith
  rw [hcomp, hdecomp, hpn]
  ring


private lemma isCompactOperator_rankOne_specRes (x y : E) :
    IsCompactOperator (⇑(InnerProductSpace.rankOne ℝ x y)) := by
  have hinner : IsCompactOperator (⇑(innerSL ℝ y)) :=
    isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ y)
  have hEq : InnerProductSpace.rankOne ℝ x y =
      (ContinuousLinearMap.toSpanSingleton ℝ x).comp (innerSL ℝ y) := by
    ext z
    simp [InnerProductSpace.rankOne_apply, ContinuousLinearMap.toSpanSingleton_apply]
  rw [hEq]
  exact hinner.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ x)

private noncomputable def projFinset_specRes (b : HilbertBasis ι ℝ E) (s : Finset ι) : E →L[ℝ] E :=
  ∑ i ∈ s, InnerProductSpace.rankOne ℝ (b i) (b i)

private lemma projFinset_specRes_apply (b : HilbertBasis ι ℝ E) (s : Finset ι) (x : E) :
    projFinset_specRes b s x = ∑ i ∈ s, ⟪b i, x⟫_ℝ • b i := by
  simp [projFinset_specRes, InnerProductSpace.rankOne_apply]

private lemma isCompactOperator_projFinset_specRes [CompleteSpace E] (b : HilbertBasis ι ℝ E)
    (s : Finset ι) : IsCompactOperator (⇑(projFinset_specRes b s)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hzero : projFinset_specRes b ∅ = 0 := by simp [projFinset_specRes]
      rw [hzero]
      exact isCompactOperator_zero
  | insert a s ha ih =>
      have hsplit : projFinset_specRes b (insert a s) =
          InnerProductSpace.rankOne ℝ (b a) (b a) + projFinset_specRes b s := by
        simp [projFinset_specRes, Finset.sum_insert ha]
      rw [hsplit]
      simpa using (isCompactOperator_rankOne_specRes (b a) (b a)).add ih

private lemma isCompactOperator_of_isHilbertSchmidt_specRes [CompleteSpace E]
    {A : E →L[ℝ] E} (hA : IsHilbertSchmidt A) (hsa : IsSelfAdjoint A) :
    IsCompactOperator (⇑A) := by
  obtain ⟨w, b, hb⟩ := hA
  let P : Finset w → E →L[ℝ] E := fun F => (projFinset_specRes b F).comp A
  have hPtend : Tendsto P atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ F : Finset w,
        ‖P F - A‖ ≤ Real.sqrt (∑' i : {i : w // i ∉ F}, ‖A (b i)‖ ^ 2) := by
      intro F
      have htail_nonneg : 0 ≤ ∑' i : {i : w // i ∉ F}, ‖A (b i)‖ ^ 2 :=
        tsum_nonneg fun _ => sq_nonneg _
      apply ContinuousLinearMap.opNorm_le_bound
      · exact Real.sqrt_nonneg _
      · intro x
        have hPx : P F x = ∑ i ∈ F, ⟪b i, A x⟫_ℝ • b i := by
          simp [P, projFinset_specRes_apply]
        have hnorm : ‖(P F - A) x‖ = ‖A x - ∑ i ∈ F, ⟪b i, A x⟫_ℝ • b i‖ := by
          have hval : (P F - A) x = P F x - A x := rfl
          rw [hval, hPx, norm_sub_rev]
        rw [hnorm]
        have hsq := norm_sq_sub_finset_proj_specRes b F (A x)
        have hsym : (fun i : {i : w // i ∉ F} => ‖⟪b i, A x⟫_ℝ‖ ^ 2) =
            fun i : {i : w // i ∉ F} => ‖⟪A (b i), x⟫_ℝ‖ ^ 2 := by
          funext i
          have hs : ⟪A (b i), x⟫_ℝ = ⟪b i, A x⟫_ℝ := hsa.isSymmetric (b i) x
          rw [hs]
        rw [hsym] at hsq
        have hcs : ∀ i : {i : w // i ∉ F},
            ‖⟪A (b i), x⟫_ℝ‖ ^ 2 ≤ ‖A (b i)‖ ^ 2 * ‖x‖ ^ 2 := by
          intro i
          have h1 : ‖⟪A (b i), x⟫_ℝ‖ ≤ ‖A (b i)‖ * ‖x‖ := norm_inner_le_norm _ _
          calc ‖⟪A (b i), x⟫_ℝ‖ ^ 2 ≤ (‖A (b i)‖ * ‖x‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = ‖A (b i)‖ ^ 2 * ‖x‖ ^ 2 := by ring
        have hsumTail : Summable fun i : {i : w // i ∉ F} =>
            ‖A (b i)‖ ^ 2 * ‖x‖ ^ 2 :=
          (hb.subtype _).mul_right (‖x‖ ^ 2)
        have htail_lhs : Summable fun i : {i : w // i ∉ F} =>
            ‖⟪A (b i), x⟫_ℝ‖ ^ 2 :=
          Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hcs hsumTail
        have hle : ∑' i : {i : w // i ∉ F}, ‖⟪A (b i), x⟫_ℝ‖ ^ 2
            ≤ (∑' i : {i : w // i ∉ F}, ‖A (b i)‖ ^ 2) * ‖x‖ ^ 2 := by
          calc ∑' i : {i : w // i ∉ F}, ‖⟪A (b i), x⟫_ℝ‖ ^ 2
              ≤ ∑' i : {i : w // i ∉ F}, ‖A (b i)‖ ^ 2 * ‖x‖ ^ 2 :=
                htail_lhs.tsum_le_tsum hcs hsumTail
            _ = (∑' i : {i : w // i ∉ F}, ‖A (b i)‖ ^ 2) * ‖x‖ ^ 2 :=
                tsum_mul_right
        have hsq2 : ‖A x - ∑ i ∈ F, ⟪b i, A x⟫_ℝ • b i‖ ^ 2
            ≤ (Real.sqrt (∑' i : {i : w // i ∉ F}, ‖A (b i)‖ ^ 2) * ‖x‖) ^ 2 := by
          rw [hsq, mul_pow, Real.sq_sqrt htail_nonneg]
          exact hle
        exact le_of_sq_le_sq hsq2 (by positivity)
    have htend : Tendsto (fun F : Finset w =>
        Real.sqrt (∑' i : {i : w // i ∉ F}, ‖A (b i)‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_tsum_compl_atTop_zero (fun i : w => ‖A (b i)‖ ^ 2)).sqrt
    refine squeeze_zero (fun F => norm_nonneg _) hbound ?_
    simpa using htend
  refine isCompactOperator_of_tendsto hPtend (Eventually.of_forall ?_)
  intro F
  change IsCompactOperator (⇑(projFinset_specRes b F) ∘ ⇑A)
  exact (isCompactOperator_projFinset_specRes b F).comp_clm A


private lemma inner_eigenspace_eq_zero_specRes {A : E →L[ℝ] E} [CompleteSpace E] (hsa : IsSelfAdjoint A)
    {μ ν : ℝ} (hμν : μ ≠ ν) {x y : E}
    (hx : x ∈ Module.End.eigenspace (A : E →ₗ[ℝ] E) μ)
    (hy : y ∈ Module.End.eigenspace (A : E →ₗ[ℝ] E) ν) :
    ⟪x, y⟫_ℝ = 0 := by
  have hx' : (A : E →ₗ[ℝ] E) x = μ • x := Module.End.mem_eigenspace_iff.mp hx
  have hy' : (A : E →ₗ[ℝ] E) y = ν • y := Module.End.mem_eigenspace_iff.mp hy
  have h1 : ⟪(A : E →ₗ[ℝ] E) x, y⟫_ℝ = ⟪x, (A : E →ₗ[ℝ] E) y⟫_ℝ := hsa.isSymmetric x y
  rw [hx', hy', inner_smul_left, inner_smul_right] at h1
  simp only [RCLike.conj_to_real] at h1
  have h2 : (μ - ν) * ⟪x, y⟫_ℝ = 0 := by
    rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hμν)

private lemma summable_norm_apply_sq_of_basis_specRes {A : E →L[ℝ] E} [CompleteSpace E] (hsa : IsSelfAdjoint A)
    {ι' : Type*} {b : HilbertBasis ι ℝ E} (c : HilbertBasis ι' ℝ E)
    (hc : Summable fun j => ‖A (c j)‖ ^ 2) :
    Summable fun i => ‖A (b i)‖ ^ 2 := by
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, ‖A (b i)‖ ^ 2 ≤ ∑' j, ‖A (c j)‖ ^ 2 := by
    intro s
    calc ∑ i ∈ s, ‖A (b i)‖ ^ 2
        = ∑ i ∈ s, ∑' j, ‖⟪c j, A (b i)⟫_ℝ‖ ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact (c.tsum_norm_inner_sq (A (b i))).symm
      _ = ∑' j, ∑ i ∈ s, ‖⟪c j, A (b i)⟫_ℝ‖ ^ 2 := by
          exact (Summable.tsum_finsetSum (s := s)
            (f := fun i j => ‖⟪c j, A (b i)⟫_ℝ‖ ^ 2)
            (fun i _ => c.summable_norm_inner_sq (A (b i)))).symm
      _ ≤ ∑' j, ‖A (c j)‖ ^ 2 := by
          refine Real.tsum_le_of_sum_le (f := fun j : ι' =>
            ∑ i ∈ s, ‖⟪c j, A (b i)⟫_ℝ‖ ^ 2) ?_ ?_
          · intro j
            exact Finset.sum_nonneg fun i _ => sq_nonneg _
          · intro u
            calc ∑ j ∈ u, ∑ i ∈ s, ‖⟪c j, A (b i)⟫_ℝ‖ ^ 2
                = ∑ j ∈ u, ∑ i ∈ s, ‖⟪b i, A (c j)⟫_ℝ‖ ^ 2 := by
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  have h1 : ⟪c j, A (b i)⟫_ℝ = ⟪b i, A (c j)⟫_ℝ := by
                    rw [real_inner_comm]
                    exact hsa.isSymmetric (b i) (c j)
                  rw [h1]
              _ ≤ ∑ j ∈ u, ‖A (c j)‖ ^ 2 := by
                  refine Finset.sum_le_sum ?_
                  intro j hj
                  exact b.orthonormal.sum_inner_products_le (s := s) (A (c j))
              _ ≤ ∑' j, ‖A (c j)‖ ^ 2 := hc.sum_le_tsum u (fun _ _ => sq_nonneg _)
  exact summable_of_sum_le (fun i => sq_nonneg _) hfin


end SpectralResolutionAux

/-- Every self-adjoint Hilbert–Schmidt operator `A` on a real Hilbert space
with `I + A` strictly positive admits a spectral resolution in the sense of
`HasSpectralResolution`. The proof uses the spectral theorem for compact
self-adjoint operators; no resolution is assumed as a hypothesis.
(TeX 184–194.) -/
theorem exists_hasSpectralResolution (A : E →L[ℝ] E) [CompleteSpace E]
    (hA : IsHilbertSchmidt A) (hsa : IsSelfAdjoint A)
    (hpos : IsStrictlyPositive (1 + A)) :
    Nonempty (HasSpectralResolution A) := by
  classical
  let T : E →ₗ[ℝ] E := (A : E →ₗ[ℝ] E)
  let K : Submodule ℝ E := LinearMap.ker T
  have hcomp : IsCompactOperator (⇑A) :=
    isCompactOperator_of_isHilbertSchmidt_specRes hA hsa
  have hsymm : T.IsSymmetric := hsa.isSymmetric
  have hcompl : (⨆ μ, Module.End.eigenspace T μ)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcomp hsymm
  have hK_eig : Module.End.eigenspace T 0 = K := by
    ext x
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
    simp
  have hKclosed : IsClosed (K : Set E) := by
    simpa [K, T] using ContinuousLinearMap.isClosed_ker A
  haveI : CompleteSpace K := inferInstance
  obtain ⟨wK, bK, hbK⟩ := exists_hilbertBasis ℝ K
  let S : Type := {μ : ℝ // μ ≠ 0 ∧ Module.End.HasEigenvalue T μ}
  have hfind : ∀ μ : S, FiniteDimensional ℝ (Module.End.eigenspace T μ.1) :=
    fun μ => ContinuousLinearMap.finite_dimensional_eigenspace (T := A) hcomp μ.1 μ.2.1
  let eBasis : ∀ μ : S, OrthonormalBasis (Fin (Module.finrank ℝ (Module.End.eigenspace T μ.1))) ℝ
      (Module.End.eigenspace T μ.1) := fun μ => by
    haveI := hfind μ
    exact stdOrthonormalBasis ℝ _
  let ι : Type u := Sum wK (Σ μ : S, Fin (Module.finrank ℝ (Module.End.eigenspace T μ.1)))
  let v : ι → E := fun i =>
    match i with
    | Sum.inl j => ((bK j : K) : E)
    | Sum.inr p => ((eBasis p.1 p.2 : Module.End.eigenspace T p.1.1) : E)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      cases i with
      | inl a =>
          have h := orthonormal_iff_ite.mp bK.orthonormal a a
          rw [ite_eq_left rfl] at h
          exact (Submodule.coe_inner K (bK a) (bK a)).symm.trans h
      | inr p =>
          have h := orthonormal_iff_ite.mp (eBasis p.1).orthonormal p.2 p.2
          rw [ite_eq_left rfl] at h
          exact (Submodule.coe_inner _ (eBasis p.1 p.2) (eBasis p.1 p.2)).symm.trans h
    · rw [ite_eq_right hij]
      cases i with
      | inl a =>
          cases j with
          | inl a' =>
              have h := orthonormal_iff_ite.mp bK.orthonormal a a'
              have hne : a ≠ a' := by
                intro hEq; exact hij (by rw [hEq])
              rw [ite_eq_right hne] at h
              exact (Submodule.coe_inner K (bK a) (bK a')).symm.trans h
          | inr p =>
              refine inner_eigenspace_eq_zero_specRes hsa (Ne.symm p.1.2.1) ?_ (eBasis p.1 p.2).2
              change ((bK a : K) : E) ∈ Module.End.eigenspace T 0
              rw [hK_eig]
              exact (bK a).2
      | inr p =>
          cases j with
          | inl a' =>
              refine inner_eigenspace_eq_zero_specRes hsa p.1.2.1 (eBasis p.1 p.2).2 ?_
              change ((bK a' : K) : E) ∈ Module.End.eigenspace T 0
              rw [hK_eig]
              exact (bK a').2
          | inr q =>
              rcases p with ⟨μ, n⟩
              rcases q with ⟨ν, m⟩
              by_cases hμν : μ = ν
              · subst hμν
                have h := orthonormal_iff_ite.mp (eBasis μ).orthonormal n m
                have hnm : n ≠ m := by
                  intro hEq
                  exact hij (by simp [hEq])
                rw [ite_eq_right hnm] at h
                exact (Submodule.coe_inner _ (eBasis μ n) (eBasis μ m)).symm.trans h
              · have hμν' : μ.1 ≠ ν.1 := fun h => hμν (Subtype.ext h)
                exact inner_eigenspace_eq_zero_specRes hsa hμν' (eBasis μ n).2 (eBasis ν m).2
  -- dense span
  have horth : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz_v : ∀ i : ι, ⟪v i, z⟫_ℝ = 0 := by
      intro i
      have hmem : v i ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.subset_span ⟨i, rfl⟩
      exact (Submodule.mem_orthogonal _ z).mp hz (v i) hmem
    have hzK : z ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hxK
      let xK : K := ⟨x, hxK⟩
      let φ : K →L[ℝ] ℝ := (innerSL ℝ z).comp K.subtypeL
      have hφ : φ xK = ⟪z, x⟫_ℝ := by
        simp [φ, xK]
      have hφi : ∀ i : wK, φ (bK i) = 0 := by
        intro i
        have h0 : ⟪((bK i : K) : E), z⟫_ℝ = 0 := hz_v (Sum.inl i)
        have hφeq : φ (bK i) = ⟪z, ((bK i : K) : E)⟫_ℝ := by
          simp [φ]
        rw [hφeq, real_inner_comm]
        exact h0
      have hsum := (bK.hasSum_repr xK).mapL φ
      have hterm : (fun i => φ (bK.repr xK i • bK i)) = fun _ : wK => (0 : ℝ) := by
        funext i
        rw [map_smul, hφi i, smul_zero]
      rw [hterm] at hsum
      have hzero : φ xK = 0 := hsum.unique hasSum_zero
      rw [hφ] at hzero
      rw [real_inner_comm]
      exact hzero
    have hz_eig : ∀ μ : ℝ, z ∈ (Module.End.eigenspace T μ)ᗮ := by
      intro μ
      rw [Submodule.mem_orthogonal]
      intro x hx
      by_cases hμ0 : μ = 0
      · subst hμ0
        rw [hK_eig] at hx
        exact (Submodule.mem_orthogonal K z).mp hzK x hx
      · by_cases hμe : Module.End.HasEigenvalue T μ
        · let μS : S := ⟨μ, hμ0, hμe⟩
          let xS : Module.End.eigenspace T μ := ⟨x, hx⟩
          have hbasis_orth : ∀ n, ⟪((eBasis μS n : Module.End.eigenspace T μ) : E), z⟫_ℝ = 0 := by
            intro n
            exact hz_v (Sum.inr ⟨μS, n⟩)
          have hrepr := (eBasis μS).sum_repr xS
          have hx_eq : x = ((xS : Module.End.eigenspace T μ) : E) := rfl
          rw [hx_eq]
          conv_lhs => rw [← hrepr]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
          rw [sum_inner]
          refine Finset.sum_eq_zero ?_
          intro n hn
          rw [inner_smul_left]
          simp only [RCLike.conj_to_real]
          rw [hbasis_orth n, mul_zero]
        · have hbot : Module.End.eigenspace T μ = ⊥ := not_not.mp hμe
          rw [hbot] at hx
          rw [Submodule.mem_bot] at hx
          simp [hx]
    have hz_all : z ∈ ⨅ μ : ℝ, (Module.End.eigenspace T μ)ᗮ := by
      rw [Submodule.mem_iInf]
      exact hz_eig
    rw [Submodule.iInf_orthogonal] at hz_all
    rw [hcompl] at hz_all
    simpa using hz_all
  let b : HilbertBasis ι ℝ E := HilbertBasis.mkOfOrthogonalEqBot hv horth
  have hb_coe : ⇑b = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv horth
  let lam : ι → ℝ := fun i =>
    match i with
    | Sum.inl _ => 0
    | Sum.inr p => p.1.1
  have heigen : ∀ i, A (b i) = lam i • b i := by
    intro i
    rw [hb_coe]
    cases i with
    | inl a =>
        have hmem : ((bK a : K) : E) ∈ K := (bK a).2
        have hker : T ((bK a : K) : E) = 0 := LinearMap.mem_ker.mp hmem
        change A ((bK a : K) : E) = (0 : ℝ) • ((bK a : K) : E)
        rw [zero_smul]
        exact hker
    | inr p =>
        have hmem : ((eBasis p.1 p.2 : Module.End.eigenspace T p.1.1) : E) ∈
            Module.End.eigenspace T p.1.1 := (eBasis p.1 p.2).2
        have he := Module.End.mem_eigenspace_iff.mp hmem
        change A ((eBasis p.1 p.2 : Module.End.eigenspace T p.1.1) : E)
          = p.1.1 • ((eBasis p.1 p.2 : Module.End.eigenspace T p.1.1) : E)
        exact he
  have hb_norm : ∀ i : ι, ‖b i‖ = 1 := fun i => b.orthonormal.norm_eq_one i
  have hsumm_norm : Summable fun i : ι => ‖A (b i)‖ ^ 2 :=
    summable_norm_apply_sq_of_basis_specRes hsa (hsBasis A hA) (hsBasis_summable A hA)
  have hlam_eq : (fun i : ι => (lam i) ^ 2) = fun i => ‖A (b i)‖ ^ 2 := by
    funext i
    rw [heigen i, norm_smul, hb_norm i, mul_one, Real.norm_eq_abs, sq_abs]
  have hsumm_sq : Summable fun i : ι => (lam i) ^ 2 := by
    rw [hlam_eq]
    exact hsumm_norm
  have hone_add_pos : ∀ i : ι, 0 < 1 + lam i := by
    intro i
    have hb_ne : b i ≠ 0 := by
      intro h
      have h1 := hb_norm i
      rw [h, norm_zero] at h1
      norm_num at h1
    have hposi := hpos (b i) hb_ne
    have h1 : (1 + A) (b i) = (1 + lam i) • b i := by
      change b i + A (b i) = (1 + lam i) • b i
      rw [heigen i, add_smul, one_smul]
    have hinner : ⟪(1 + A) (b i), b i⟫_ℝ = 1 + lam i := by
      rw [h1, inner_smul_left]
      simp only [RCLike.conj_to_real]
      rw [real_inner_self_eq_norm_sq, hb_norm i]
      ring
    linarith
  refine ⟨{
    ι := ι
    b := b
    lam := lam
    eigen := heigen
    summable_sq := hsumm_sq
    one_add_pos := hone_add_pos }⟩


section Helpers

/-- Two continuous linear maps out of a Hilbert space that agree on a Hilbert basis
are equal. -/
lemma clm_ext_of_hilbertBasis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (b : HilbertBasis ι ℝ E) (T S : E →L[ℝ] F)
    (h : ∀ i, T (b i) = S (b i)) : T = S := by
  have hker : (T - S).ker = ⊤ := by
    apply top_unique
    rw [← b.dense_span]
    refine Submodule.topologicalClosure_minimal (Submodule.span ℝ (Set.range b)) ?_
      (ContinuousLinearMap.isClosed_ker (T - S))
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simpa using sub_eq_zero.mpr (h i)
  ext x
  have hx : x ∈ (T - S).ker := by rw [hker]; trivial
  have hx' : T x - S x = 0 := by simpa using hx
  exact sub_eq_zero.mp hx'

namespace HasSpectralResolution

variable {A : E →L[ℝ] E}

/-- Diagonal coefficient formula: `⟪b i, A x⟫ = λ i ⟪b i, x⟫`. -/
lemma inner_b_apply (res : HasSpectralResolution A) (x : E) (i : res.ι) :
    ⟪res.b i, A x⟫_ℝ = res.lam i * ⟪res.b i, x⟫_ℝ := by
  let T : E →L[ℝ] ℝ := (innerSL ℝ (res.b i)).comp A
  let S : E →L[ℝ] ℝ := res.lam i • innerSL ℝ (res.b i)
  have hTS : T = S := by
    apply clm_ext_of_hilbertBasis res.b T S
    intro j
    change ⟪res.b i, A (res.b j)⟫_ℝ = res.lam i * ⟪res.b i, res.b j⟫_ℝ
    rw [res.eigen j, inner_smul_right]
    by_cases hij : i = j
    · subst j
      simp
    · have horth : ⟪res.b i, res.b j⟫_ℝ = 0 := res.b.orthonormal.inner_eq_zero hij
      simp [horth]
  exact congrArg (fun f : E →L[ℝ] ℝ => f x) hTS

/-- For `z ≠ 0`, the fibre of a spectral eigenvalue is finite. -/
lemma fiber_finite (res : HasSpectralResolution A) {z : ℝ} (hz : z ≠ 0) :
    {i : res.ι | res.lam i = z}.Finite := by
  let S : Set res.ι := {i | res.lam i = z}
  have hsumm : Summable (fun _ : S => z ^ 2) := by
    have h := res.summable_sq.subtype (fun i => res.lam i = z)
    refine h.congr ?_
    intro i
    have hi : res.lam (i : res.ι) = z := by simpa [S] using i.property
    change res.lam (i : res.ι) ^ 2 = z ^ 2
    rw [hi]
  have hfinU : (Set.univ : Set S).Finite :=
    Set.Finite.of_summable_const (sq_pos_of_ne_zero hz) hsumm
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hfinU)

/-- For `z ≠ 0`, the `z`-eigenspace is the span of the `z`-eigenbasis vectors. -/
lemma eigenspace_eq_span_fiber (res : HasSpectralResolution A) {z : ℝ} (hz : z ≠ 0) :
    Module.End.eigenspace A.toLinearMap z =
      Submodule.span ℝ
        (Set.range (fun i : {i : res.ι // res.lam i = z} => res.b (i : res.ι))) := by
  classical
  let S : Set res.ι := {i | res.lam i = z}
  have hfin : S.Finite := res.fiber_finite hz
  apply le_antisymm
  · intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    have hAx : A x = z • x := hx
    have hzero : ∀ i : res.ι, res.lam i ≠ z → (res.b.repr x) i = 0 := by
      intro i hiz
      have hdiag := res.inner_b_apply x i
      have h1 : ⟪res.b i, A x⟫_ℝ = z * ⟪res.b i, x⟫_ℝ := by
        rw [hAx, inner_smul_right]
      have hci : ⟪res.b i, x⟫_ℝ = 0 := by
        have hsub : (res.lam i - z) * ⟪res.b i, x⟫_ℝ = 0 := by
          rw [sub_mul]
          linarith
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hiz)
      rw [res.b.repr_apply_apply, hci]
    have hrepr := res.b.hasSum_repr x
    have hxsum : x = ∑ i ∈ hfin.toFinset, (res.b.repr x) i • res.b i := by
      calc x = ∑' i : res.ι, (res.b.repr x) i • res.b i := hrepr.tsum_eq.symm
        _ = ∑ i ∈ hfin.toFinset, (res.b.repr x) i • res.b i := by
          apply tsum_eq_sum
          intro i hi
          have hiz : res.lam i ≠ z := by
            intro h
            exact hi (hfin.mem_toFinset.mpr (by simpa [S] using h))
          rw [hzero i hiz, zero_smul]
    rw [hxsum]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨i, hfin.mem_toFinset.mp hi⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Module.End.mem_eigenspace_iff.mpr ?_
    change A (res.b (i : res.ι)) = z • res.b (i : res.ι)
    rw [res.eigen (i : res.ι), i.property]

/-- The cardinality of the `z`-eigenvalue fibre equals the dimension of the `z`-eigenspace. -/
lemma natCard_fiber_eq_finrank (res : HasSpectralResolution A) {z : ℝ} (hz : z ≠ 0) :
    Nat.card {i : res.ι // res.lam i = z} =
      Module.finrank ℝ (Module.End.eigenspace A.toLinearMap z) := by
  classical
  have hfin : {i : res.ι | res.lam i = z}.Finite := res.fiber_finite hz
  let _ : Fintype {i : res.ι // res.lam i = z} := hfin.fintype
  rw [Nat.card_eq_fintype_card]
  have hli : LinearIndependent ℝ
      (fun i : {i : res.ι // res.lam i = z} => res.b (i : res.ι)) :=
    res.b.orthonormal.linearIndependent.comp
      (Subtype.val : {i : res.ι // res.lam i = z} → res.ι) Subtype.val_injective
  have h := finrank_span_eq_card hli
  rw [res.eigenspace_eq_span_fiber hz]
  exact h.symm

end HasSpectralResolution

/-- Cardinality of the `z`-eigenvalue fibre is independent of the spectral resolution. -/
lemma natCard_fiber_eq_of_resolution {A : E →L[ℝ] E}
    (res₁ res₂ : HasSpectralResolution A) {z : ℝ} (hz : z ≠ 0) :
    Nat.card {i : res₁.ι // res₁.lam i = z} =
      Nat.card {j : res₂.ι // res₂.lam j = z} := by
  rw [res₁.natCard_fiber_eq_finrank hz, res₂.natCard_fiber_eq_finrank hz]

namespace HasSpectralResolution

variable {A : E →L[ℝ] E}

/-- The fibre sum of the scalar spectral energy at `z` is `0` at `z = 0` and
multiplicity times the scalar value otherwise. -/
lemma tsum_fiber_logTerm (res : HasSpectralResolution A) (z : ℝ) :
    (∑' i : {i : res.ι // res.lam i = z},
        (res.lam i - Real.log (1 + res.lam i))) =
      if z = 0 then 0 else
        (Nat.card {i : res.ι // res.lam i = z} : ℝ) * (z - Real.log (1 + z)) := by
  classical
  by_cases hz : z = 0
  · subst z
    simp only [↓reduceIte]
    have hzero : ∀ i : {i : res.ι // res.lam i = 0},
        (res.lam i - Real.log (1 + res.lam i)) = 0 := by
      intro i
      rw [i.property]
      norm_num
    rw [tsum_congr hzero]
    simp
  · rw [ite_eq_right hz]
    have hfin : {i : res.ι | res.lam i = z}.Finite := res.fiber_finite hz
    let _ : Fintype {i : res.ι // res.lam i = z} := hfin.fintype
    rw [tsum_fintype]
    calc (∑ i : {i : res.ι // res.lam i = z},
            (res.lam i - Real.log (1 + res.lam i)))
        = ∑ _i : {i : res.ι // res.lam i = z},
            (z - Real.log (1 + z)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [i.property]
      _ = Fintype.card {i : res.ι // res.lam i = z} •
            (z - Real.log (1 + z)) := Finset.sum_const _
      _ = (Nat.card {i : res.ι // res.lam i = z} : ℝ) *
            (z - Real.log (1 + z)) := by
          rw [nsmul_eq_mul, ← Nat.card_eq_fintype_card]

end HasSpectralResolution

/-- **Basis/eigenvalue independence of the spectral series `m(A)`.**
The spectral series does not depend on the chosen Hilbert basis / spectral resolution. -/
theorem spectralLogMass_eq_of_resolution {A : E →L[ℝ] E}
    (res₁ res₂ : HasSpectralResolution A) :
    spectralLogMass res₁ = spectralLogMass res₂ := by
  classical
  unfold spectralLogMass
  have hsum1 : Summable
      (fun i => res₁.lam i - Real.log (1 + res₁.lam i)) := res₁.summable_logTerm
  have hsum2 : Summable
      (fun j => res₂.lam j - Real.log (1 + res₂.lam j)) := res₂.summable_logTerm
  have hf1 := hsum1.hasSum.tsum_fiberwise (fun i => res₁.lam i)
  have hf2 := hsum2.hasSum.tsum_fiberwise (fun j => res₂.lam j)
  have hfun : (fun z : ℝ => ∑' i : ((fun i => res₁.lam i) ⁻¹' {z}),
        (res₁.lam i - Real.log (1 + res₁.lam i))) =
      (fun z : ℝ => ∑' j : ((fun j => res₂.lam j) ⁻¹' {z}),
        (res₂.lam j - Real.log (1 + res₂.lam j))) := by
    funext z
    by_cases hz : z = 0
    · subst z
      have hzero1 : ∀ i : ((fun i => res₁.lam i) ⁻¹' {0}),
          (res₁.lam i - Real.log (1 + res₁.lam i)) = 0 := by
        intro i
        have hi : res₁.lam (i : res₁.ι) = 0 := by
          have h := i.property
          rw [Set.mem_preimage, Set.mem_singleton_iff] at h
          exact h
        rw [hi]
        norm_num
      have hzero2 : ∀ j : ((fun j => res₂.lam j) ⁻¹' {0}),
          (res₂.lam j - Real.log (1 + res₂.lam j)) = 0 := by
        intro j
        have hj : res₂.lam (j : res₂.ι) = 0 := by
          have h := j.property
          rw [Set.mem_preimage, Set.mem_singleton_iff] at h
          exact h
        rw [hj]
        norm_num
      rw [tsum_congr hzero1, tsum_congr hzero2]
      simp
    · have hpre1 : ∀ i : res₁.ι,
          i ∈ (fun i => res₁.lam i) ⁻¹' {z} ↔ res₁.lam i = z := by
        intro i; simp
      have hpre2 : ∀ j : res₂.ι,
          j ∈ (fun j => res₂.lam j) ⁻¹' {z} ↔ res₂.lam j = z := by
        intro j; simp
      rw [tsum_congr_subtype
        (fun i : res₁.ι => res₁.lam i - Real.log (1 + res₁.lam i)) hpre1]
      rw [tsum_congr_subtype
        (fun j : res₂.ι => res₂.lam j - Real.log (1 + res₂.lam j)) hpre2]
      rw [res₁.tsum_fiber_logTerm z, res₂.tsum_fiber_logTerm z]
      simp only [ite_eq_right hz]
      rw [natCard_fiber_eq_of_resolution res₁ res₂ hz]
  have hsum_eq :
      (∑' i, (res₁.lam i - Real.log (1 + res₁.lam i))) =
      (∑' j, (res₂.lam j - Real.log (1 + res₂.lam j))) := by
    calc (∑' i, (res₁.lam i - Real.log (1 + res₁.lam i)))
        = ∑' z : ℝ, ∑' i : ((fun i => res₁.lam i) ⁻¹' {z}),
            (res₁.lam i - Real.log (1 + res₁.lam i)) := hf1.tsum_eq.symm
      _ = ∑' z : ℝ, ∑' j : ((fun j => res₂.lam j) ⁻¹' {z}),
            (res₂.lam j - Real.log (1 + res₂.lam j)) := by rw [hfun]
      _ = ∑' j, (res₂.lam j - Real.log (1 + res₂.lam j)) := hf2.tsum_eq
  rw [hsum_eq]

end Helpers
/-- The chosen scalar `m(A)` of TeX 189–192, defined from the spectral series
`(1/2) ∑ i, (λ i - log (1 + λ i))` by choosing a spectral resolution when one
exists. By `exists_hasSpectralResolution` this applies to every self-adjoint
Hilbert–Schmidt `A` with `I + A` strictly positive, and by
`spectralLogMass_eq_of_resolution` the value is independent of the resolution.
Outside the existence locus it takes the total-convention value `0` (as with
`tsum`), and every theorem below is stated under an explicit resolution or
existence hypothesis. (TeX 189–192.) -/
noncomputable def m (A : E →L[ℝ] E) : ℝ := by
  classical
  exact if h : Nonempty (HasSpectralResolution A) then
    spectralLogMass (Classical.choice h)
  else 0

/-- Under a spectral resolution, `m(A)` equals the spectral series
`(1/2) ∑ i, (λ i - log (1 + λ i))`. (TeX 189–192.) -/
theorem m_eq_spectralLogMass {A : E →L[ℝ] E} (res : HasSpectralResolution A) :
    m A = spectralLogMass res := by
  classical
  rw [m, dite_eq_left ⟨res⟩]
  exact spectralLogMass_eq_of_resolution (Classical.choice ⟨res⟩) res

/-! ### Non-vacuity examples (TeX 184–194) -/

/-- The zero operator admits a spectral resolution in any Hilbert basis, with
all eigenvalues zero. (TeX 184–192.) -/
noncomputable def hasSpectralResolution_zero [CompleteSpace E] :
    HasSpectralResolution (0 : E →L[ℝ] E) := by
  let h := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  let w : Set E := Classical.choose h
  have hw : ∃ b : HilbertBasis w ℝ E, ⇑b = ((↑) : w → E) :=
    Classical.choose_spec h
  let b : HilbertBasis w ℝ E := Classical.choose hw
  exact
    { ι := w
      b := b
      lam := fun _ => 0
      eigen := by intro i; simp
      summable_sq := by simp
      one_add_pos := by intro i; norm_num }

/-- The Hilbert–Schmidt zero operator `0` has `m(0) = 0`. (TeX 189–192.) -/
theorem m_zero [CompleteSpace E] : m (0 : E →L[ℝ] E) = 0 := by
  classical
  rw [m_eq_spectralLogMass (hasSpectralResolution_zero (E := E))]
  simp [spectralLogMass, hasSpectralResolution_zero]

/-- The identity operator is strictly positive (TeX 189–192), so
`IsStrictlyPositive` is non-vacuous. -/
theorem exists_isStrictlyPositive :
    ∃ T : E →L[ℝ] E, IsStrictlyPositive T := by
  refine ⟨1, ?_⟩
  intro x hx
  have hx2 : 0 < ⟪x, x⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hx) 2
  simpa using hx2

/-- The zero operator has a spectral resolution (TeX 184–192), so
`HasSpectralResolution` is non-vacuous. -/
theorem exists_hasSpectralResolution_zero [CompleteSpace E] :
    ∃ A : E →L[ℝ] E, Nonempty (HasSpectralResolution A) :=
  ⟨0, ⟨hasSpectralResolution_zero⟩⟩

/-- Witness data for the rank-one spectral resolution: a spectral resolution of
`rankOne ℝ x x` together with the unique index `i₀` carrying the nonzero
eigenvalue `‖x‖²`. (TeX 184–192.) -/
structure RankOneSpectralWitness [CompleteSpace E] (x : E) (hx : x ≠ 0) where
  /-- The spectral resolution of the rank-one operator. (TeX 184–192.) -/
  res : HasSpectralResolution (InnerProductSpace.rankOne ℝ x x)
  /-- The distinguished basis index with nonzero eigenvalue. (TeX 184–192.) -/
  i₀ : res.ι
  /-- The eigenvalue at `i₀` is `‖x‖²`. (TeX 184–192.) -/
  lam_i₀ : res.lam i₀ = ‖x‖ ^ 2
  /-- All other eigenvalues vanish. (TeX 184–192.) -/
  lam_eq_zero : ∀ i : res.ι, i ≠ i₀ → res.lam i = 0

/-- Every nonzero self-adjoint rank-one operator `rankOne ℝ x x` admits a
spectral resolution supported at one basis vector: extend the unit vector
`‖x‖⁻¹ • x` to a Hilbert basis, take eigenvalue `‖x‖²` on that vector and `0`
on its orthogonal complement. (TeX 184–192.) -/
noncomputable def rankOneSpectralWitness [CompleteSpace E] (x : E) (hx : x ≠ 0) :
    RankOneSpectralWitness x hx := by
  classical
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let u : E := (‖x‖⁻¹) • x
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    rw [inv_mul_cancel₀ hne]
  let s : Set E := {u}
  have hs : Orthonormal ℝ ((↑) : s → E) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    have hi : (i : E) = u := by
      rcases i with ⟨y, hy⟩
      simpa [s] using hy
    rw [hi, hu_norm]
  let he := hs.exists_hilbertBasis_extension
  let w : Set E := Classical.choose he
  have hw : ∃ b : HilbertBasis w ℝ E, s ⊆ w ∧ ⇑b = ((↑) : w → E) :=
    Classical.choose_spec he
  let b : HilbertBasis w ℝ E := Classical.choose hw
  have hspec := Classical.choose_spec hw
  have hsub : s ⊆ w := hspec.1
  have hb : ⇑b = ((↑) : w → E) := hspec.2
  have humem : u ∈ w := hsub (Set.mem_singleton u)
  let i₀ : w := ⟨u, humem⟩
  have hbi₀ : b i₀ = u := by
    change b i₀ = (i₀ : E)
    rw [hb]
  have hx_eq : x = ‖x‖ • u := by
    simp only [u, smul_smul]
    rw [mul_inv_cancel₀ hne, one_smul]
  let lam : w → ℝ := fun i => if i = i₀ then ‖x‖ ^ 2 else 0
  have heigen : ∀ i, InnerProductSpace.rankOne ℝ x x (b i) = lam i • b i := by
    intro i
    by_cases hi : i = i₀
    · subst i
      have hinner : ⟪x, b i₀⟫_ℝ = ‖x‖ := by
        rw [hbi₀]
        simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hne]
      have hstep : InnerProductSpace.rankOne ℝ x x (b i₀) = ‖x‖ • x := by
        rw [InnerProductSpace.rankOne_apply, hinner]
      rw [hstep, hbi₀]
      have hcoe : lam i₀ = ‖x‖ ^ 2 := by simp [lam]
      rw [hcoe]
      simp only [u, smul_smul]
      congr 1
      field_simp [hne]
    · have h0 : ⟪b i, b i₀⟫_ℝ = 0 := b.orthonormal.inner_eq_zero hi
      have h0u : ⟪b i, u⟫_ℝ = 0 := by
        rw [← hbi₀]
        exact h0
      have h0' : ⟪b i, x⟫_ℝ = 0 := by
        rw [hx_eq, inner_smul_right, h0u, mul_zero]
      have hsym : ⟪x, b i⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact h0'
      have hlam : lam i = 0 := by simp [lam, hi]
      rw [hlam, InnerProductSpace.rankOne_apply, hsym, zero_smul]
      simp
  have hsum : Summable fun i : w => (lam i) ^ 2 := by
    have hfun : (fun i : w => (lam i) ^ 2) =
        fun i => if i = i₀ then (‖x‖ ^ 2) ^ 2 else 0 := by
      funext i
      by_cases hi : i = i₀ <;> simp [lam, hi]
    rw [hfun]
    simpa using (hasSum_ite_eq i₀ ((‖x‖ ^ 2) ^ 2)).summable
  have hpos : ∀ i, 0 < 1 + lam i := by
    intro i
    by_cases hi : i = i₀
    · have hlam : lam i = ‖x‖ ^ 2 := by simp [lam, hi]
      rw [hlam]
      positivity
    · have hlam : lam i = 0 := by simp [lam, hi]
      rw [hlam]
      norm_num
  refine
    { res :=
        { ι := w
          b := b
          lam := lam
          eigen := heigen
          summable_sq := hsum
          one_add_pos := hpos }
      i₀ := i₀
      lam_i₀ := ?_
      lam_eq_zero := ?_ }
  · simp [lam]
  · intro i hi
    simp [lam, hi]

/-- Every nonzero self-adjoint rank-one operator `rankOne ℝ x x` admits a
spectral resolution. (TeX 184–192.) -/
noncomputable def hasSpectralResolution_rankOne_self [CompleteSpace E] (x : E) (hx : x ≠ 0) :
    HasSpectralResolution (InnerProductSpace.rankOne ℝ x x) :=
  (rankOneSpectralWitness x hx).res

/-- The spectral mass of a nonzero rank-one operator `rankOne ℝ x x` is
`(‖x‖² - log (1 + ‖x‖²)) / 2`, which is strictly positive. (TeX 189–192.) -/
theorem m_rankOne_self [CompleteSpace E] (x : E) (hx : x ≠ 0) :
    m (InnerProductSpace.rankOne ℝ x x) =
      (‖x‖ ^ 2 - Real.log (1 + ‖x‖ ^ 2)) / 2 := by
  classical
  let W := rankOneSpectralWitness x hx
  have hres : hasSpectralResolution_rankOne_self x hx = W.res := rfl
  rw [m_eq_spectralLogMass (hasSpectralResolution_rankOne_self x hx), hres]
  unfold spectralLogMass
  rw [tsum_eq_single W.i₀]
  · simp [W.lam_i₀]
    ring
  · intro i hi
    have h0 : W.res.lam i = 0 := W.lam_eq_zero i hi
    simp [h0]

/-- The spectral mass of a nonzero rank-one operator is strictly positive, so
the nonzero rank-one example is non-vacuous for `m` as well. (TeX 189–192.) -/
theorem m_rankOne_self_pos [CompleteSpace E] (x : E) (hx : x ≠ 0) :
    0 < m (InnerProductSpace.rankOne ℝ x x) := by
  rw [m_rankOne_self x hx]
  have hx2pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  have hlog : Real.log (1 + ‖x‖ ^ 2) < ‖x‖ ^ 2 := by
    have := Real.log_lt_sub_one_of_pos (show 0 < 1 + ‖x‖ ^ 2 by linarith)
      (show 1 + ‖x‖ ^ 2 ≠ 1 by linarith)
    linarith
  have hpos : 0 < ‖x‖ ^ 2 - Real.log (1 + ‖x‖ ^ 2) := by linarith
  linarith

/-- The positive scalar `I + 0` is strictly positive. (TeX 189–192, 530–533.) -/
theorem isStrictlyPositive_one_add_zero :
    IsStrictlyPositive ((1 : E →L[ℝ] E) + 0) := by
  intro x hx
  have hx2 : 0 < ⟪x, x⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hx) 2
  simpa using hx2

/-- For every `x`, the operator `I + rankOne ℝ x x` is strictly positive in
quadratic form. (TeX 189–192, 530–533.) -/
theorem isStrictlyPositive_one_add_rankOne_self (x : E) :
    IsStrictlyPositive ((1 : E →L[ℝ] E) + InnerProductSpace.rankOne ℝ x x) := by
  intro y hy
  have hy2 : 0 < ⟪y, y⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hy) 2
  have hrank : 0 ≤ ⟪InnerProductSpace.rankOne ℝ x x y, y⟫_ℝ := by
    have hsq : ⟪InnerProductSpace.rankOne ℝ x x y, y⟫_ℝ = (⟪x, y⟫_ℝ) ^ 2 := by
      rw [InnerProductSpace.rankOne_apply, inner_smul_left]
      simp
      ring
    rw [hsq]
    positivity
  have hsum : ((1 : E →L[ℝ] E) + InnerProductSpace.rankOne ℝ x x) y
      = y + InnerProductSpace.rankOne ℝ x x y := by simp
  rw [hsum, inner_add_left]
  linarith

end RieszChaos
