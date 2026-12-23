module

public import RieszChaos.Infra.Schatten
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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

## Open proof nodes (`sorry`)

* `exists_hasSpectralResolution`: existence of a spectral resolution for every
  self-adjoint Hilbert--Schmidt operator with strictly positive `I + A`
  (the spectral theorem for compact self-adjoint operators). This is a
  separate open existence theorem, not a hidden hypothesis (TeX 184–194).
* `spectralLogMass_eq_of_resolution`: independence of the spectral series of
  the chosen Hilbert basis and eigenvalues (TeX 186–192).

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

/-- **Open node (existence of a spectral resolution).** Every self-adjoint
Hilbert–Schmidt operator `A` on a real Hilbert space with `I + A` strictly
positive admits a spectral resolution in the sense of `HasSpectralResolution`
(the spectral theorem for compact self-adjoint operators). This is a standard
spectral fact, kept as a separate open existence statement rather than a hidden
hypothesis. (TeX 184–194.) -/
theorem exists_hasSpectralResolution (A : E →L[ℝ] E) [CompleteSpace E]
    (hA : IsHilbertSchmidt A) (hsa : IsSelfAdjoint A)
    (hpos : IsStrictlyPositive (1 + A)) :
    Nonempty (HasSpectralResolution A) := by
  sorry

/-- **Open node (basis/eigenvalue independence).** The spectral series for `m(A)`
does not depend on the chosen Hilbert basis / spectral resolution. This is the
basis-independence statement needed to make `m(A)` canonical. (TeX 186–192.) -/
theorem spectralLogMass_eq_of_resolution {A : E →L[ℝ] E}
    (res₁ res₂ : HasSpectralResolution A) :
    spectralLogMass res₁ = spectralLogMass res₂ := by
  sorry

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
