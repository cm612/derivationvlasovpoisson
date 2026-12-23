module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Infra.Schatten

/-!
# Schatten bounds for the linearised generator (`lem:schatten`)

This module states Lemma 6 (`lem:schatten`) of
`Coulomb-subcritical-rev1.tex`, TeX 475–482.  The propagator-only data are
chosen under `eq:base` for the full range `1 < α ≤ 2`; unlike the Gaussian
process data, they contain no spectral Hilbert–Schmidt assertion, which would
be invalid at the Coulomb endpoint.

The `S₄` and Hilbert–Schmidt witnesses are explicit parameters of the norm
bounds, so every `schatten4Norm` and `hsNorm` is well-formed.  One constant,
depending only on the base profile and time horizon, bounds the generator
uniformly on `[0,T+1]` and both remainders by `t²` on `[0,T]`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace

namespace RieszChaos

/-- The first remainder `U_t^*U_t-I+J_t` of `lem:schatten`. -/
noncomputable def schattenAdjointRemainder {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData α T f) (t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  A_t D.Ufam t + J_t D.Tfam t

/-- The second remainder `U_tU_t^*-I+J_t` of `lem:schatten`. -/
noncomputable def schattenCovarianceRemainder {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData α T f) (t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  Sigma_t D.Ufam t - 1 + J_t D.Tfam t

/-- Lemma 6 (`lem:schatten`) of `Coulomb-subcritical-rev1.tex`, TeX 475–482.

Under `eq:base` and `1 < α ≤ 2`, there are a uniform `S₄` proof and bound for
the pulled-back generator `T_s`, and Hilbert–Schmidt proofs for
`U_t^*U_t-I+J_t` and `U_tU_t^*-I+J_t`, whose summed Hilbert–Schmidt norms are
at most `C t²`.  The chosen data are the actual Vlasov frame and linearised
propagator, not additional operator hypotheses. -/
theorem lemma_schatten {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : BaseProfile α T f) :
    let hα : IsRieszExponent α := ⟨hα1, hα2.trans_lt (by norm_num)⟩
    let D : LinearisedPropagatorData α T f := chosenLinearisedPropagatorData hα hbase
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ (hT : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s))
      (hR : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IsHilbertSchmidt (schattenAdjointRemainder D t) ∧
        IsHilbertSchmidt (schattenCovarianceRemainder D t))
      (hJ : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IntervalIntegrable (fun s : ℝ => b_s D.Tfam s) volume 0 t)
      (C : ℝ), 0 ≤ C ∧
        (∀ s hs, schatten4Norm (D.Tfam s) (hT s hs) ≤ C) ∧
        (∀ t ht, hsNorm (schattenAdjointRemainder D t) (hR t ht).1 +
          hsNorm (schattenCovarianceRemainder D t) (hR t ht).2 ≤ C * t ^ 2) := by
  sorry

end RieszChaos
