module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Infra.Schatten

/-!
# Definitions for the Schatten bounds (`lem:schatten`, TeX 475–482)

The two remainders of Lemma 6, separated from the statement so that proof files can import them.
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

end RieszChaos
