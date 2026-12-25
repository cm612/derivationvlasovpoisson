module

public import RieszChaos.Loss.TubesDefs
public import RieszChaos.Proofs.TbFinal

/-!
# The lemma of the logarithmic loss (`lemma_tubes`)

The definitions, the test families and the algebra of the three operators are in `Loss/TubesDefs.lean`;
the proof is in `Proofs/Tb*.lean`, ending with `Proofs/TbFinal.lean`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace BigOperators MatrixOrder Matrix ENNReal

namespace RieszChaos

/-- Lemma 13 (`lem:tubes`) of `Coulomb-subcritical-rev1.tex`, TeX 2325–2335.

In the Coulomb setting `α = 2` of TeX 2274–2292 and under the finite-`C²`
path-loss profile assumptions of TeX 2274–2276 (positivity, bounded
Lipschitz field/score, and uniform rapid decay of `f_s` and its first two
phase derivatives; encoded by `PathLossProfile T f`, with `BaseProfile`
only as a special case), for any sufficiently large integer `m` there is an
orthonormal family `(φ_a)_{1 ≤ a ≤ l}` of centred tests (zero `f_0`-mean)
with `l ≲ m^6` and `‖φ_a‖_{C_b^j} ≲_j m^{3+j}` such that for each of the
three operators `D_t = -J_t`, `U_t U_t^* - I`, `U_t^* U_t - I`,
`∑_{a,b} |⟨φ_a, D_t φ_b⟩|² ≥ c t log m` for all `m^{-1/2} ≤ t ≤ t_*`.

The propagator input `D : LinearisedPropagatorData 2 T f` is kept separate
from the profile predicate.  The constants `m0, c, t_*, C6, Cj` are quantified
outside `∀ m`, so they are independent of `m` and of the family; `m0 ≥ 2` and
`m0^{-1/2} ≤ t_*` make the quantified time interval nonempty.  The proof
(`Proofs/Tb*.lean`) uses the encounter lower bound `eq:encounter` (TeX 2342–2346). -/
theorem lemma_tubes {T : ℝ} {f : ℝ → Phase → ℝ}
    (hprofile : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ (m0 : ℕ) (c tStar C6 : ℝ) (Cj : ℕ → ℝ),
      2 ≤ m0 ∧ 0 < c ∧ 0 < tStar ∧ tStar ≤ T ∧
      tubeStartTime m0 ≤ tStar ∧ 0 < C6 ∧ (∀ j : ℕ, 0 < Cj j) ∧
      ∀ m : ℕ, m0 ≤ m →
        ∃ (l : ℕ) (φ : Fin l → Phase → ℝ)
          (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
          (l : ℝ) ≤ C6 * (m : ℝ) ^ 6 ∧
          Orthonormal ℝ
            (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) ∧
          (∀ j : ℕ, ∀ a : Fin l,
            tubeCbNorm j (φ a) ≤ ENNReal.ofReal (Cj j * (m : ℝ) ^ (3 + j))) ∧
          ∀ (choice : TubeOperatorChoice) (t : ℝ),
            tubeStartTime m ≤ t → t ≤ tStar →
            c * t * Real.log (m : ℝ) ≤
              tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice t)
                (fun a : Fin l =>
                  centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) :=
  lemma_tubes_proof hprofile D

end RieszChaos
