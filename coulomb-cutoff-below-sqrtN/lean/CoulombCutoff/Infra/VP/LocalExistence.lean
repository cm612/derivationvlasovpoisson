module

public import CoulombCutoff.Infra.VP.SolutionOn
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Infra.VP.LocalIteration

/-!
# Local existence

Realises local existence of classical solutions by iteration along characteristics (infrastructure
I5; node A.I5.2; Grass, Thm 4.2.1, cited at rev4 L277--279). For a short datum there is `δ > 0`
and a classical solution on `(-δ, δ)` with `f 0 = f_in`. The scheme: iterate
`f^{n+1} = f_in ∘ φ^n_{0,t}` with fields `E^n` of `ρ^n`, contraction in a weighted `C⁰` norm
(`ContractingWith`), uses A.I5.1, A.I4.1, A.I3.5.
Differs from the paper: stated on a two-sided time interval; `δ` may depend on the datum (not
claimed uniform here; the uniform version `vp_local_existence_uniform` has `δ = δ(ω, A, c)`).
Proof (harness/notes/A.I5.md): a short datum is a local datum (`IsShortDatum.isLocalDatum`), and
`vp_local_existence_uniform` (`Infra/VP/LocalIteration.lean`; iteration on densities, Hölder
chain of A.I4 for the iterates, Volterra convergence).
-/

@[expose] public section

namespace CoulombCutoff

/-- Local existence (A.I5.2): for a short datum there are `δ > 0` and a classical solution on
`(-δ, δ)` with `f 0 = f_in`. -/
theorem vp_local_existence {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {c M B : ℝ} {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ f : ℝ → Phase → ℝ,
      IsClassicalVPSolutionOn ω (Set.Ioo (-δ) δ) f ∧ f 0 = fin := by
  obtain ⟨A, hA⟩ := IsShortDatum.isLocalDatum c M B
  obtain ⟨δ, hδ, h⟩ := vp_local_existence_uniform hω A c
  obtain ⟨f, hf, hf0, -⟩ := h fin (hA fin hfin)
  exact ⟨δ, hδ, f, hf, hf0⟩

end CoulombCutoff
