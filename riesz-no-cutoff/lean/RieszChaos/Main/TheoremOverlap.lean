module

public import RieszChaos.ProofsB.VarSup.OverlapConclusion
public import RieszChaos.Estimates.Micro
public import RieszChaos.Main.OverlapError
public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Infra.TV
public import RieszChaos.Infra.Asymptotics

/-!
# Overlap estimate at the Coulomb exponent (`theo:overlap`)

This module states Theorem 4 (`theo:overlap`, `eq:overlap`) of
`Coulomb-subcritical-rev1.tex`, TeX 225–233.

Under `hf : StrongProfile 2 T f` (`eq:base` and `eq:strong` at `α = 2`),
the theorem has exactly the quantifier order

`∀ ε > 0, ∃ C ≥ 0, ∀ N, ∀ S, IsRieszParticleFlow 2 S → ∀ s t, 0 ≤ s → s ≤ t → t ≤ T, ...`

so `C` may depend on `T`, `f` and `ε`, but is independent of `N`, of the
chosen flow `S`, and of `s, t`; in particular it is not quantified separately
for each `N`.  The measures are `particleLaw S (f s) (t - s)` for
`(S_{t-s})_# G_s`, where `G_s = f_s^{⊗N}` is `productLaw f s N`, and
`productLaw f t N` for `G_t = f_t^{⊗N}`.  The distance is the paper's
`‖·‖_TV = sup_A |P(A) - Q(A)|` (TeX 132), represented by `tvDistPaper`, not
Mathlib's unnormalised `MeasureTheory.tvDist`.

With `ω = coulombOmega = 19/400`, the right-hand side is
`C * N^ε * overlapError N (t - s)` with
`overlapError N τ = N^{-ω} + τ N^ω`.

No hypothesis of `lem:micro`, collision-freeness of sampled data, mass
conservation, or any other statement proved in the paper is added; flows are
specified solely through `IsRieszParticleFlow` (whose existence is the
separate node `exists_rieszParticleFlow`).  At `N = 0` the `Real.rpow`
conventions give `0^ε = 0` and `overlapError 0 τ = 0`, so the right-hand side
is `0`; both measures on the one-point space `Config 0` coincide with its
unique Dirac law (`tvDistPaper_particleLaw_productLaw_zero`), so this
harmless endpoint does not affect the `N → ∞` content.

The main result `theorem_overlap` is proved from `ProofsB.varSup_overlap`.

Main declarations: `overlapError`, `overlapError_zero`, `overlapError_nonneg`,
`overlapBound_zero`, `tvDistPaper_particleLaw_productLaw_zero`,
`theorem_overlap`.
-/

@[expose] public section

namespace RieszChaos

/-- Theorem 4 (`theo:overlap`, `eq:overlap`) of
`Coulomb-subcritical-rev1.tex`, TeX 225–233, at the Coulomb exponent
`α = 2` and `ω = coulombOmega = 19/400`.

The exact statement is: for every profile `f` satisfying `eq:base` and
`eq:strong` at `α = 2` (`hf : StrongProfile 2 T f`), every `ε > 0` admits a
nonnegative real `C`, independent of `N`, of the flow `S` and of `s, t`
(depending only on `T`, `f` and `ε`), such that for every `N : ℕ`, every
`S : ℝ → Config N → Config N` satisfying `IsRieszParticleFlow 2 S`, and all
real `0 ≤ s ≤ t ≤ T`,
`tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N) ≤
C * (N : ℝ)^ε * overlapError N (t - s)`.

Here the left measure is `(S_{t-s})_# G_s` (with `G_s = productLaw f s N`)
and the right measure is `G_t = f_t^{⊗N} = productLaw f t N`; `tvDistPaper`
is the paper's `sup_A |P(A) - Q(A)|` convention (TeX 132).  The quantifier
order `ε`, then `C`, then `N`, `S`, `s`, `t` is preserved; no separate
constant is chosen for each `N`, and no `lem:micro`, collision-freeness,
mass-conservation or other paper-proved hypothesis is added. -/
theorem theorem_overlap {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (S : ℝ → Config N → Config N),
        IsRieszParticleFlow 2 S →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
          tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N)
            ≤ C * (N : ℝ) ^ ε * overlapError N (t - s) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := ProofsB.varSup_overlap hf.toBaseProfile (lemma_micro_coulomb hf) ε hε
  refine ⟨C, hC, fun N S hS s t hs hst ht => ?_⟩
  by_cases hN : N = 0
  · subst hN
    rw [tvDistPaper_particleLaw_productLaw_zero S hS f s t, overlapError_zero]
    simp
  · exact h N (Nat.pos_of_ne_zero hN) S hS s t hs hst ht

end RieszChaos
