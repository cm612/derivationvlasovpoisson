module

public import RieszChaos.Soft.GaussianApprox
public import RieszChaos.Infra.Concentration
public import RieszChaos.Infra.TV

/-!
# Fraction-of-particles total-variation formula `eq:softTV` (B19)

This module records the third conclusion of Theorem 19, `eq:softTV`
(TeX 3029–3033):

`‖F_t^{(k)} - (f_t^d)^{⊗k}‖_TV = 2 Φ((k/N) √(ℓ β(t)/2)) - 1 + o(1)`

uniformly in `0 ≤ t ≤ T` and `1 ≤ k ≤ N`, where `Φ` is the standard normal
distribution function (`RieszChaos.Concentration.standardNormalCDF`) and
`F_t^{(k)}` is the `k`-particle marginal of the regularised particle law.

The `o(1)` is formalised in the uniform `ε`-form
`SoftUniformTVFormula`: for every `ε > 0`, eventually in `N`, for all
`t ∈ [0,T]` and all `1 ≤ k ≤ N`, the absolute difference between the
total-variation distance and the normal expression is at most `ε`.  This
avoids the empty-set convention of `sSup` at `N = 0` and is equivalent to
uniform convergence to zero.

The bounds `-1 ≤ softTVMainTerm ≤ 1` are proved from the corresponding
bounds on `Φ`; the analytic convergence is the open node `theorem_soft`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace RieszChaos

/-- The main normal term `2 Φ((k/N) √(ℓ_N β(t)/2)) - 1` of `eq:softTV`
(TeX 3030–3031). -/
noncomputable def softTVMainTerm (σ : ℝ) (β : ℝ → ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  2 * RieszChaos.Concentration.standardNormalCDF
      (((k : ℝ) / (N : ℝ)) * Real.sqrt (softLogScale σ N * β t / 2)) - 1

lemma softTVMainTerm_nonneg_le {σ : ℝ} {β : ℝ → ℝ} {N k : ℕ} {t : ℝ} :
    -1 ≤ softTVMainTerm σ β N k t ∧ softTVMainTerm σ β N k t ≤ 1 := by
  unfold softTVMainTerm
  have h0 := RieszChaos.Concentration.standardNormalCDF_nonneg
    (((k : ℝ) / (N : ℝ)) * Real.sqrt (softLogScale σ N * β t / 2))
  have h1 := RieszChaos.Concentration.standardNormalCDF_le_one
    (((k : ℝ) / (N : ℝ)) * Real.sqrt (softLogScale σ N * β t / 2))
  constructor <;> linarith

lemma abs_softTVMainTerm_le_one {σ : ℝ} {β : ℝ → ℝ} {N k : ℕ} {t : ℝ} :
    |softTVMainTerm σ β N k t| ≤ 1 := by
  have h := softTVMainTerm_nonneg_le (σ := σ) (β := β) (N := N) (k := k) (t := t)
  exact abs_le.mpr h

/-- The pointwise `eq:softTV` error: absolute difference between the
marginal total-variation distance and `softTVMainTerm`. -/
noncomputable def softTVError (σ : ℝ) (β : ℝ → ℝ) {N : ℕ}
    (S : ℝ → Config N → Config N) (fin : Phase → ℝ)
    (fd : ℝ → Phase → ℝ) (t : ℝ) (k : ℕ) (hk : k ≤ N) : ℝ :=
  |tvDistPaper (marginalLaw S fin t k hk) (productLaw fd t k) -
    softTVMainTerm σ β N k t|


/-- The pointwise `eq:softTV` error is at most `2` whenever both laws on
the `k`-particle configuration space are probability measures: the TV
distance lies in `[0,1]` and the normal term in `[-1,1]`. -/
lemma softTVError_le_two {σ : ℝ} {β : ℝ → ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} {fin : Phase → ℝ}
    {fd : ℝ → Phase → ℝ} {t : ℝ} {k : ℕ} {hk : k ≤ N}
    [IsProbabilityMeasure (marginalLaw S fin t k hk)]
    [IsProbabilityMeasure (productLaw fd t k)] :
    softTVError σ β S fin fd t k hk ≤ 2 := by
  unfold softTVError
  have hA0 : 0 ≤ tvDistPaper (marginalLaw S fin t k hk) (productLaw fd t k) :=
    tvDistPaper_nonneg _ _
  have hA1 : tvDistPaper (marginalLaw S fin t k hk) (productLaw fd t k) ≤ 1 :=
    tvDistPaper_le_one _ _
  have hM := abs_softTVMainTerm_le_one (σ := σ) (β := β) (N := N) (k := k) (t := t)
  rw [abs_le] at hM
  exact abs_le.mpr ⟨by linarith [hM.2], by linarith [hM.1]⟩

/-- The uniform `o(1)` assertion of `eq:softTV` (TeX 3029–3033): for every
`ε > 0`, eventually in `N`, for every `t ∈ [0,T]` and every `k` with
`1 ≤ k ≤ N`, the `eq:softTV` error is at most `ε`. -/
def SoftUniformTVFormula (σ : ℝ) (β : ℝ → ℝ) (T : ℝ)
    (fin : Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ softTimeInterval T,
    ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k → softTVError σ β (S N) fin (fd N) t k hk ≤ ε

/-- Equivalent eventual bound with the absolute difference written out. -/
lemma softUniformTVFormula_iff (σ : ℝ) (β : ℝ → ℝ) (T : ℝ)
    (fin : Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) :
    SoftUniformTVFormula σ β T fin fd S ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ softTimeInterval T,
        ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
          |tvDistPaper (marginalLaw (S N) fin t k hk) (productLaw (fd N) t k) -
            softTVMainTerm σ β N k t| ≤ ε := by
  rfl

/-- The same uniform assertion with the quantifier order
`∀ᶠ N, ∀ ε > 0` is *not* what is used; the paper fixes `ε` first.  This
lemma just restates the definition in a form convenient for composition. -/
lemma SoftUniformTVFormula.eventually
    {σ : ℝ} {β : ℝ → ℝ} {T : ℝ} {fin : Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} {S : (N : ℕ) → ℝ → Config N → Config N}
    (h : SoftUniformTVFormula σ β T fin fd S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ softTimeInterval T,
      ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k → softTVError σ β (S N) fin (fd N) t k hk ≤ ε :=
  h ε hε

end RieszChaos
