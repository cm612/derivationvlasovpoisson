module

public import CoulombCutoff.Long.S2Law.Conventions

/-!
# The exponent inequalities `eq:largecost` and the occupation condition (rev3 §2.2)

Realises the parameter inequalities of rev3 §2.2 (`eq:largecost` and the displayed consequences,
L615-644; node B.2.11, R3.2.5) and the validity of the occupation condition `eq:occ` for the
independent characteristics (L656-663; D8, R3.2.6).

* `largecost_inequalities`: with `L = N^{1/42}`, `p = L^a`, `τ = L^{-γ}`, `m = L^{-e}`,
  `M = L^{2y}`, `M_1 = L^{max(a_*, 2y)}`, `A_* = L^{max(0, 9y/10-21/10) + 7κ}`, `ε = N^{-β}`,
  `η = (N ε)^{-1/2}`, for `β ∈ [1/2, 14/25]` and `0 < κ < 10^{-5}`:
  `N τ² m² A_* ≪ p`, `τ³ M/m ≪ p`, `m² M_1/ε ≪ 1`, `τ M A_* ≪ 1`,
  `(N² m³ ε² A_*⁴)⁻¹ ≪ p`, and `m M_1 ≪ η`, `m η ≪ ε`, `N m³ ≪ 1`, `m³/ε² ≪ p`, `p ≤ L^{5.2082}`.
  `A ≪ B` means `A ≲ L^{-c} B` for some `c > 0` (L624-625); since both sides are pure powers of
  `L ≥ 1`, the implicit constant is `1` and the statement holds for all `N ≥ 1`;
  `c` depends on `β, κ` (the paper: "strict inequalities between powers once `κ` is fixed",
  the margin is proportional to `κ`). The exponents are affine on each side of
  `y = 7/3` (L641-643), so the proof is a finite endpoint check (Q12);
* `occupation_prob_le`: for every ball factor `C₁ > 0` and `D > 0` there are `C₂` and `C_D` such
  that the independent characteristics `Z̄_i(t) = φ_{t,0}(Z_i(0))` satisfy `eq:occ`
  (`OccupationCondition β C₁ C₂`) simultaneously for all `t ∈ [0, T]` except on a set of
  `initialLaw`-(outer) measure `≤ C_D N^{-D}`.

Differs from the paper: for `occupation_prob_le` the paper's "we allow any fixed enlargements" is
read as the freedom of `C₁` (any fixed ball factor), with the implicit constant `C₂` depending on
`C₁` and `D`, and failure probability `C_D N^{-D}` for `N ≥ 2` (D6); the set is bounded as an
outer measure (D3); the dyadic `r ∈ [L^{-5}, 2]` of the paper is every real `r` in that range and
the centres are all `(x, v)` (`OccupationCondition`, B.1.12).

Main declarations: `largecost_inequalities`, `occupation_prob_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:largecost` and its consequences** (rev3 L627-644, R3.2.5; B.2.11): see the module
docstring; `≪` is `≤ L^{-c} ·` with a common `c > 0`. -/
theorem largecost_inequalities {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * tauLong β κ N ^ 2 * mLong β κ N ^ 2 * AStarLong β κ N ≤
          lScale N ^ (-c) * pLong β κ N ∧
      tauLong β κ N ^ 3 * MLong β N / mLong β κ N ≤ lScale N ^ (-c) * pLong β κ N ∧
      mLong β κ N ^ 2 * M1Long β N / cutoffScale β N ≤ lScale N ^ (-c) ∧
      tauLong β κ N * MLong β N * AStarLong β κ N ≤ lScale N ^ (-c) ∧
      ((N : ℝ) ^ 2 * mLong β κ N ^ 3 * cutoffScale β N ^ 2 * AStarLong β κ N ^ 4)⁻¹ ≤
          lScale N ^ (-c) * pLong β κ N ∧
      mLong β κ N * M1Long β N ≤ lScale N ^ (-c) * etaScale β N ∧
      mLong β κ N * etaScale β N ≤ lScale N ^ (-c) * cutoffScale β N ∧
      (N : ℝ) * mLong β κ N ^ 3 ≤ lScale N ^ (-c) ∧
      mLong β κ N ^ 3 / cutoffScale β N ^ 2 ≤ lScale N ^ (-c) * pLong β κ N ∧
      pLong β κ N ≤ lScale N ^ (5.2082 : ℝ) := by
  sorry

/-- **Validity of `eq:occ` for the independent characteristics** (rev3 L656-663, R3.2.6; B.2.11,
D8): for every `C₁, D > 0` there are `C₂, C_D` such that, outside an `initialLaw`-set of outer
measure `≤ C_D N^{-D}`, the points `φ_{t,0}(Z_i(0))` satisfy `OccupationCondition β C₁ C₂` for
all `t ∈ [0, T]` simultaneously. -/
theorem occupation_prob_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25),
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
    ∀ C₁ D : ℝ, 0 < C₁ → 0 < D → ∃ C₂ : ℝ, ∃ CD : ℝ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
    ∀ N : ℕ, 2 ≤ N →
      initialLaw fin N {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T,
          ¬ OccupationCondition β C₁ C₂ (fun i => φ t 0 (Z₀ i))} ≤
        ENNReal.ofReal (CD * (N : ℝ) ^ (-D)) := by
  sorry

end CoulombCutoff
