module

public import CoulombCutoff.Long.S3Shift.RowsB
public import CoulombCutoff.Long.S3Shift.Defs

/-!
# The change of velocities is well posed: `eq:inverse` (rev3 §3.2)

Realises `eq:inverse` of rev3 (L1000-1016, R3.3.7; node B.3.7): `Z̃ = (x_i, ṽ_i)` with
`ṽ_i = v_i + d_i(Z̃)`; "to define it also off the good set, multiply `d_i` by
`χ(m max_j B_j^+(Z)/(c ε))` where `B^+` is a smooth majorant of `B` with enlarged support";
for `c` small relative to `c_1` the map is a contraction into the ball
`max_i |ṽ_i - v_i| ≤ c_1 ε/m` (Lipschitz constant `O(c)` whenever the cutoff is non-zero); on
`eq:rowsB` with enlarged majorants the cutoff is one, `max_i |ṽ_i - v_i| ≾ m M_1 ≪ η`, and
`eq:occ` persists.

Reading (Q16, `B^+` is not explicit): `bPlusPair` of B.3.3; the cutoff factor
`shiftCutoff c ... Z` is evaluated at the original point `Z` (so that it is a constant factor in the
fixed point problem; "the enlarged majorants at `Z` control those at `Z̃`"), and
`IsVelocityChange ... Z Z̃` is the fixed point relation
`x̃_i = x_i`, `ṽ_i = v_i + shiftCutoff(Z) · d_i(Z̃)`.
`velocityChange_exists` states, with the quantifier order of the paper ("choose `c` sufficiently
small", "if `c_1` is small", "taking `c` small compared with `c_1`"): there are thresholds `c₁⁰, θ > 0`
such that for every `c_1 ∈ (0, c₁⁰]` and every `c ∈ (0, θ c_1]`, (i) for `N ≥ N₀` and every `Z` the
relation has a unique solution in the ball `max_i |ṽ_i - v_i| ≤ c_1 ε/m`; (ii) there are `σ₀ > 0`
and `K_d` (chosen before `c_1, c`) such that for `σ ∈ (0, σ₀]`, every constant `C_σ` and `N ≥ N₀`,
on the good set (`eq:occ` and `B^+_i(Z) ≤ C_σ L^σ m M_1` for all `i`) the cutoff is one, the
shift is `≤ K_d C_σ L^σ m M_1` (`≾ m M_1`) and `≤ η` (`≪ η`), and
`OccupationCondition β C₁ (K C₂)` persists, `K` an absolute constant (the enlargement of "`eq:occ`
persists", L1016). The restriction `σ ≤ σ₀` is what makes `L^σ m M_1 ≪ η` (G14); the constant
`C_σ` of the good set is universally quantified, so the hypothesis is not at the prover's choice.
Differs from the paper: the measurability and (local) Lipschitz properties of `Z ↦ Z̃` that the
paper asserts (L1509-1511) are stated in §4 (`ADiffStatement`, B.4.15), for the map `Z ↦ Z̃`
determined by (i).

Main declarations: `shiftCutoff`, `IsVelocityChange`, `velocityChange_exists`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The cutoff factor `χ(m max_j B_j^+(Z)/(c ε))` multiplying `d` (rev3 L1005-1006; B.3.7). -/
noncomputable def shiftCutoff (c : AvgCtx) (Cb ε cc : ℝ) {N : ℕ} (m t : ℝ) (Z : Config N) : ℝ :=
  c.χ (m * (⨆ j, c.bPlusRow Cb ε m t Z j) / (cc * ε))

/-- `Z̃` is a solution of `ṽ_i = v_i + shiftCutoff(Z) d_i(Z̃)`, `x̃_i = x_i` (rev3 `eq:inverse`,
L1001-1006; B.3.7). -/
def IsVelocityChange (c : AvgCtx) (Kε : Pos → Pos) (Cb ε cc : ℝ) {N : ℕ} (m t : ℝ)
    (Z Zt : Config N) : Prop :=
  ∀ i, (Zt i).1 = (Z i).1 ∧
    (Zt i).2 = (Z i).2 + shiftCutoff c Cb ε cc m t Z • velocityShift c Kε m t Zt i

/-- **Well-posedness of the change of velocities** (rev3 L1000-1016, R3.3.7; B.3.7); see the module
docstring for the quantifier order. -/
theorem velocityChange_exists :
    ∃ K : ℝ, 0 < K ∧
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ c₁₀ θ σ₀ Kd : ℝ, 0 < c₁₀ ∧ 0 < θ ∧ 0 < σ₀ ∧
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
      (∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase,
        LongSolution ω T β c fin f φ → ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos,
        IsCutoffKernel ω (cutoffScale β N) C₀ Kε → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
          ∃! Zt : Config N, (∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ c₁ * cutoffScale β N / mLong β κ N) ∧
            IsVelocityChange (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε Cb
              (cutoffScale β N) cc (mLong β κ N) t Z Zt) ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ Cσ : ℝ, ∃ N₀ : ℕ,
        ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase,
        LongSolution ω T β c fin f φ → ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos,
        IsCutoffKernel ω (cutoffScale β N) C₀ Kε → ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ C₁ C₂ : ℝ, ∀ Z Zt : Config N, OccupationCondition β C₁ C₂ Z →
          (∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusRow Cb
            (cutoffScale β N) (mLong β κ N) t Z i ≤ Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)) →
          (∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ c₁ * cutoffScale β N / mLong β κ N) →
          IsVelocityChange (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε Cb
            (cutoffScale β N) cc (mLong β κ N) t Z Zt →
            shiftCutoff (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb
                (cutoffScale β N) cc (mLong β κ N) t Z = 1 ∧
            (∀ i, ‖(Zt i).2 - (Z i).2‖ ≤
              Kd * Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)) ∧
            (∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ etaScale β N) ∧
            OccupationCondition β C₁ (K * C₂) Zt := by
  sorry

end CoulombCutoff
