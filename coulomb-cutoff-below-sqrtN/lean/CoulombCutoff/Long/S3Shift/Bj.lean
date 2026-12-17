module

public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Long.S3Shift.Two
public import CoulombCutoff.Infra.Probability.Norms

/-!
# Row norms of `b = B + J`: `eq:bj` (rev3 §3.2)

Realises `eq:bj` of rev3 (L983-989, R3.3.5; node B.3.5): with `b_{ik} = B_{ik} + J_{ik}`,
`N ‖b‖_{row,1} ≾ m²`, `N² ‖b‖²_{row,2} ≾ m³/ε²`, `N² ‖B‖²_{row,2} ≾ m`. Route: spatial
integration and `eq:two` ("e.g. integrate `m² (ε + |s - s'|)^{-3}` on `[0, m]²` for `J²`").

Lean form: row norms are taken with respect to `μ = μ_t = g_t dz` of the *pair kernels*
`bPair + jPair`, `bPair` (functions of two phase points). A row norm is "a norm in one variable
uniformly in the other, in both orientations" (L802-803): both `B` and `J` are symmetric in the
two points (they depend on `|R_{-s}|` only), so the orientation does not matter and Stage A's
`rowNorm` (`L²`, `sup_z ‖H(z, ·)‖_{L²(μ)}`) serves for `row,2`; `rowNormOne` is the `L¹`
analogue (`sup_z ∫ |H(z, z')| dμ(z')`, in `ℝ≥0∞`). The bounds are deterministic (no exceptional
set); `≾` is `C_σ L^σ` for each `σ > 0` (D16); `N ≥ N₀(σ)`; `t ∈ [0, T]`; `Cb > 0` arbitrary.

Main declarations: `rowNormOne`, `bj_row_bounds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- `‖H‖_{row,1} = sup_z ∫ |H(z, z')| dμ(z')` in `ℝ≥0∞` (rev3 L802-803; B.3.5). -/
noncomputable def rowNormOne {α : Type*} [MeasurableSpace α] (μ : Measure α) (H : α → α → ℝ) :
    ℝ≥0∞ :=
  ⨆ z, ∫⁻ z', ‖H z z'‖ₑ ∂μ

/-- **`eq:bj`** (rev3 L983-989, R3.3.5; B.3.5). -/
theorem bj_row_bounds :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      (let c' := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       let μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
       let B := c'.bPair Cb (cutoffScale β N) N (mLong β κ N) t
       let b := fun z z' => B z z' + c'.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z'
       (N : ℝ≥0∞) * rowNormOne μ b ≤ ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N ^ 2) ∧
       (N : ℝ≥0∞) ^ 2 * rowNorm μ b ^ 2 ≤
         ENNReal.ofReal (Cσ * lScale N ^ σ * (mLong β κ N ^ 3 / cutoffScale β N ^ 2)) ∧
       (N : ℝ≥0∞) ^ 2 * rowNorm μ B ^ 2 ≤ ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N)) := by
  sorry

end CoulombCutoff
