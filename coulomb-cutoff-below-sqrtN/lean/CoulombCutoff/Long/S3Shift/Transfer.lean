module

public import CoulombCutoff.Long.S3Shift.ExpLinear
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Transfer of exceptional sets through the change of variables (rev3 §3.3)

Realises the last paragraph of rev3 §3 (L1069-1071, R3.3.10; node B.3.10): "the area formula for
`S` on this image, followed by Cauchy-Schwarz in `eq:det`, now transfers an exception of mass
`e^{-A'p}` at cost at most `e^{o(p) - A'p/2}`; take `A' > 2A`". Route
(`lintegral_abs_det_fderiv_eq_addHaar_image`): for `𝒮 ⊆ Config N` the set of original
configurations whose new variables lie in `𝒮 ∩ image` is `S(𝒮 ∩ image)`, and
`G_t(S(E)) = ∫_E G_t(S Z̃) |det DS(Z̃)| dZ̃ = ∫_E [G_t(S Z̃) det DS(Z̃)/G_t(Z̃)] dG_t(Z̃)`;
Cauchy-Schwarz bounds this by `G_t(E)^{1/2} (∫_{image} [..]² dG_t)^{1/2}`, and the second factor
is `e^{o(p)}` by `eq:det` and `exp_linear_term_le` with `c' = -2`.

Lean form: `G_t(S(𝒮 ∩ image)) ≤ e^{δ p - A' p/2}` for every `A' ∈ ℝ`, `δ > 0`, `N ≥ N₀(A', δ, …)`
and every `𝒮` with `G_t(𝒮) ≤ e^{-A' p}`; `image = ShiftImage` (B.3.9), `S = shiftInverse`
(B.3.3), `G_t = (g_t dz)^{⊗N}`; `o(p)` is `δ p` for every `δ > 0`.
Differs from the paper: stated for the image `ShiftImage` of the good set, as required by the
`det_expansion` and `exp_linear_term_le` (`|h| ≤ b̂` as hypothesis); good original configurations
are mapped into it by `velocityChange_exists` (B.3.7) and `shiftImage_of_good` (B.3.9); outer
measure (D3).

Main declarations: `transfer_through_change`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- **Transfer through `S`** (rev3 L1069-1071, R3.3.10; B.3.10). -/
theorem transfer_through_change :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ Cσ CΛ c₀ C₁ C₂ : ℝ, 0 < c₀ →
    ∀ A' : ℝ, ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ z y : Phase,
        |hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t z y| ≤
          bHat (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
            (CΛ * lScale N ^ σ) N (mLong β κ N) t z y) →
      ∀ S : Set (Config N),
        Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) S ≤
          ENNReal.ofReal (Real.exp (-(A' * pLong β κ N))) →
        Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
            (shiftInverse (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
                (mLong β κ N) t ''
              (S ∩ ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
                (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N)) ≤
          ENNReal.ofReal (Real.exp (δ * pLong β κ N - A' * pLong β κ N / 2)) := by
  sorry

end CoulombCutoff
