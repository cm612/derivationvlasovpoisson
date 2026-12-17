module

public import CoulombCutoff.Short.S5Consequences.FluctuationsPath
public import CoulombCutoff.Infra.Flow.Shears

/-!
# `H^{-r}(ℝ⁶)`: pairing with test functions and the shears (infrastructure I7)

Infrastructure for rev3 Theorem 4 (`theo:fluct`, L304-327) and its proof (§7, L2254-2259:
"Let us work in the coordinates `S_t(x,v) := (x - tv, v)` ... By Fourier transformation and
density these shears act continuously on `H^{-r}` with uniformly bounded norms on `[0,T]`");
node B.I7.1.

Lean form. The space `H^{-r}(ℝ⁶)` is the existing `HNeg r` of Stage A
(`Short/S5Consequences/FluctuationsPath.lean`), realised on the Fourier side as
`L²(ℂ; (1 + |ξ|²)^{-r} dξ)` (not a second version: reused here). Fourier transforms use the
convention of `fluctFourier`: `ĝ(ξ) = ∫ e^{-i⟨ξ, z⟩} g(z) dz`, `⟨ξ, z⟩ = ξ_x·x + ξ_v·v`
(`phaseChar`, `phaseFourier`). Added here:
* `hNegPairing r u φ = (2π)^{-6} Re ∫ û(ξ) \overline{φ̂(ξ)} dξ`, the pairing `⟨u, φ⟩` of
  `u ∈ H^{-r}` with a real test function (Parseval; `hNegPairing_fluctElement` checks it against
  `⟨𝒵_N(t), φ⟩ = fluctPairing`);
* the shear `S_t = xShear (-t)` (Stage A, `Infra/Flow/Shears.lean`) acts on Fourier transforms
  by `û ↦ û ∘ S_tᵀ`, `S_tᵀ(ξ_x, ξ_v) = (ξ_x, ξ_v - t ξ_x) = vShear (-t) id ξ`
  (`phaseFourierMeasure_map_xShear`), and this is a bounded operator on `H^{-r}`, `r ≥ 0`, of norm
  at most `(1 + |t|)^r` (`shear_continuous_on_HNeg`), uniformly bounded for `t ∈ [0, T]`.

Differs from the paper: the norm of `HNeg r` omits the factor `(2π)^{-6}` (equivalent norms);
the paper's "uniformly bounded norms on `[0,T]`" is the explicit bound `(1 + |t|)^r`;
`r ≥ 0` (the paper uses `r > 3`).

Main declarations: `phaseChar`, `phaseFourier`, `phaseFourierMeasure`, `hNegPairing`,
`hNegPairing_fluctElement`, `phaseFourierMeasure_map_xShear`, `shear_continuous_on_HNeg`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The character `z ↦ e^{-i⟨ξ, z⟩}`, `⟨ξ, z⟩ = ξ_x·x + ξ_v·v`, of the Fourier transform on
`ℝ⁶` (convention of `fluctFourier`; B.I7.1). -/
noncomputable def phaseChar (ξ z : Phase) : ℂ :=
  Complex.exp (-(Complex.I * (inner ℝ ξ.1 z.1 + inner ℝ ξ.2 z.2 : ℝ)))

/-- The Fourier transform `φ̂(ξ) = ∫ e^{-i⟨ξ, z⟩} φ(z) dz` of a real function on `ℝ⁶`
(B.I7.1). -/
noncomputable def phaseFourier (φ : Phase → ℝ) (ξ : Phase) : ℂ :=
  ∫ z, phaseChar ξ z * (φ z : ℂ)

/-- The Fourier transform `m̂(ξ) = ∫ e^{-i⟨ξ, z⟩} dm(z)` of a measure on `ℝ⁶` (B.I7.1). -/
noncomputable def phaseFourierMeasure (m : Measure Phase) (ξ : Phase) : ℂ :=
  ∫ z, phaseChar ξ z ∂m

/-- The pairing `⟨u, φ⟩ = (2π)^{-6} Re ∫ û(ξ) \overline{φ̂(ξ)} dξ` of `u ∈ H^{-r}(ℝ⁶)` (given by
its Fourier transform, an element of `HNeg r`) with a real test function `φ` (Parseval;
B.I7.1). The integrand is defined `volume`-a.e. since `hNegWeight r` and `volume` have the same
null sets. -/
noncomputable def hNegPairing (r : ℝ) (u : HNeg r) (φ : Phase → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(6 : ℝ)) *
    (∫ ξ, (u : Phase → ℂ) ξ * (starRingEnd ℂ) (phaseFourier φ ξ)).re

/-- Consistency of `hNegPairing` with the fluctuation field (B.I7.1; Fourier inversion): for
`r > 3`, a smooth compactly supported real `φ` and `f_t ≥ 0` integrable,
`⟨𝒵_N(t), φ⟩ = N^{-1/2} ∑_i (φ(z_i) - ∫ φ f_t dz)` (`fluctPairing`), where `𝒵_N(t)` is
`fluctElement` (rev3 Theorem 4, L310-311). -/
theorem hNegPairing_fluctElement {r : ℝ} (hr : 3 < r) (f : ℝ → Phase → ℝ) (t : ℝ)
    (hf0 : ∀ z, 0 ≤ f t z) (hfi : Integrable (f t)) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) {N : ℕ}
    (Z : Config N) :
    hNegPairing r (fluctElement r f t Z) φ = fluctPairing f φ t Z := by
  sorry

/-- The shear `S_t(x, v) = (x - t v, v)` acts on Fourier transforms of finite measures by
composition with `S_tᵀ(ξ_x, ξ_v) = (ξ_x, ξ_v - t ξ_x)`:
`((S_t)_# m)^(ξ) = m̂(S_tᵀ ξ)` (rev3 §7, L2254-2257; B.I7.1). -/
theorem phaseFourierMeasure_map_xShear (m : Measure Phase) [IsFiniteMeasure m] (t : ℝ)
    (ξ : Phase) :
    phaseFourierMeasure (m.map (xShear (-t))) ξ = phaseFourierMeasure m (vShear (-t) id ξ) := by
  sorry

/-- rev3 §7 (L2254-2257; B.I7.1): "By Fourier transformation and density these shears act
continuously on `H^{-r}` with uniformly bounded norms on `[0, T]`". On the Fourier side the
shear `S_t` is `û ↦ û ∘ S_tᵀ` (`phaseFourierMeasure_map_xShear`); for `r ≥ 0` it is a bounded
operator on `HNeg r` of norm at most `(1 + |t|)^r`. -/
theorem shear_continuous_on_HNeg {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ∃ S : HNeg r →L[ℂ] HNeg r,
      (∀ u : HNeg r, (S u : Phase → ℂ) =ᵐ[hNegWeight r] fun ξ => (u : Phase → ℂ) (vShear (-t) id ξ)) ∧
      ‖S‖ ≤ (1 + |t|) ^ r := by
  sorry

end CoulombCutoff
