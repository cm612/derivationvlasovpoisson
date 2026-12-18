module

public import CoulombCutoff.Long.S7Fluct.Adjoint

/-!
# `𝒴_N(t)` represents the duality definition (rev3 L302-310)

Proves `hNegPairing_linFluctElement` (moved verbatim from `Long/S1Intro/FluctDefs.lean`, its only
consumer being `Long/S7Fluct/OneParticle.lean`; B.1.13): the element `linFluctElement` of
`H^{-r}(ℝ⁶)` built from the Fourier transform `ξ ↦ ⟨𝒴_N(t), e^{-i⟨ξ,·⟩}⟩` pairs with a smooth
compactly supported real test function `φ` to `⟨𝒴_N(t), φ⟩ = ⟨𝒵_N(0), b_0^{t,φ}⟩`.

Route: `hNegPairing u φ = (2π)^{-6} Re ∫ û conj(φ̂) dξ` (definition, on the Fourier side), with
`û = linFluctFourier` `volume`-a.e. once `linFluctFourier ∈ L²((1 + |ξ|²)^{-r} dξ)`
(`linFluctFourier_memLp`; `hNegWeight r` and `volume` have the same null sets), and the Fourier
side identity `linFluctPairing_eq_fourier_integral` (Fourier inversion for `φ`, linearity and
uniqueness of the adjoint solutions, Fubini).

Differs from the paper: the paper defines `𝒴_N(t)` by duality and does not separate these steps.

Main declarations: `linFluctFourier_memLp`, `linFluctPairing_eq_fourier_integral`,
`hNegPairing_linFluctElement`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`𝒴_N(t)` lies in `H^{-r}`** (B.1.13 leaf; risk M-H): for `r > 3`, the Fourier transform
`ξ ↦ ⟨𝒴_N(t), cos⟨ξ,·⟩⟩ - i ⟨𝒴_N(t), sin⟨ξ,·⟩⟩` is in `L²((1 + |ξ|²)^{-r} dξ)`. Informal proof:
by `adjoint_bounds` and `adjoint_unique`, `b_0^{t,cos⟨ξ,·⟩}` coincides with the solution of
`adjoint_bounds`, so `|b_0^{t,cos⟨ξ,·⟩}| ≤ C` uniformly in `ξ` (sup bound `C · M`, `M = 1`), and
likewise for `sin`; hence `|linFluctFourier ξ| ≤ 4 C √N`. Measurability in `ξ`: by uniqueness
`b_0^{t,ζ}(z)` depends only on `ζ`, and it depends continuously on `ζ ∈ C²_b` (linearity and the
`C²_b` estimate of `adjoint_bounds` for differences, localised: `cos⟨ξ',·⟩ → cos⟨ξ,·⟩` locally
uniformly with derivatives, plus finite speed of the characteristics on `[0, T]`), so
`ξ ↦ linFluctFourier ξ` is continuous. Finally `∫ (1 + |ξ|²)^{-r} dξ < ∞` on `ℝ⁶` for `r > 3`. -/
theorem linFluctFourier_memLp {r : ℝ} (hr : 3 < r) {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (Z₀ : Config N) :
    MemLp (linFluctFourier f b t Z₀) 2 (hNegWeight r) := by
  sorry

/-- **Duality on the Fourier side** (B.1.13 leaf; risk H): for a smooth compactly supported real
`φ`, `(2π)^{-6} Re ∫ 𝒴̂(ξ) conj(φ̂(ξ)) dξ = ⟨𝒵_N(0), b_0^{t,φ}⟩`. Informal proof: with
`a(ξ) = ⟨𝒴_N(t), cos⟨ξ,·⟩⟩`, `c(ξ) = ⟨𝒴_N(t), sin⟨ξ,·⟩⟩` real and
`φ̂ = ∫ (cos - i sin) φ`, the integrand has real part `a Re φ̂ - c Im φ̂`. Fourier inversion for
`φ ∈ C_c^∞(ℝ⁶)`: `φ = (2π)^{-6} ∫ (Re φ̂(ξ) cos⟨ξ,·⟩ - Im φ̂(ξ) sin⟨ξ,·⟩) dξ`, with `φ̂` Schwartz.
Superposition: `s ↦ (2π)^{-6} ∫ (Re φ̂(ξ) b_s^{t,cos⟨ξ,·⟩} - Im φ̂(ξ) b_s^{t,sin⟨ξ,·⟩}) dξ` solves
`eq:adjoint` with final datum `φ` and `C²_b` bounds (differentiation under the integral, using the
`C²_b` bound `C (1 + |ξ|)²` of `adjoint_bounds` and the decay of `φ̂`), so it is `b_s^{t,φ}`
(`adjoint_unique`) on `(-1, T+1) ∋ 0`. Then `⟨𝒵_N(0), ·⟩` (finite sum and an integral against
`f_0`) commutes with the `ξ`-integral (Fubini; all bounds uniform in `ξ`). -/
theorem linFluctPairing_eq_fourier_integral {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ))
    {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) {N : ℕ}
    (Z₀ : Config N) :
    (2 * Real.pi) ^ (-(6 : ℝ)) *
        (∫ ξ, linFluctFourier f b t Z₀ ξ * (starRingEnd ℂ) (phaseFourier φ ξ)).re =
      linFluctPairing f b t φ Z₀ := by
  sorry

/-- rev3 L302-310 ("We define the latter by duality"; B.1.13): `linFluctElement` represents
`𝒴_N(t)`, i.e. its pairing with a smooth compactly supported real test function `φ` is
`⟨𝒴_N(t), φ⟩ = ⟨𝒵_N(0), b_0^{t,φ}⟩`, for `r > 3`, `t ∈ [0, T]`, a long datum and its classical
solution (linearity and uniqueness of the adjoint solutions, Fourier inversion). -/
theorem hNegPairing_linFluctElement {r : ℝ} (hr : 3 < r) {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) {N : ℕ}
    (Z₀ : Config N) :
    hNegPairing r (linFluctElement r f b t Z₀) φ = linFluctPairing f b t φ Z₀ := by
  have hmem := linFluctFourier_memLp hr hω hT hfin hf hf0 hb ht Z₀
  rw [← linFluctPairing_eq_fourier_integral hr hω hT hfin hf hf0 hb ht hφ hφc Z₀]
  have hae : (linFluctElement r f b t Z₀ : Phase → ℂ) =ᵐ[volume] linFluctFourier f b t Z₀ := by
    have hac : (volume : Measure Phase) ≪ hNegWeight r := by
      unfold hNegWeight
      have hc : Continuous fun ξ : Phase => 1 + phaseNormSq ξ := by
        unfold phaseNormSq
        fun_prop
      refine withDensity_absolutelyContinuous'
        (hc.measurable.pow_const (-r)).ennreal_ofReal.aemeasurable (ae_of_all _ fun ξ => ?_)
      have hpos : 0 < (1 + phaseNormSq ξ) ^ (-r) := by
        unfold phaseNormSq
        positivity
      exact (ENNReal.ofReal_pos.2 hpos).ne'
    have h := hmem.coeFn_toLp
    unfold linFluctElement
    rw [dite_eq_left hmem]
    exact hac.ae_le h
  unfold hNegPairing
  congr 2
  exact integral_congr_ae (hae.mono fun ξ hξ => by simp only [hξ])

end CoulombCutoff
