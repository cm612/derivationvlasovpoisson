module

public import CoulombCutoff.Infra.VP.Apriori.Energy

/-!
# A priori bound (A.I5.1): the Pfaffelmoser splitting

Part of the decomposition of A.I5.1 (the a priori bound; route and plan in
`harness/notes/A.I5.1.md`, statement layer in `Infra/VP/AprioriBound.lean`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-! ### Step 3: the Pfaffelmoser splitting -/

/-- Bad set (M): `∫_{pfSet₁} g |X - y|^{-2} ≤ (1 + 110 F) p²` for `0 ≤ g ≤ F`, `∫ g ≤ 1`.
Hint: `g₁(y) = ∫ 1_{pfSet₁} g(y, w) dw ≤ 2 vol(B_p) F = (8π/3) F p³` and `∫ g₁ ≤ 1`
(`integral_prod`); split `|X - y|` at `r = 1/p`: `4π r ‖g₁‖_∞ + r⁻² ‖g₁‖₁`
(`integral_rpow_norm_ball` with `s = 2`); `32π²/3 ≤ 110`. -/
theorem setIntegral_pfSet₁_le {F p : ℝ} (hF : 0 ≤ F) (hp : 0 < p) {g : Phase → ℝ}
    (hg0 : ∀ ζ, 0 ≤ g ζ) (hgF : ∀ ζ, g ζ ≤ F) (hg : Integrable g) (hg1 : ∫ ζ, g ζ ≤ 1)
    (X V : Pos) :
    ∫ ζ in pfSet₁ p V, g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) ≤ (1 + 110 * F) * p ^ 2 := by
  sorry

/-- Near set (M-H): `∫_{pfSet₂} g |X - y|^{-2} ≤ C₂ A r (1 + log(2P/p))` for
`g ≤ A e^{-c(|w| - P)_+}`. Hint: integrate `y` first: `∫_{|y-X| ≤ R} |y-X|^{-2} = 4πR`, so the
integral is `≤ 4π A r ∫_{|w|,|w-V| ≥ p} τ(w) |w|^{-2} |w-V|^{-1} dw`. Where `|w-V| ≥ |w|/2`:
`≤ 2∫_{|w| ≥ p} τ |w|^{-3} ≤ 8π log(2P/p) + 16π/c³` (`integral_fun_norm_addHaar`). Where
`|w-V| < |w|/2`: `|w| ≥ (2/3)|V|`, `|w - V| < |V|`, `≤ (9/4)|V|^{-2} ∫_{|u|<|V|} |u|^{-1} = 9π/2`
(`integral_rpow_norm_ball`, `s = 1`). -/
theorem setIntegral_pfSet₂_le {c : ℝ} (hc : 0 < c) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (A P p r : ℝ) (g : Phase → ℝ), 0 ≤ A → 1 ≤ P → 0 < p → p ≤ 2 * P →
      0 < r → (∀ ζ, 0 ≤ g ζ) → (∀ ζ, g ζ ≤ A * Real.exp (-(c * max 0 (‖ζ.2‖ - P)))) →
      ∀ X V : Pos, ∫ ζ in pfSet₂ p r X V, g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) ≤
        C₂ * A * r * (1 + Real.log (2 * P / p)) := by
  sorry

/-- Time integral along nearly straight relative motion (M): if `y' = u` with
`|u - u₀| ≤ |u₀|/3` on `[a, b]`, then `∫ₐᵇ 1_{|y| ≥ δ} |y|^{-2} ≤ 6 / (|u₀| δ)`. Hint:
`h(s) = ⟨y(s), u₀/|u₀|⟩` has `h' ≥ (2/3)|u₀|`; `1_{|y| ≥ δ}|y|^{-2} ≤ max(δ, |h|)^{-2}
≤ (3/(2|u₀|)) h' max(δ,|h|)^{-2}`; substitute (`intervalIntegral.integral_comp_mul_deriv`) and
`∫_ℝ max(δ, |τ|)^{-2} dτ = 4/δ`. -/
theorem intervalIntegral_inv_sq_le {y u : ℝ → Pos} {a b δ : ℝ} {u₀ : Pos} (hab : a ≤ b)
    (hδ : 0 < δ) (hu₀ : u₀ ≠ 0) (hy : ∀ s ∈ Icc a b, HasDerivAt y (u s) s)
    (hu : ContinuousOn u (Icc a b)) (hu₀' : ∀ s ∈ Icc a b, ‖u s - u₀‖ ≤ ‖u₀‖ / 3) :
    ∫ s in a..b, (if δ ≤ ‖y s‖ then ‖y s‖ ^ (-(2 : ℝ)) else 0) ≤ 6 / (‖u₀‖ * δ) := by
  sorry

section Pfaffelmoser

variable {ω T₀ c M B : ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {G : ℝ → Pos → Pos}
  {φ : ℝ → ℝ → Phase → Phase}

/-- Good set (H): along the characteristic `(X, V)(s) = φ s s₁ z₁`,
`∫_{s₁-Δ}^{s₁} ∫_{pfSet₃(s)} f_s |X(s) - y|^{-2} ≤ 12 KE(s₁) / r` if `Δ sup|E| ≤ p/8`. Hint: for
each `s` substitute `ζ = φ s s₁ z` (`measurePreserving`, `f_s ∘ φ_{s,s₁} = f_{s₁}`), swap
`ds dz` (`lintegral_lintegral_swap`); for fixed `z = (y, w)`, if `pfSet₃(s)` holds for some `s`
then `|u(s₁)| ≥ 3p/4`, `|u(s) - u(s₁)| ≤ p/4 ≤ |u(s₁)|/3`, `|W(s)| ≤ (8/7)|w|`, and on
`pfSet₃(s)` `|Y - X| ≥ δ := r / ((64/49)(4/3)|w|² |u(s₁)|)`; `intervalIntegral_inv_sq_le` gives
`≤ 6 (256/147) |w|² / r ≤ 12 |w|² / r`; integrate against `f_{s₁}`. -/
theorem IsVPFlowOn.integral_pfSet₃_le (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t Eb p r Δ s₁ : ℝ} (ht : t ≤ T₀)
    (hEb : ∀ s ∈ Icc 0 t, ∀ x, ‖selfField ω f s x‖ ≤ Eb) (hp : 0 < p) (hr : 0 < r)
    (hΔ : 0 ≤ Δ) (hΔE : Δ * Eb ≤ p / 8) (hs₁ : s₁ ∈ Icc Δ t) (z₁ : Phase) :
    ∫ s in (s₁ - Δ)..s₁, ∫ ζ in pfSet₃ p r (φ s s₁ z₁).1 (φ s s₁ z₁).2,
        f s ζ * ‖(φ s s₁ z₁).1 - ζ.1‖ ^ (-(2 : ℝ)) ≤ 12 * kineticEnergy f s₁ / r := by
  sorry

/-- Velocity increment along a characteristic (L): `|V(s₁) - V(s₁ - Δ)| ≤ ∫ |E(s, X(s))| ds`.
Hint: `deriv`, `field_eq`, `intervalIntegral.integral_eq_sub_of_hasDerivAt` on the velocity
component and `intervalIntegral.norm_integral_le_integral_norm`. -/
theorem IsVPFlowOn.norm_velocity_sub_le (hfl : IsVPFlowOn ω f fin T₀ G φ) {s₁ Δ : ℝ}
    (hΔ : 0 ≤ Δ) (h0 : 0 ≤ s₁ - Δ) (hs₁ : s₁ ≤ T₀) (z : Phase) :
    ‖z.2 - (φ (s₁ - Δ) s₁ z).2‖ ≤ ∫ s in (s₁ - Δ)..s₁, ‖selfField ω f s (φ s s₁ z).1‖ := by
  sorry

end Pfaffelmoser

/-- Pointwise split of the field over the three Pfaffelmoser sets (L-M):
`|E_s(X)| ≤ ∫ ρ_s(y)|X-y|^{-2} = Σᵢ ∫_{pfSetᵢ} f_s |X-y|^{-2}` (`norm_integral_le_integral_norm`,
`norm_coulombKernel_eq` with `|ω| = 1`, `integral_prod`; the three sets partition `Phase`,
`integral_union`). -/
theorem norm_selfField_le_split {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (f : ℝ → Phase → ℝ) (s : ℝ)
    (hf0 : ∀ z, 0 ≤ f s z) (hfi : Integrable (f s)) (p r : ℝ) (X V : Pos)
    (hint : Integrable (fun ζ : Phase => f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)))) :
    ‖selfField ω f s X‖ ≤ ∫ ζ in pfSet₁ p V, f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) +
      ∫ ζ in pfSet₂ p r X V, f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) +
      ∫ ζ in pfSet₃ p r X V, f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) := by
  sorry

/-- Pfaffelmoser's increment estimate (M, assembly):
`|V(s₁) - V(s₁-Δ)| ≤ C₁ p² Δ + C₂ r Δ (1 + log(2P/p)) + 12K/r`. Hint: `norm_velocity_sub_le`,
`norm_selfField_le_split` at each `s` (integrability from `density_field_le`), integrate:
`setIntegral_pfSet₁_le` (`F = A`, mass) and `setIntegral_pfSet₂_le` (`le_exp_of_dispLe`) give
`Δ` times a constant, `integral_pfSet₃_le` gives `12 KE(s₁)/r ≤ 12K/r`. -/
theorem IsVPFlowOn.pfaffelmoser_increment {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (c M B : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (T₀ : ℝ)
      (G : ℝ → Pos → Pos) (φ : ℝ → ℝ → Phase → Phase), IsShortDatum c M B fin →
      IsVPFlowOn ω f fin T₀ G φ → ∀ t P K Eb p r Δ s₁ : ℝ, t ≤ T₀ → 1 ≤ P → DispLe φ t P →
      (∀ s ∈ Icc 0 t, kineticEnergy f s ≤ K) →
      (∀ s ∈ Icc 0 t, ∀ x, ‖selfField ω f s x‖ ≤ Eb) → 0 < p → p ≤ 2 * P → 0 < r → 0 ≤ Δ →
      Δ * Eb ≤ p / 8 → s₁ ∈ Icc Δ t → ∀ z : Phase,
        ‖z.2 - (φ (s₁ - Δ) s₁ z).2‖ ≤
          C₁ * p ^ 2 * Δ + C₂ * r * Δ * (1 + Real.log (2 * P / p)) + 12 * K / r := by
  sorry

end CoulombCutoff
