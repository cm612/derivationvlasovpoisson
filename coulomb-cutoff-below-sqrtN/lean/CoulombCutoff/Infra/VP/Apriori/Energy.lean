module

public import CoulombCutoff.Infra.VP.Apriori.Frame

/-!
# A priori bound (A.I5.1): energy

Part of the decomposition of A.I5.1 (the a priori bound; route and plan in
`harness/notes/A.I5.1.md`, statement layer in `Infra/VP/AprioriBound.lean`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-! ### Step 2: energy -/

section Energy

variable {ω T₀ c M B : ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {G : ℝ → Pos → Pos}
  {φ : ℝ → ℝ → Phase → Phase}

/-- `d/dt ∫ |V(t;0,z)|² f_in = 2 ∫ ⟨V, G(t, X)⟩ f_in` for all `t` (M). Hint:
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` (ParametricIntegral); on `|r - s| ≤ 1` the
bound `2(|v| + C(|s|+1)) C f_in(z)` is integrable (`kinetic_le`, mass); `deriv` with `t = 0`. -/
theorem IsVPFlowOn.hasDerivAt_kinetic (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) (s : ℝ) :
    HasDerivAt (fun r => ∫ z, ‖(φ r 0 z).2‖ ^ 2 * fin z)
      (∫ z, 2 * inner ℝ (φ s 0 z).2 (G s (φ s 0 z).1) * fin z) s := by
  sorry

/-- `d/dt U_ε = -∫ f_in(z) ⟨V(t;z), M_ε(t, X(t;z))⟩` (M-H). Hint: differentiate under the
double integral on `Phase × Phase` (`|∇ (|x|² + ε²)^{-1/2}| ≤ ε⁻²`, dominated by
`ε⁻² (|v| + |v'| + 2C(|s|+1)) f_in(z) f_in(z')`), then antisymmetrise with
`integral_prod_swap`: the `V'` term equals minus the `V` term. -/
theorem IsVPFlowOn.hasDerivAt_mollifiedEnergy (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (mollifiedEnergy fin φ ε)
      (-∫ z, fin z * inner ℝ (φ s 0 z).2 (mollifiedField fin φ ε s (φ s 0 z).1)) s := by
  sorry

/-- Uniform bound of the mollified field on `[0, T₀]` (L-M): `|M_ε(s,x)| ≤ ∫ ρ_s(y)|x-y|^{-2}`
(Lagrangian to Eulerian by `lintegral_comp`), `≤ 4π sup ρ_s + 1` with `ρ_s` bounded
(`exists_dispLe`, `density_field_le`). -/
theorem IsVPFlowOn.norm_mollifiedField_le (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) :
    ∃ C : ℝ, ∀ ε > 0, ∀ s ∈ Icc 0 T₀, ∀ x, ‖mollifiedField fin φ ε s x‖ ≤ C := by
  sorry

/-- `ω M_ε(s, x) → E_s(x)` as `ε → 0⁺` for `s ∈ [0, T₀]` (M). Hint: write both as integrals
against `f_s` (`lintegral_comp`) then `ρ_s`; pointwise convergence of the kernels off `y = x`,
domination by `ρ_s(y)|x-y|^{-2}` (integrable: `integrableOn_coulombKernel_ball` and `ρ_s`
bounded); `tendsto_integral_filter_of_dominated_convergence`; `ω² = 1`. -/
theorem IsVPFlowOn.tendsto_mollifiedField (hω : ω = 1 ∨ ω = -1)
    (hfin : IsShortDatum c M B fin) (hfl : IsVPFlowOn ω f fin T₀ G φ) {s : ℝ}
    (hs : s ∈ Icc 0 T₀) (x : Pos) :
    Tendsto (fun ε => ω • mollifiedField fin φ ε s x) (𝓝[>] 0) (𝓝 (selfField ω f s x)) := by
  sorry

/-- `U_ε(s) → coulombEnergy f s` as `ε → 0⁺` for `s ∈ [0, T₀]` (M). Hint: the pair map
`(z, z') ↦ (φ 0 s z, φ 0 s z')` is measure preserving (`MeasurePreserving.prod`), so `U_ε(s)` is
the Eulerian `½ ∫∫ ρ_s ρ_s (|x-y|² + ε²)^{-1/2}`; monotone convergence in `ε` (the diagonal is
null); `ρ_s` bounded and integrable makes the limit finite. -/
theorem IsVPFlowOn.tendsto_mollifiedEnergy (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {s : ℝ} (hs : s ∈ Icc 0 T₀) :
    Tendsto (fun ε => mollifiedEnergy fin φ ε s) (𝓝[>] 0) (𝓝 (coulombEnergy f s)) := by
  sorry

/-- Energy conservation on `[0, T₀]` (M, assembly): `½ KE + ω U` is constant. Hint: FTC
(`intervalIntegral.integral_eq_sub_of_hasDerivAt`) for `hasDerivAt_kinetic` and
`hasDerivAt_mollifiedEnergy` on `[0, t]`; the sum of the increments is
`∫₀ᵗ ∫ f_in ⟨V, G(s,X) - ω M_ε(s,X)⟩`, which tends to `0` by dominated convergence
(`field_eq`, `tendsto_mollifiedField`, `norm_mollifiedField_le`); then
`tendsto_mollifiedEnergy`, `KE(t) = ∫ |V(t;0,z)|² f_in` (`lintegral_comp`). -/
theorem IsVPFlowOn.energy_identity (hω : ω = 1 ∨ ω = -1) (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    kineticEnergy f t / 2 + ω * coulombEnergy f t =
      kineticEnergy f 0 / 2 + ω * coulombEnergy f 0 := by
  sorry

end Energy

/-- The Coulomb self-energy is nonnegative. -/
theorem coulombEnergy_nonneg (f : ℝ → Phase → ℝ) (t : ℝ) (h : ∀ z, 0 ≤ f t z) :
    0 ≤ coulombEnergy f t := by
  have hρ : ∀ x, 0 ≤ spatialDensity f t x := fun x => integral_nonneg fun v => h _
  unfold coulombEnergy
  refine mul_nonneg (by norm_num) (integral_nonneg fun x => integral_nonneg fun y => ?_)
  exact mul_nonneg (mul_nonneg (hρ x) (hρ y)) (inv_nonneg.2 (norm_nonneg _))

/-- Self-energy versus kinetic energy (M): `U ≤ C(F) √(1 + KE)` for `0 ≤ f_t ≤ F`, mass `1`.
Hint: `ρ ≤ (vol(B_1) + 1) F^{2/5} k^{3/5}` pointwise (`k(x) = ∫|v|² f_t(x,v) dv`, split at
`|v| = (k/F)^{1/5}`); `U ≤ ½ sup_x ∫ ρ(y)|x-y|^{-1}`, split at `|x-y| = R`, outside `≤ R⁻¹`,
inside Young `k^{3/5} a ≤ (3/5) μ k + (2/5) μ^{-3/2} a^{5/2}` (`Real.young_inequality_of_nonneg`)
with `∫_{B_R} |y|^{-5/2} = 8π R^{1/2}` (`integral_rpow_norm_ball`); `μ = R = (1 + KE)^{-1/2}`. -/
theorem coulombEnergy_le_sqrt {F : ℝ} (hF : 0 ≤ F) :
    ∃ C : ℝ, ∀ (f : ℝ → Phase → ℝ) (t : ℝ), (∀ z, 0 ≤ f t z) → (∀ z, f t z ≤ F) →
      Integrable (f t) → ∫ z, f t z = 1 → Integrable (fun z : Phase => ‖z.2‖ ^ 2 * f t z) →
      coulombEnergy f t ≤ C * Real.sqrt (1 + kineticEnergy f t) := by
  sorry

/-- Uniform kinetic energy bound on `[0, T₀]` (M, assembly): `KE(t) ≤ K(ω, c, M, B)`. Hint:
`energy_identity`; `ω = 1`: `KE(t) ≤ KE(0) + 2U(0)`, `coulombEnergy_nonneg`; `ω = -1`:
`KE(t) ≤ KE(0) + 2U(t) ≤ K₀ + 2C√(1 + KE(t))`, solve the quadratic in `√(1 + KE)`;
`U(0) ≤ C √(1 + K₀)`, `K₀ = 2M/c²` (`IsShortDatum.kinetic_le`), `F = A` from
`IsShortDatum.exists_le_exp`. -/
theorem IsVPFlowOn.kinetic_le {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (c M B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (T₀ : ℝ) (G : ℝ → Pos → Pos)
      (φ : ℝ → ℝ → Phase → Phase), IsShortDatum c M B fin → IsVPFlowOn ω f fin T₀ G φ →
      ∀ t ∈ Icc 0 T₀, kineticEnergy f t ≤ K := by
  sorry

end CoulombCutoff
