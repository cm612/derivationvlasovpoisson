module

public import CoulombCutoff.Short.S5Consequences.Adjoint
public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Short.S2Log.Centring
public import CoulombCutoff.Short.S2Log.FieldError

/-!
# Remark 7, steps (2) and (3): the derivative identity

Realises steps (2) and (3) of the sketch of Remark 7 (rev4 L809-820, R4.5.3, Q3; node A.S5.10):
with `ψ_s = ∇_v b_s`, the adjoint equation cancels the linear terms and
`√N d/ds ⟨𝒵_N(s), b_s⟩ = ½ ∬ h^{K_ε}_s 𝒵_N(s,dz) 𝒵_N(s,dz') + O(N ε²)` (oddness of `K_ε`,
`eq:centred`), and the quadratic term equals `-𝓡 + O(1)` (expansion, diagonal bounded after
centring), where `𝓡 = -(1/N) ∑_{i<j} U^{K_ε}_s(z_i, z_j)` is `Rcal` for `ψ = vGrad b`.

Lean form: with `fluctSum N b s Z = ∑_i (b_s(z_i) - ∫ b_s dμ_s) = √N ⟨𝒵_N(s), b_s⟩` and
`fluctPairing = N^{-1/2} fluctSum`, the combined identity (`fluct_derivative_identity`): along
the particle flow the derivative `d` of `s ↦ fluctSum N b s` (in the sense of `HasDNDerivAt`)
exists at every `(s, Z)`, `s ∈ [0, T]`, and `|d + 𝓡(s, Z)| ≤ C (1 + N ε²)` (`Nε² = N^{-1/50}`).
Q3 (sign): the paper has `+𝓡` in `eq:centred` and `-𝓡` here, because `eq:centred` defines
`𝓡 = -(1/N) ∑_{i<j} U`, while here the quadratic form is `+(1/N) ∑_{i<j} U + O(1)`; the Lean
statement is the displayed `-𝓡 + O(1)` and will report STATEMENT_ISSUE if the sign is wrong.
Differs from the paper: the two steps are combined into one deterministic inequality (the
paper's intermediate quadratic form is not displayed as a Lean object); the constant depends
on `ω, T, c, M, B` and the `C²_b` bound of `b`.

Proof route (DECOMPOSE, harness/notes/A.S5.9-11.md): the explicit derivative `fluctDeriv`
(per particle: chain rule and the adjoint equation, `hasDerivAt_adjoint_particle`; mean term:
transport of `μ_s` and differentiation under the integral, `hasDerivAt_integral_adjoint`,
`integral_adjointSource_eq`), then the Hoeffding decomposition of the pair sum
(`sum_inner_force_eq_pairs`), the projections for `ψ = ∇_v b` (`projSecond_hQ_vGrad`,
`integral_projSecond_hQ_vGrad`; here `Π₁Π₂ h ≠ 0`, unlike `eq:centred`) and the `O(ε²)` cutoff
errors (`selfField_sub_cutoff_le`, `adjointSource_sub_cutoff_le`, "applied also to
`∫ f_s ψ_s dv`"); `fluctDeriv_add_Rcal_le` is the arithmetic.

Main declarations: `fluctSum`, `fluctPairing`, `fluct_derivative_identity`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `√N ⟨𝒵_N(s), φ⟩ = ∑_i (φ(z_i) - ∫ φ dμ_s)` (rev4 notation §2, Remark 7; A.S5.10). -/
noncomputable def fluctSum (f : ℝ → Phase → ℝ) {N : ℕ} (φ : ℝ → Phase → ℝ) (s : ℝ)
    (Z : Config N) : ℝ :=
  ∑ i, (φ s (Z i) - ∫ z, φ s z ∂(vlasovMeasure f s))

/-- The fluctuation pairing `⟨𝒵_N(s), φ⟩ = N^{-1/2} ∑_i (φ(z_i) - ∫ φ dμ_s)` for a fixed test
function `φ` (rev4 Remark 7; A.S5.10, A.S5.11). -/
noncomputable def fluctPairing (f : ℝ → Phase → ℝ) {N : ℕ} (φ : Phase → ℝ) (s : ℝ)
    (Z : Config N) : ℝ :=
  (N : ℝ) ^ (-(1 / 2 : ℝ)) * fluctSum f (fun _ => φ) s Z

/-- The cutoff field `E^ε_s = K_ε ∗ ρ_s`, `ε = N^{-51/100}` (A.S5.10 helper). -/
noncomputable def cutoffSelfField (ω : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (s : ℝ) (x : Pos) : Pos :=
  ∫ y, spatialDensity f s y • maxCutoffKernel ω (shortCutoff N) (x - y)

/-- The adjoint source for a general kernel `Q`: `∫ Q(y - x)·∇_w b_s(y,w) f_s(y,w) dy dw`
(`adjointSource ω = adjointSourceQ (coulombKernel ω)`; A.S5.10 helper). -/
noncomputable def adjointSourceQ (Q : Pos → Pos) (f b : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : ℝ :=
  ∫ z', inner ℝ (Q (z'.1 - x)) (vGrad b s z') * f s z'

/-- The explicit derivative of `s ↦ ∑_i (b_s(z_i) - ∫ b_s dμ_s)` along the particle flow:
`∑_i (-A_s(x_i) + ∇_v b_s(z_i)·ΔF_i + ∫ ∇_v b_s · E_s dμ_s)` (A.S5.10 helper). -/
noncomputable def fluctDeriv (ω : ℝ) (f b : ℝ → Phase → ℝ) {N : ℕ} (s : ℝ) (Z : Config N) : ℝ :=
  ∑ i, (-adjointSource ω f b s (Z i).1 + inner ℝ (vGrad b s (Z i)) (forceDefect ω f s Z i) +
    ∫ z, inner ℝ (vGrad b s z) (selfField ω f s z.1) ∂(vlasovMeasure f s))

/-- A.S5.10 piece (one particle): along the particle flow,
`d/dr b_{s+r}(z_i(r))|_{r=0} = -A_s(x_i) + ∇_v b_s(z_i)·(F_i - E_s(x_i))`: chain rule for the
jointly `C¹` map `(s, z) ↦ b_s(z)` with `ż_i = (v_i, F_i)`, split
`(1, (v, F)) = (1, (v, E)) + (0, (0, F - E))`, the adjoint equation for the first and
`gradient_slice_eq` for the second. -/
theorem hasDerivAt_adjoint_particle {ω T : ℝ} {f b : ℝ → Phase → ℝ}
    (hbe : IsAdjointEquation ω f T b) {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (Z : Config N) (i : Fin N) :
    HasDerivAt (fun r => b (s + r) (Φ r Z i))
      (-adjointSource ω f b s (Z i).1 + inner ℝ (vGrad b s (Z i)) (forceDefect ω f s Z i)) 0 := by
  sorry

/-- A.S5.10 piece (mean term): `d/dr ∫ b_{s+r} dμ_{s+r}|_{r=0} = -∫ A_s(x) dμ_s`. Write
`μ_u = (χ_{u,0})_# μ_0` (`map_characteristic_eq`), so the integrand is `b_u(χ_{u,0} z)`, whose
`u`-derivative is `-A_u(X_{u,0} z)` (adjoint equation along the characteristic), bounded by
`C_A Λ` (`adjointSource_C2b`); differentiate under the integral
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
theorem hasDerivAt_integral_adjoint {ω T c M B Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ}
    (hbe : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    HasDerivAt (fun r => ∫ z, b (s + r) z ∂(vlasovMeasure f (s + r)))
      (-∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s)) 0 := by
  sorry

/-- A.S5.10 piece (Fubini): `∫ A_s(x) dμ_s = ∫ ∇_v b_s · E_s dμ_s`, since
`∫ K(y - x) ρ_s(x) dx = E_s(y)` (integrability: `∫ |K(y - x)| ρ_s(x) dx ≤ C`). -/
theorem integral_adjointSource_eq {ω T c M B Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ}
    (hbC : AdjointC2b T Λ b) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1)) :
    ∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s) =
      ∫ z, inner ℝ (vGrad b s z) (selfField ω f s z.1) ∂(vlasovMeasure f s) := by
  sorry

/-- A.S5.10 piece (assembly of the derivative): `fluctDeriv` is the derivative of `fluctSum`
along the flow (sum of `hasDerivAt_adjoint_particle` over `i`, minus `N` times
`hasDerivAt_integral_adjoint`, rewritten with `integral_adjointSource_eq`). -/
theorem fluctSum_hasDNDerivAt {ω T c M B Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ}
    (hbe : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b) {N : ℕ} (hN : 2 ≤ N)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    HasDNDerivAt Φ (fun s' Z' => fluctSum f b s' Z') s Z (fluctDeriv ω f b s Z) := by
  sorry

/-- A.S5.10 piece (Hoeffding decomposition of the pair sum, pure algebra): for odd `Q`,
`∑_i ψ(z_i)·F^Q_i = (1/N) ∑_{i<j} U^Q(z_i,z_j) + ((N-1)/N) ∑_i Π₂h(z_i) - ((N-1)/2) Π₁Π₂h`
(`∑_{i≠j}` by pairs, `h^Q` symmetric, `projFirst_hQ_eq_projSecond`). -/
theorem sum_inner_force_eq_pairs (μ : Measure Phase) (ψ : Phase → Pos) {Q : Pos → Pos}
    (hQodd : ∀ x, Q (-x) = -Q x) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) :
    ∑ i, inner ℝ (ψ (Z i)) (particleForce Q Z i) =
      (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, UQ μ ψ Q (Z i) (Z j) +
        ((N : ℝ) - 1) / N * ∑ i, projSecond μ (hQ ψ Q) (Z i) -
        ((N : ℝ) - 1) / 2 * ∫ w, projSecond μ (hQ ψ Q) w ∂μ := by
  sorry

/-- A.S5.10 piece (first projection for `ψ = ∇_v b`): `Π₂ h^{K_ε}(z) = ψ(z)·E^ε(x) + A^ε(x)`,
`A^ε = adjointSourceQ K_ε` (split `h = ψ(z)·K_ε(x - x') - ψ(z')·K_ε(x - x')`, oddness). -/
theorem projSecond_hQ_vGrad {ω T c M B Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ}
    (hbC : AdjointC2b T Λ b) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1)) {N : ℕ} (hN : 1 ≤ N)
    (z : Phase) :
    projSecond (vlasovMeasure f s) (hQ (vGrad b s) (maxCutoffKernel ω (shortCutoff N))) z =
      inner ℝ (vGrad b s z) (cutoffSelfField ω f N s z.1) +
        adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s z.1 := by
  sorry

/-- A.S5.10 piece (second projection): `Π₁Π₂ h^{K_ε} = 2 ∫ ψ·E^ε dμ_s` (Fubini, oddness; it
does not vanish since `∫ ∇_v b f dv ≠ 0`). -/
theorem integral_projSecond_hQ_vGrad {ω T c M B Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hT : 0 < T) (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {b : ℝ → Phase → ℝ} (hbC : AdjointC2b T Λ b) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1))
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ w, projSecond (vlasovMeasure f s) (hQ (vGrad b s) (maxCutoffKernel ω (shortCutoff N))) w
        ∂(vlasovMeasure f s) =
      2 * ∫ z, inner ℝ (vGrad b s z) (cutoffSelfField ω f N s z.1) ∂(vlasovMeasure f s) := by
  sorry

/-- A.S5.10 piece (cutoff error of the source, "applied also to `∫ f_s ψ_s dv`", rev4 L820):
`|A_s(x) - A^ε_s(x)| ≤ C₀ ε²` with `C₀` depending on `ω, T, c, M, B, Λ`: componentwise
`field_sub_cutoff_aux` for the current `j(y) = ∫ ∇_w b_s(y,w) f_s(y,w) dw`, which is integrable,
bounded by `Λ ρ_s` and Lipschitz (`|∇_y(∇_w b f)| ≤ Λ(1 + C) f ≤ Λ(1 + C) C e^{-c'|w|}`). -/
theorem adjointSource_sub_cutoff_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C₀ : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, AdjointC2b T Λ b →
        ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ N : ℕ, 1 ≤ N → ∀ x : Pos,
          |adjointSource ω f b s x -
              adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s x| ≤
            C₀ * shortCutoff N ^ 2 := by
  sorry

/-- A.S5.10 piece (arithmetic of steps (2)-(3)): `|fluctDeriv + 𝓡| ≤ C (1 + N ε²)`. Insert
`sum_inner_force_eq_pairs` into `fluctDeriv` (`forceDefect = F_i - E_s(x_i)`), use
`projSecond_hQ_vGrad`, `integral_projSecond_hQ_vGrad`: the remainder is
`∑_i [(A^ε - A)(x_i) + ψ(z_i)·(E^ε - E)(x_i)] + N ∫ ψ·(E - E^ε) dμ_s` (`O(N ε²)` by
`adjointSource_sub_cutoff_le`, `selfField_sub_cutoff_le`) plus
`-(1/N) ∑_i Π₂h(z_i) + ∫ ψ·E^ε dμ_s` (`O(1)`: `|ψ| ≤ Λ`, `|E^ε|, |A^ε| ≲ 1`). -/
theorem fluctDeriv_add_Rcal_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
        ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
          |fluctDeriv ω f b s Z + Rcal (vGrad b) ω f N s Z| ≤
            C * (1 + (N : ℝ) * shortCutoff N ^ 2) := by
  sorry

/-- **Remark 7, steps (2)-(3)** (rev4 L809-820; A.S5.10; Q3): the derivative of the unnormalised
fluctuation `∑_i (b_s(z_i) - ∫ b_s dμ_s)` along the particle flow is `-𝓡 + O(1 + N ε²)`,
`ψ_s = ∇_v b_s`, for every configuration `Z`, `s ∈ [0, T]`, and every adjoint solution `b`
with `C²_b` bound `Λ`. -/
theorem fluct_derivative_identity :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
            ∃ d : ℝ, HasDNDerivAt Φ (fun s' Z' => fluctSum f b s' Z') s Z d ∧
              |d + Rcal (vGrad b) ω f N s Z| ≤ C * (1 + (N : ℝ) * shortCutoff N ^ 2) := by
  intro ω hω T hT c hc M B Λ
  obtain ⟨C, hC⟩ := fluctDeriv_add_Rcal_le ω hω T hT c hc M B Λ
  refine ⟨C, fun fin hfin f hf h0 b hbe hbC N hN Φ hΦ s hs Z =>
    ⟨fluctDeriv ω f b s Z, fluctSum_hasDNDerivAt hω hT hc hfin hf h0 hbe hbC hN hΦ hs Z,
      hC fin hfin f hf h0 b hbe hbC N hN s hs Z⟩⟩

end CoulombCutoff
