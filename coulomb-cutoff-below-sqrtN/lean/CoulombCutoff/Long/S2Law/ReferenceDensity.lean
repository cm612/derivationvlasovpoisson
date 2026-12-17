module

public import CoulombCutoff.Long.S1Intro.Defs
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Long.S2Law.RefDensityCore

/-!
# The reference density `g` (rev3 §2.1, `eq:g`, `eq:score`)

Realises the reference density of rev3 §2.1 (L542-566; node B.2.8):
`h = N^{-1}`, `φ_h` a smooth mollifier supported in `B_h`,
`g_0 = (φ_h ∗ f_in + C h W)/(1 + C h)`, `g_t = g_0 ∘ φ_{0,t}`, `μ_t = g_t dz` (`eq:g`), with `C`
chosen so that `|φ_h ∗ f_in - f_in| ≤ C h W/2`; `W_t = W ∘ φ_{0,t}` (L514); and the claims
R3.2.2: `g_0 ≥ f_in/(1 + Ch)`, `g_t ≍ f_t + h W_t`, `|g_t - f_t| ≲ h W_t`, `eq:score`
(`g_t + |∇g_t| + g_t |ψ_t|² ≲ W_t`, `‖ψ_t‖_∞ + ‖∇ψ_t‖_∞ ≤ N^{o(1)}`, `ψ_t = ∇_v log g_t`) and
`|∇g_t| + h^{1-α}|∇²g_t| ≲_{s,α} g_t^{1-2s} W_t^{2s}`.

Lean form:
* the mollifier is `φ_h(y) = h^{-6} ϕ(y/h)` for a fixed `ϕ` with `IsMollifier ϕ` (smooth,
  nonnegative, mass one, vanishing off the open Euclidean unit ball of `ℝ⁶`; nonnegativity and
  mass one are implicit in the paper, Q7); `mollify ϕ h g = φ_h ∗ g`;
* the choice of `C` is the hypothesis `MollifierConstant ϕ Cg W fin`
  (`|φ_h ∗ f_in - f_in| ≤ Cg h W/2` for every `h = 1/N`); its existence is
  `exists_mollifierConstant` (Q7);
* `referenceDensity ϕ Cg W fin φ N t z = g_0(φ_{0,t} z)` with `φ` a family of Vlasov
  characteristics (`φ 0 t z` is the paper's `φ_{0,t}(z)`); `transportedWeight W φ t = W_t`;
* reused, not redefined: `μ_t = vlasovMeasure g t`, `ψ_t = score g t` (S2Log/Defs; both are
  generic in the density), `λ(t) = log(F_N(t,Z(t))/G_t(Z(t)))` is `logRatio Φ g fin t`
  (Setting/Densities, with `g` in place of `f`; the paper's "wherever `F_N > 0`" is the junk
  value `log 0 = 0`, on a null set of initial data).

Differs from the paper: `N^{o(1)}` is read as "for every `σ > 0`, `≤ C_σ N^σ`" (D16, Q8); the
joint regularity in `(t, z)` (G51) is implicit in the paper (`g_t = g_0 ∘ φ_{0,t}` with the
flow bounds of L519-533); the bounds are stated on `[-1, T+1]` (the paper's "bounds on `[-1,T+1]`", L514-515) for every
`N ≥ 2` (constants enlarged for bounded `N`, L567, D6); constants depend on `ω, T`, the datum
`(W, n, fin)`, `ϕ` and `Cg`, and are chosen before the solution `f` and `N`. The alternative
`g_t = f_t` when `W = f_in` (L566) is not formalised (it is only used in Remark 2(ii)).

Main declarations: `IsMollifier`, `mollify`, `MollifierConstant`, `initialReference`,
`referenceDensity`, `transportedWeight`, `exists_mollifierConstant`, `referenceDensity_bounds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A mollifier on `ℝ⁶` (rev3 L542-543; B.2.8, Q7): smooth, nonnegative, of mass one, vanishing
off the open Euclidean unit ball `{‖x‖² + ‖v‖² < 1}`. -/
structure IsMollifier (ϕ : Phase → ℝ) : Prop where
  /-- Smoothness. -/
  contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϕ
  /-- Nonnegativity. -/
  nonneg : ∀ z, 0 ≤ ϕ z
  /-- Support in the open Euclidean unit ball of `ℝ⁶`. -/
  support : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1
  /-- Mass one. -/
  integral_eq_one : ∫ z, ϕ z = 1

/-- The mollification `φ_h ∗ g (z) = ∫ h^{-6} ϕ((z - z')/h) g(z') dz'` (rev3 `eq:g`; B.2.8). -/
noncomputable def mollify (ϕ : Phase → ℝ) (h : ℝ) (g : Phase → ℝ) (z : Phase) : ℝ :=
  ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * g z'

/-- The choice of the constant `C` in `eq:g` (rev3 L548; B.2.8): `C > 0` and
`|φ_h ∗ f_in - f_in| ≤ C h W/2` for every `h = 1/N`, `N ≥ 1`. -/
def MollifierConstant (ϕ : Phase → ℝ) (Cg : ℝ) (W fin : Phase → ℝ) : Prop :=
  0 < Cg ∧ ∀ N : ℕ, 1 ≤ N → ∀ z : Phase,
    |mollify ϕ (N : ℝ)⁻¹ fin z - fin z| ≤ Cg * (N : ℝ)⁻¹ * W z / 2

/-- `g_0 = (φ_h ∗ f_in + C h W)/(1 + C h)`, `h = 1/N` (rev3 `eq:g`, L544-546; B.2.8). -/
noncomputable def initialReference (ϕ : Phase → ℝ) (Cg : ℝ) (W fin : Phase → ℝ) (N : ℕ)
    (z : Phase) : ℝ :=
  (mollify ϕ (N : ℝ)⁻¹ fin z + Cg * (N : ℝ)⁻¹ * W z) / (1 + Cg * (N : ℝ)⁻¹)

/-- The reference density `g_t = g_0 ∘ φ_{0,t}` (rev3 `eq:g`, L544-546; B.2.8), for a family `φ`
of Vlasov characteristics (`φ 0 t z = φ_{0,t}(z)`). -/
noncomputable def referenceDensity (ϕ : Phase → ℝ) (Cg : ℝ) (W fin : Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (t : ℝ) (z : Phase) : ℝ :=
  initialReference ϕ Cg W fin N (φ 0 t z)

/-- The transported weight `W_t = W ∘ φ_{0,t}` (rev3 L514; B.2.8). -/
noncomputable def transportedWeight (W : Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (z : Phase) : ℝ :=
  W (φ 0 t z)

/-- rev3 L548 (Q7; B.2.8): for a datum of the class `eq:data` and a mollifier `ϕ` there is a
constant `C` with `|φ_h ∗ f_in - f_in| ≤ C h W/2` for every `h = 1/N`. -/
theorem exists_mollifierConstant {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hfin : IsLongDatum W n fin) {ϕ : Phase → ℝ} (hϕ : IsMollifier ϕ) :
    ∃ Cg : ℝ, MollifierConstant ϕ Cg W fin := by
  obtain ⟨C, hC, hb⟩ := hfin.exists_abs_mollify_sub_le hϕ.contDiff.continuous hϕ.nonneg
    hϕ.support hϕ.integral_eq_one
  refine ⟨2 * C, by positivity, fun N hN z => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key := hb (N : ℝ)⁻¹ (by positivity) (inv_le_one_of_one_le₀ hN1) z
  have e : 2 * C * (N : ℝ)⁻¹ * W z / 2 = C * (N : ℝ)⁻¹ * W z := by ring
  rw [e]
  exact key

/-- rev3 `eq:g`, R3.2.2 and `eq:score` (L544-564; B.2.8). For `ω ∈ {±1}`, `T > 0`, a datum
`(W, n, fin)` of `eq:data`, a mollifier `ϕ` and an admissible `Cg` there are `C`, `C_σ` and
`C_{s,α}` such that for every classical solution `f` with `f 0 = fin`, its characteristics `φ`,
every `N ≥ 2`, with `g = referenceDensity ϕ Cg W fin φ N`, `h = 1/N`,
`W_t = transportedWeight W φ t` and `ψ_t = score g t = ∇_v log g_t`:
* `(t, z) ↦ g_t(z)` is jointly `C¹` on `ℝ × ℝ⁶` (`g_0 ∈ C²`, the characteristic flow is `C¹` in
  `(t, z)`), and `(t, z) ↦ ψ_t(z)` is differentiable at every point of `(-1, T+1) × ℝ⁶` (the
  second derivatives of the flow, L530-533); these are the regularity hypotheses of
  `taylor_identity` (B.4.11, G51);
and for `t ∈ [-1, T+1]`:
* `g_t` is a positive `C²` probability density;
* `g_0 ≥ f_in/(1 + Ch)`, `g_t ≍ f_t + h W_t`, `|g_t - f_t| ≤ C h W_t`;
* `g_t + |∇g_t| + g_t |ψ_t|² ≤ C W_t` (`eq:score`, first part);
* for `σ > 0`: `|ψ_t| + |∇ψ_t| ≤ C_σ N^σ` (`eq:score`, `N^{o(1)}`, D16);
* for `0 < s < 1/2`, `0 < α < 1`: `|∇g_t| + h^{1-α}|∇²g_t| ≤ C_{s,α} g_t^{1-2s} W_t^{2s}`. -/
theorem referenceDensity_bounds {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {ϕ : Phase → ℝ} (hϕ : IsMollifier ϕ) {Cg : ℝ} (hCg : MollifierConstant ϕ Cg W fin) :
    ∃ C : ℝ, ∃ Cσ : ℝ → ℝ, ∃ Csα : ℝ → ℝ → ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N →
        ContDiff ℝ 1 (fun q : ℝ × Phase => referenceDensity ϕ Cg W fin φ N q.1 q.2) ∧
        (∀ t ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
          DifferentiableAt ℝ (fun q : ℝ × Phase => score (referenceDensity ϕ Cg W fin φ N) q.1 q.2)
            (t, z)) ∧
        ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
        ContDiff ℝ 2 (referenceDensity ϕ Cg W fin φ N t) ∧
        (∀ z, 0 < referenceDensity ϕ Cg W fin φ N t z) ∧
        (∫ z, referenceDensity ϕ Cg W fin φ N t z = 1) ∧
        (∀ z, fin z / (1 + Cg * (N : ℝ)⁻¹) ≤ referenceDensity ϕ Cg W fin φ N 0 z) ∧
        (∀ z, referenceDensity ϕ Cg W fin φ N t z ≤
            C * (f t z + (N : ℝ)⁻¹ * transportedWeight W φ t z) ∧
          f t z + (N : ℝ)⁻¹ * transportedWeight W φ t z ≤
            C * referenceDensity ϕ Cg W fin φ N t z) ∧
        (∀ z, |referenceDensity ϕ Cg W fin φ N t z - f t z| ≤
            C * (N : ℝ)⁻¹ * transportedWeight W φ t z) ∧
        (∀ z, referenceDensity ϕ Cg W fin φ N t z +
            ‖fderiv ℝ (referenceDensity ϕ Cg W fin φ N t) z‖ +
            referenceDensity ϕ Cg W fin φ N t z *
              ‖score (referenceDensity ϕ Cg W fin φ N) t z‖ ^ 2 ≤
            C * transportedWeight W φ t z) ∧
        (∀ σ : ℝ, 0 < σ → ∀ z, ‖score (referenceDensity ϕ Cg W fin φ N) t z‖ +
            ‖fderiv ℝ (score (referenceDensity ϕ Cg W fin φ N) t) z‖ ≤ Cσ σ * (N : ℝ) ^ σ) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ z,
          ‖fderiv ℝ (referenceDensity ϕ Cg W fin φ N t) z‖ +
              ((N : ℝ)⁻¹) ^ (1 - α) * ‖iteratedFDeriv ℝ 2 (referenceDensity ϕ Cg W fin φ N t) z‖ ≤
            Csα s α * referenceDensity ϕ Cg W fin φ N t z ^ (1 - 2 * s) *
              transportedWeight W φ t z ^ (2 * s)) :=
  refDensity_bounds_core hω hT hfin hϕ.contDiff hϕ.nonneg hϕ.support hϕ.integral_eq_one hCg.1
    hCg.2 (initialReference ϕ Cg W fin) (fun _ _ => rfl)

end CoulombCutoff
