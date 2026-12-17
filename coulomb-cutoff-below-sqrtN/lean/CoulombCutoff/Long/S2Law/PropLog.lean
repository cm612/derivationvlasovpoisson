module

public import CoulombCutoff.Long.S2Law.ReferenceDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Proposition 5 of rev3: correction of the logarithm (`prop:log`, `eq:fixed`)

Realises Proposition 5 of rev3 ("Correction of the logarithm", L668-681; node B.2.1): under the
assumptions of Theorem 1 there are a locally Lipschitz `P(t,Z)` and a nonnegative `R(t,Z)` with
`|𝔇_N P| + R` bounded by a power of `N` such that on `eq:occ`, with parameter `A`,
`|P| ≪ p`, `|𝓡 - 𝔇_N P| ≤ C A p + R` (`eq:fixed`), `C` independent of `A` and of the occupation
constants; and up to any time `t_* ≤ T` on which `λ ≤ Bp` and `max_i d(Z_i, Z̄_i) ≤ C_* η`
throughout, `∫_0^{t_*} R(t, Z(t)) dt ≪ p` except with probability `O_D(N^{-D})`, for fixed
`B, C_*, D > 0`.

Objects: `𝓡(t,Z) = -∑_i ψ_t(z_i)·ΔF_i`, `ΔF_i = F_i - E_t(x_i)` (`eq:log`, L575-579; `longRcal`,
general cutoff kernel `K_ε`), `ψ_t = ∇_v log g_t`, `μ_t = g_t dz`, `λ = log(F_N/G_t)` along the
path (`logRatio` with `g`), `g = referenceDensity` (B.2.8), `p = pLong β κ N`, `L = lScale N`,
`η = etaScale β N`, `eq:occ` = `OccupationCondition β C₁ C₂` (B.1.12).

Reading of the printed statement (mirrors the reviewed rev4 form `FixedTimeEstimate`, A.S2.8):
* "valid with parameter `A`" (L646-648): for `N ≥ N₀(A, C₁, C₂)` the exceptional set at time
  `t` (configurations satisfying `eq:occ` where `|P| ≤ L^{-c₁} p` or `|𝓡 - Q| ≤ C A p + R`
  fails, `LogCorrectionBad`) lies in the slice at `t` of a measurable `G ⊆ ℝ × Config N` of
  `μ_t^{⊗N}`-mass `≤ e^{-Ap}`, for every `t ∈ [0, T]`;
* "`|P| ≪ p`" is `|P| ≤ L^{-c₁} p` with `c₁ > 0` fixed (the `≲`-constant is absorbed by
  `N ≥ N₀(A, …)`); `C` and `c₁` are independent of `A`, `C₁`, `C₂`;
* `P, Q, R` are chosen after `f`, `N` and `K_ε`, and before `A` (as printed: `P` does not
  depend on `A`; §2.3 uses `A = 2 + ⌊λ_+/p⌋`, varying along the path); the constants
  `C, c₁, k`, the threshold function `N₀` and the functions `cR, CR` of `(B, C_*, D)` are
  chosen before `f`, `N`, `K_ε` (uniformity needed by Theorem 1);
* "locally Lipschitz `P` with `𝔇_N P`" is replaced, as in rev4 (D7), by an explicit `Q` with
  `P(t, Z(t)) - P(s, Z(s)) = ∫_s^t Q(r, Z(r)) dr` along a.e. path of every flow `Φ` of `K_ε`
  (G2: a locally Lipschitz `P` gives this with `Q` its derivative along the flow, and §2.3
  (L713-720) uses `P` only through this identity: the Gronwall step and the interpolation
  between mesh times, `|P(t, Z(t)) - P(s, Z(s))| ≤ N^k |t - s|`); `P` itself need not be
  continuous, and the clauses concern `t ∈ [0, T]` only, the interval used in §2.3;
* "`|𝔇_N P| + R` bounded by a power of `N`": `0 ≤ R` and `|Q| + R ≤ N^k` on `[0, T] × Config N`;
  `R` is jointly measurable (so that `∫ R` along paths is not a junk value);
* "`∫_0^{t_*} R ≪ p` except with probability `O_D(N^{-D})`": the `initialLaw`-measure of the
  `Z₀` for which some `t_* ∈ [0, T]` has `λ ≤ Bp` and `max_i d(Z_i, Z̄_i) ≤ C_* η` on `[0, t_*]`
  and `∫_0^{t_*} R > CR L^{-cR} p` is `≤ CR N^{-D}`, `cR, CR` depending on `B, C_*, D`;
* `κ ∈ (0, 10^{-5})` is a parameter (L610: `0 < κ < min(10^{-5}, ν)`); the choices `ϕ`, `Cg`
  of `eq:g` are parameters (B.2.8).
Differs from the paper: D3 (outer measure), D6 (`N ≥ 2` for the `O_D(N^{-D})` clause; the
fixed-time clause keeps "`N` large depending on `A`"), D7, D17, D19; the measurable `G` is a
strengthening needed by Fubini in §2.3 (as in rev4).

Main declarations: `longRcal`, `LogCorrectionBad`, `LogCorrectionStatement` (the theorem
`log_correction_holds` is in `CoulombCutoff/MainTheoremLong.lean`, from the assembly
`log_correction_of_pieces` of `Long/S4Pair/Assembly.lean`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev3 `eq:log` (L575-579; B.2.1): `𝓡(t, Z) = -∑_i ψ_t(z_i)·ΔF_i`, `ΔF_i = F_i(Z) - E_t(x_i)`,
`ψ_t = ∇_v log g_t` (`score g t`), `F_i` the force of the cutoff kernel `K_ε`. -/
noncomputable def longRcal (ω : ℝ) (f g : ℝ → Phase → ℝ) {N : ℕ} (Kε : Pos → Pos) (t : ℝ)
    (Z : Config N) : ℝ :=
  -∑ i, inner ℝ (score g t (Z i)) (particleForce Kε Z i - selfField ω f t (Z i).1)

/-- The exceptional set of `eq:fixed` at time `t` (rev3 L668-676; B.2.1): configurations
satisfying `eq:occ` with constants `C₁, C₂` where `|P(t,Z)| ≤ L^{-c₁} p` or
`|𝓡(t,Z) - Q(t,Z)| ≤ C A p + R(t,Z)` fails (`p = L^a`, `Q` the derivative of `P` along the
flow). -/
def LogCorrectionBad (ω : ℝ) (f g : ℝ → Phase → ℝ) {N : ℕ} (Kε : Pos → Pos)
    (P Q R : ℝ → Config N → ℝ) (β κ C c₁ A C₁ C₂ t : ℝ) : Set (Config N) :=
  {Z | OccupationCondition β C₁ C₂ Z ∧
    (lScale N ^ (-c₁) * pLong β κ N < |P t Z| ∨
      C * A * pLong β κ N + R t Z < |longRcal ω f g Kε t Z - Q t Z|)}

/-- **Proposition 5 of rev3** (`prop:log`, `eq:fixed`, L668-681; B.2.1); see the module
docstring for the reading of the quantifiers. -/
def LogCorrectionStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
  ∀ C₀ : ℝ, ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 100000),
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
  ∀ ϕ : Phase → ℝ, IsMollifier ϕ → ∀ Cg : ℝ, MollifierConstant ϕ Cg W fin →
  ∃ C c₁ k : ℝ, ∃ N₀ : ℝ → ℝ → ℝ → ℕ, ∃ cR CR : ℝ → ℝ → ℝ → ℝ,
    0 < c₁ ∧ (∀ B Cs D : ℝ, 0 < cR B Cs D) ∧
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∃ P Q R : ℝ → Config N → ℝ,
        Measurable (Function.uncurry R) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, 0 ≤ R t Z ∧ |Q t Z| + R t Z ≤ (N : ℝ) ^ k) ∧
        (∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
          ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
            ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
              IntervalIntegrable (fun r => Q r (Φ r Z₀)) volume s t ∧
              P t (Φ t Z₀) - P s (Φ s Z₀) = ∫ r in s..t, Q r (Φ r Z₀)) ∧
        (∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → N₀ A C₁ C₂ ≤ N →
          ∃ G : Set (ℝ × Config N), MeasurableSet G ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              LogCorrectionBad ω f (referenceDensity ϕ Cg W fin φ N) Kε P Q R β κ C c₁ A C₁ C₂ t ⊆
                Prod.mk t ⁻¹' G ∧
              Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
                  (Prod.mk t ⁻¹' G) ≤
                ENNReal.ofReal (Real.exp (-(A * pLong β κ N)))) ∧
        (∀ B Cs D : ℝ, 0 < B → 0 < Cs → 0 < D →
          ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
            initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
                (∀ t ∈ Set.Icc (0 : ℝ) ts,
                  logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N ∧
                  ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
                CR B Cs D * lScale N ^ (-cR B Cs D) * pLong β κ N <
                  ∫ t in (0 : ℝ)..ts, R t (Φ t Z₀)} ≤
              ENNReal.ofReal (CR B Cs D * (N : ℝ) ^ (-D)))

end CoulombCutoff
