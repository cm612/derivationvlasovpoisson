import Mathlib
import RepulsiveChaos.Blocks.Impulse
import RepulsiveChaos.Infra.Product
import RepulsiveChaos.Step.Exterior.Cover
import RepulsiveChaos.Step.Exterior.Bernstein
import RepulsiveChaos.Infra.Convex.DeterminantIntegrability
import RepulsiveChaos.Blocks.MixedBounds

/-!
# Part F, Level 1 (items 1.1-1.16 of `ISOLATED-PROOFS.md` section 17): statements

READ THIS FIRST.  Level 1 states the isolated analytic claims of Part F.  The paper's objects (Newton flow of the
`N` particles, reference characteristics, encounter weights `H_ik`, `B_ik`, `W^z_ij`, hatted impulses `Ĵ`) are NOT yet
defined in Lean (that is F-S1/F-S2 of `PLAN.md`, a Level 2 package).  Therefore every statement below is an
**interface statement**: the objects of the paper enter as abstract functions (`Pos`-valued paths, marks `Fin N → Phase`,
nonnegative tuple functions `T a` that depend on the marks of `support a` only, kernels with their derivative bounds),
and the hypotheses are exactly the inputs that the proof of record (`ISOLATED-PROOFS.md`) takes from the paper.
Each docstring says `ABSTRACTED:` (what is an abstract function instead of a paper object) and `INSTANCE:` (what the
Level 2 instantiation has to supply).  Scales are real parameters; the numerical scale conditions are the certificates
of `Certificates.lean`, so a "`≪`" of the paper is stated here as the explicit inequality with an explicit constant, or
as an explicit bound by the displayed sum of terms.  `L` is `RepulsiveChaos.logScale N = log (2 N)`.
Quantifier order everywhere: structural data and fixed constants, then `∃ C N₀`, then `N ≥ N₀`, then the datum.
`(⊤ : ℕ∞)` is used for smoothness, never `ContDiff ℝ ⊤`.  Edge checks (empty families, `n = 0`, zero lengths,
`rpow` of nonpositive numbers, non-integrable integrands, `∞` in `ℝ≥0∞`) are recorded in each docstring under `Edges`.
Mathlib names used by the routes are `#check`ed at the end.  Every proof is `sorry` except where marked **proved**.
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PartF.Level1

open RepulsiveChaos

universe u v

/-- radial vector field `x ↦ k(|x|) x/|x|` with `0 ↦ 0`: the form of `K_ε`, `D`, `K̃_ρ` (TeX L68-99: `K_ε(x) = ε⁻² g(|x|/ε) x/|x|`). -/
noncomputable def radialField (k : ℝ → ℝ) (x : Pos) : Pos :=
  if x = 0 then 0 else (k ‖x‖ / ‖x‖) • x

/-! ## 1.1  F88: normalisation `J_ij (R/ρ)` in `new:product` (L5766-5819) and the sums of `Z⁰` (L5740-5762) -/

/-- **1.1a `shell_translation_majorant`** (L5784-5800, "shell majorant").  Fix `σ ∈ (0,1)`.  There is `C = C(σ)` such that
for every `C₀ ≥ 0`, `0 < ε ≤ z`, `d ≥ 0` and every continuous `D : ℝ³ → ℝ³` supported in `B(0,2z)`, differentiable off `0`
with `‖D x‖ ≤ C₀ z⁻²·(|x|/z)^{1-σ}` and `‖DD x‖ ≤ C₀ z⁻³(1+(z/|x|)^σ)` in the core shell `z = ε`, resp.
`‖D x‖ ≤ C₀ z⁻²`, `‖DD x‖ ≤ C₀ z⁻³` for `z > ε`, there is a measurable `G ≥ 0` with
`‖D x - D y‖ ≤ G x + G y` whenever `‖x-y‖ ≤ d` and `∫ G ≤ C C₀ min z d`.
Route: three cases of the paper: `d ≥ z` (`G = |D|`, `‖D‖₁ ≤ C₀ z`); `d < z`, `z > ε`: mean value on segments
(`Convex.norm_image_sub_le_of_norm_fderivWithin_le`, split at the single point `0` using continuity), `G = C₀ C d z⁻³ 1_{|x|≤3z}`;
`d < z = ε`: `|x| ≥ 2d` mean value on a segment at distance `≥ |x|/2` from `0`, `|x| < 2d` direct bound; the integral
`∫_{|x|≤2d}(ε/d)^σ + ∫_{2d≤|x|≤3ε}(ε/|x|)^σ ≤ C(d³+ε³)ε^σ d^{-σ}` uses `σ < 3` (`lintegral` in polar coordinates,
`MeasureTheory.integral_fun_norm_addHaar`).  About 200 lines.  Compare the paper: `G_{z,d}` is the explicit
`C d z⁻³ 1_{|x|≤Cz}(1+1_{z=ε}(z/max(|x|,d))^σ)`; here only existence with the two properties is stated (the only ones used).
Edges: `d = 0` (`G = 0`), `d ≥ z`, `ε = z`; `D` need not be differentiable at `0` (core), only continuous: the case of a segment through
`0` for `z > ε` needs continuity (`hcont`).  `σ = 1` would also be true, `σ ≥ 3` false.  `C₀ = 0` forces `D = 0`.  The
`rpow` in the hypotheses is applied to `‖x‖/z ≥ 0`, resp. `z/‖x‖` with `x ≠ 0` only.  Size ~200 lines. [R] (measure of the case split, polar integral). -/
theorem shell_translation_majorant (σ : ℝ) (hσ : 0 < σ ∧ σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (C₀ ε z d : ℝ), 0 ≤ C₀ → 0 < ε → ε ≤ z → 0 ≤ d →
      ∀ D : Pos → Pos, Continuous D → (∀ x, 2 * z < ‖x‖ → D x = 0) →
      (∀ x, x ≠ 0 → DifferentiableAt ℝ D x) →
      (∀ x, ‖D x‖ ≤ C₀ * z ^ (-(2 : ℝ)) * (if z = ε then (‖x‖ / z) ^ (1 - σ) else 1)) →
      (∀ x, x ≠ 0 → ‖fderiv ℝ D x‖ ≤
          C₀ * z ^ (-(3 : ℝ)) * (1 + (if z = ε then (z / ‖x‖) ^ σ else 0))) →
      ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ x y, ‖x - y‖ ≤ d → ‖D x - D y‖ ≤ G x + G y) ∧
        ∫⁻ x, ENNReal.ofReal (G x) ≤ ENNReal.ofReal (C * C₀ * min z d) := by
  sorry

/-- **1.1b `product_estimate`** (`new:product`, L5766-5819, steps 2-4 of the proof of record).  ABSTRACTED: the full/frozen relative
positions `y_ij^{full}(t), y_ij^{frozen}(t)` of the `n` selected pairs are abstract functions `yF yZ e x t` of the offsets
`x : Fin n → ℝ³` (one free offset per pair, other endpoint frozen) and the time `t`; the shell majorants `G z d` (1.1a) are
given as a family `G : κ → ℝ → ℝ³ → ℝ≥0∞` indexed by a finite type `κ` of dyadic shells; `T_e` is the paper's
`q ∫ w_e 1 |D(y^{full}) - D(y^{frozen})| dt` after the majorant `|D x - D y| ≤ Σ_z (G_z x + G_z y)` (L5784-5800, hypothesis `hmaj`).
Hypotheses (the inputs `(A1)-(A3)` of the selected matching): `Ω` convex open (`∏ B(x̂_e,3R)`), the joint offset density is `≤ M₀^n`
on `Ω`, and for every choice of full/frozen per pair and all times in the supports `I e` the map
`Φ^{σ,t} : x ↦ (y_e^{σ_e}(x,t_e))_e` is `C¹` on `Ω` with `‖DΦ - id‖ ≤ δ ≤ 1/2` in the sup norm of `ℝ^{3n}` (row sums:
(A2) diagonal block, (A3) off-diagonal blocks).
Conclusion: `∫_Ω (∏_e ∫_{I e} w_e(t) Σ_z [G_z(d_e)(yF) + G_z(d_e)(yZ)] dt) π ≤ ∏_e 16 M₀ (∫_{I e} w_e) (Σ_z ∫ G_z(d_e))`;
the constants `2^n` (full/frozen), `8^n = (1-δ)^{-3n}` bound (Jacobian) and `M₀^n` are those of the paper ("absorbed in one absolute `C`").
Route: expand the product over `e` into `2^n` choices `σ` and `|κ|^n` shell choices; Tonelli to put the times outside; for fixed
times `near_identity_pushforward` (Level 0.4, T3) with `g = ∏_e G_{z_e}(d_e)(y_e)` and `∫ ∏_e = ∏_e ∫` (`lintegral_fintype_prod_eq_prod`
on `Fin n → Fin 3 → ℝ`).  About 150 lines.  INSTANCE: `D = K_ε - K̃_ρ`, `d_e = C R (B_i^* + B_j^*)`, `Σ_z ∫G_z ≤ C L d_e` by 1.1a and the shell
count `≤ C L` (`ρ/ε = N^{β-.565751}`), `∫ w_e 1 dt` gives `J_ij`; then `q R⁻³ (∫ w 1) C L d_e = C L J_ij (R/ρ)(B_i^*+B_j^*)`.
Edges: `n = 0` (both sides are `π` integrated over a point, `π ≤ M₀⁰ = 1`); `δ = 0`; `M₀ = ∞` (then `∞ · 0 = 0` in `ℝ≥0∞`; the
inequality is `∞`-consistent because `0 ≤ ∞`, and if the right side is `0` through a vanishing factor `∫G = 0`, every `G_z d = 0` a.e.,
so the left side is `0` a.e. by the change of variables); `I e = ∅`; `d_e = 0` (`G = 0`); non-measurable `π` is allowed (monotone
`lintegral`); `yF, yZ` must be jointly measurable (`hmeas`) for Tonelli.  Non-vacuity: `n = 1`, `y(x,t) = x`, `δ = 0`, `Ω` a ball. [R] (Fubini plus the block structure of `T3`). -/
theorem product_estimate {n : ℕ} {κ : Type v} [Fintype κ]
    (Ω : Set (Fin n → Fin 3 → ℝ)) (hc : Convex ℝ Ω) (ho : IsOpen Ω)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (π : (Fin n → Fin 3 → ℝ) → ℝ≥0∞) {M₀ : ℝ≥0∞} (hπ : ∀ x ∈ Ω, π x ≤ M₀ ^ n)
    (I : Fin n → Set ℝ) (hI : ∀ e, MeasurableSet (I e)) (w : Fin n → ℝ → ℝ≥0∞) (hw : ∀ e, Measurable (w e))
    (d : Fin n → ℝ) (G : κ → ℝ → (Fin 3 → ℝ) → ℝ≥0∞) (hG : ∀ z r, Measurable (G z r))
    (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (hmeas : ∀ σ : Fin n → Bool, Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 3 → ℝ) =>
      fun e => if σ e then yF e p.2 (p.1 e) else yZ e p.2 (p.1 e)))
    (hΦ : ∀ (σ : Fin n → Bool) (t : Fin n → ℝ), (∀ e, t e ∈ I e) →
      ContDiffOn ℝ 1 (fun x => fun e => if σ e then yF e x (t e) else yZ e x (t e)) Ω ∧
      ∀ x ∈ Ω, ‖fderiv ℝ (fun x => fun e => if σ e then yF e x (t e) else yZ e x (t e)) x -
        ContinuousLinearMap.id ℝ (Fin n → Fin 3 → ℝ)‖ ≤ δ) :
    ∫⁻ x in Ω, (∏ e, ∫⁻ t in I e, w e t * ∑ z, (G z (d e) (yF e x t) + G z (d e) (yZ e x t))) * π x ≤
      ∏ e, (16 * M₀ * (∫⁻ t in I e, w e t) * ∑ z, ∫⁻ y, G z (d e) y) := by
  sorry

/-- **1.1c `moment_kernel_exists`** (existence of `D = K_ε - K̃_ρ`, L5352-5372, T5 "existence of `D`").  Fixed absolute data (before everything):
`χ₀` smooth, `= 0` on `(-∞,3/4]`, `= 1` on `[1,∞)`; four smooth nonnegative nonzero bumps `ψ_l` supported in the disjoint ordered open intervals
`(a_l,b_l) ⊆ (1/2,3/4)`.  There is `C` (depending on these and on `C₁` only) such that for all `0 < ε ≤ ρ/2` and every radial profile `k` (continuous on
`(0,∞)`) with `k r = r⁻²` for `r ≥ ε` and `|k r| ≤ C₁ r⁻²`, there are coefficients `c_l`, `|c_l| ≤ C`, such that with
`K̃ = radialField (r ↦ r⁻² (χ₀(r/ρ) + Σ c_l ψ_l(r/ρ)))` and `D = radialField k - K̃`: `D = 0` outside `B_ρ`, `‖D x‖ ≤ C (ε+‖x‖)⁻²`, and
`∫ L(x,…,x) D(x) dx = 0` for all `j < 8` and continuous `j`-linear `L` (moment conditions of order `< 8`).
Route: even `j` by oddness; odd `j` reduce by radial symmetry to the four scalar equations `Σ_l M_{jl} c_l = β_j` (`j = 1,3,5,7`), `M_{jl} = ∫ u^j ψ_l(u) du`,
`det M > 0` by Level 0 `moment_matrix_det_pos` with `s = (1,3,5,7)` (the paper's "Vandermonde in the ordered squared radii" is the same determinant); `|β_j| ≤ C C₁`.  About 250 lines.
Edges: `ρ` and `ε` positive; `ε ≤ ρ/2` is needed so that `K_ε = K` on `supp ψ_l(·/ρ)` (r ≥ ρ/2 ≥ ε); the profile need only be continuous (the
vector field is integrable because `|k| ≤ C₁ r⁻²` and `r⁻²` is integrable at `0` in `ℝ³`); the value of `D` at `0` is `0` by `radialField`.  Non-vacuous: `k = r ↦ r⁻²` for `r ≥ ε` extended linearly.
Compare the paper: it takes `l = 1..4` bumps (`m = 8`); the statement is for `m = 8` and four bumps (the two numbers are tied: `j ∈ {1,3,5,7}`). [R] (tensor moments of a radial field).
Correction (auditor 2, 2026-12-24): the profile bound was `|k r| ≤ C₁ r⁻²`, which is FALSE (then `D = k` near 0 is unbounded, contradicting `‖D x‖ ≤ C (ε+‖x‖)⁻²`; refuted in Lean, `aud3/c2.lean`).  Now `|k r| ≤ C₁ (ε+r)⁻²`, which the instance `K_ε = ε⁻² g(r/ε)` satisfies. -/
theorem moment_kernel_exists (χ₀ : ℝ → ℝ) (hχ₀ : ContDiff ℝ (⊤ : ℕ∞) χ₀) (hχ0 : ∀ r ≤ 3 / 4, χ₀ r = 0)
    (hχ1 : ∀ r, 1 ≤ r → χ₀ r = 1) (ψ : Fin 4 → ℝ → ℝ) (a b : Fin 4 → ℝ)
    (hψ : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (ψ l)) (hψ0 : ∀ l u, 0 ≤ ψ l u) (hψne : ∀ l, ∃ u, ψ l u ≠ 0)
    (hψs : ∀ l u, ψ l u ≠ 0 → a l < u ∧ u < b l) (ha : ∀ l, 1 / 2 ≤ a l) (hab : ∀ l, a l < b l)
    (hb34 : ∀ l, b l ≤ 3 / 4) (hord : ∀ l l' : Fin 4, l < l' → b l ≤ a l') (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ρ : ℝ, 0 < ε → 2 * ε ≤ ρ → ∀ k : ℝ → ℝ, ContinuousOn k (Ioi 0) →
      (∀ r, ε ≤ r → k r = (r ^ 2)⁻¹) → (∀ r, 0 < r → |k r| ≤ C₁ * ((ε + r) ^ 2)⁻¹) →
      ∃ c : Fin 4 → ℝ, (∀ l, |c l| ≤ C) ∧
        have D : Pos → Pos := fun x => radialField k x -
          radialField (fun r => (r ^ 2)⁻¹ * (χ₀ (r / ρ) + ∑ l, c l * ψ l (r / ρ))) x
        (∀ x, ρ < ‖x‖ → D x = 0) ∧ (∀ x, ‖D x‖ ≤ C * (ε + ‖x‖) ^ (-(2 : ℝ))) ∧
        ∀ j < 8, ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos) ℝ,
          ∫ x, L (fun _ => x) • D x = 0 := by
  sorry

/-! ## 1.2  F107: signed outer shift `sg:sum` (L8778-9190) -/

/-- **1.2a `kernel_shift_derivatives`** (sub-claim (S1) of `sg:sum`, L8800-8900, with the T4 scaling).  ABSTRACTED: the receiver/source
relative position `y x = x_ik(x)` (a function of the offset `x` of the receiver, on the ball `B(x̂,3R)`) and the shift
`U x = U_i - U_k` (the linearised displacement by the hatted impulses, `‖U‖ ≤ Δ`, `‖D^a U‖ ≤ Δ`, `a = 1,2`, dimensionless derivatives) are abstract
`C³` maps.  For `K` with `‖D^r K z‖ ≤ C_r (R+‖z‖)^{-2-r}` (`r ≤ 3`), `R ≤ 1`, `‖Dy - I‖ ≤ 1/2`, `‖D²y‖ ≤ A R⁻¹`, and the comparability
`R + ‖y x + θ U x‖ ≥ c (R + ‖y x̂‖)` for all `θ ∈ [0,1]`: for `m = 0,1,2` and `x` in the ball
`‖D^m [K(y+U) - K(y)] (x)‖ ≤ C R^{-m} (R + ‖y x̂‖)^{-3} Δ`, `C = C(C_r, A, c)`.
Route: `K(y+U) - K(y) = ∫₀¹ DK(y + θU)[U] dθ`, Faà di Bruno (Level 0 `faa_di_bruno_scaling`, T4, applied to `DK` with shifted exponents) and the exponent identity `(R+r)^{-4}Δ ≤ R^{-1}(R+r)^{-3}Δ`; `R ≤ 1` is used for
`(R+r)^{-3}‖D_xU‖ ≤ R^{-1}(R+r)^{-3}Δ`.  About 200 lines.  INSTANCE: summing over `k` against `q τ` gives `Q_i`, `|Q| + τ|Q̇| + R‖D_xQ‖ + R²‖D²_xQ‖ ≤ C d'` (the time derivative is the same
bound without the factor `τ`).
Edges: `Δ = 0` (conclusion `0`); `R ≤ 1` is necessary (for `R > 1` the dimensionless `D_xU` term is not `≤ R⁻¹ Δ`); `m = 0` needs only the mean value; `c > 0`,
`A ≥ 0`.  `iteratedFDerivWithin` on an open ball is the unique-differential case.  Non-vacuous: `U = 0`. [R] (iterated derivatives of a composite).
Correction (auditor 2, 2026-12-24): hypothesis `Δ ≤ 1` added.  Without it the statement is FALSE for `m = 2`: the term `D²K(y+U)[DU,DU]` is quadratic in `Δ` (`R = 1`, `xh = 0`, `y = id`, `U = Δ (sin x_i)_i`, `K = (1+|z|²)⁻¹ e₀`: `D²F(0)[e,e] = (2Δ+Δ²) D²K(0)[e,e]` against the claimed `C Δ`).  With `Δ ≤ 1`, `Δ² ≤ Δ`.  Paper check (L8905, `sg:sum`): "Use `Δ₀ ≪ ρ`" with `|Q|+τ|Q̇| ≲ Δ₀`; so the instance has `Δ = Δ₀/(unit) ≪ ρ`, strictly stronger than `Δ ≤ 1` as soon as the length scale `ρ ≤ 1` (to be confirmed at Level 2: units of `U` against `R`). -/
theorem kernel_shift_derivatives (Cs : ℕ → ℝ) (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R Δ : ℝ), 0 < R → R ≤ 1 → 0 ≤ Δ → Δ ≤ 1 → ∀ (K : Pos → Pos), ContDiff ℝ 3 K →
      (∀ r ≤ 3, ∀ z, ‖iteratedFDeriv ℝ r K z‖ ≤ Cs r * (R + ‖z‖) ^ (-(2 : ℝ) - r)) →
      ∀ (xh : Pos) (y U : Pos → Pos), ContDiffOn ℝ 3 y (ball xh (3 * R)) →
        ContDiffOn ℝ 3 U (ball xh (3 * R)) →
        (∀ x ∈ ball xh (3 * R), ‖fderivWithin ℝ y (ball xh (3 * R)) x - ContinuousLinearMap.id ℝ Pos‖ ≤ 1 / 2) →
        (∀ x ∈ ball xh (3 * R), ‖iteratedFDerivWithin ℝ 2 y (ball xh (3 * R)) x‖ ≤ A * R⁻¹) →
        (∀ x ∈ ball xh (3 * R), ‖U x‖ ≤ Δ) →
        (∀ a, 1 ≤ a → a ≤ 2 → ∀ x ∈ ball xh (3 * R), ‖iteratedFDerivWithin ℝ a U (ball xh (3 * R)) x‖ ≤ Δ) →
        (∀ x ∈ ball xh (3 * R), ∀ θ ∈ Icc (0 : ℝ) 1, c * (R + ‖y xh‖) ≤ R + ‖y x + θ • U x‖) →
        ∀ m ≤ 2, ∀ x ∈ ball xh (3 * R),
          ‖iteratedFDerivWithin ℝ m (fun x => K (y x + U x) - K (y x)) (ball xh (3 * R)) x‖ ≤
            C * R ^ (-(m : ℝ)) * (R + ‖y xh‖) ^ (-(3 : ℝ)) * Δ := by
  sorry

/-- **1.2b `first_order_cancellation`** (sub-claim (S3) of `sg:sum`, L8830-8860, "first order Taylor of `T`").
`D : ℝ³ → ℝ³` continuous, vanishing outside `B_ρ`, odd, `C¹` off `0` with `‖DD‖` integrable (the core `‖DD x‖ ≲ |x|^{-σ}`, `σ < 1`).  For a `C²`
tensor field `T : ℝ³ → (ℝ³ →L ℝ³)` on `B̄_ρ` with `‖D²T‖ ≤ K₂`: `‖∫ Σ_m ⟨DD(Y) e_m, T(Y) e_m⟩ dY‖ ≤ 2 K₂ ρ² ∫ ‖DD‖`.
Route: `∫ ∂_m D_n = 0` (compact support, `W^{1,1}`: the origin is removable) kills the `T(0)` term; `∫ Y_l ∂_m D_n = -δ_{lm} ∫ D_n = 0`
(integration by parts, `D` odd) kills the term `DT(0) Y`; the Taylor remainder is `≤ ½ K₂ |Y|²` (`taylor_mean_remainder_lagrange` along the segment, Level 0 `moment_cancellation` with `m = 2` is the
analogous statement for `D` itself); `|tr(AᵀB)| ≤ 3‖A‖‖B‖` gives the constant `3/2 ≤ 2`.  About 200 lines (the integration by parts for a `W^{1,1}` field with a point singularity is the cost).
INSTANCE: `T` = score `×` bump density `×` `Q` `×` inverse Jacobian `×` marker with `|D²T| ≤ C_L N^{4ζ} R⁻²|T|`-scale, `ρ² ‖DD‖₁ ≤ C L ρ²`.
Edges: `ρ > 0`; `K₂ ≥ 0` forced by the hypothesis on a nonempty ball; `D' ∉ L¹` is excluded by `hint` (else the right side `0` could be below a nonzero left side, since a non-integrable
Bochner integral is `0` but the product could still integrate); `T` need only be `C²` on the closed ball because `DD = 0` a.e. outside.  `D` odd is necessary (for `D(x) = x` times a bump the first moment `-∫D_n δ_lm` does not vanish).  Non-vacuous: `D(x) = x φ(|x|)`.  [R] -/
theorem first_order_cancellation {ρ K₂ : ℝ} (hρ : 0 < ρ) (D : Pos → Pos) (hDc : Continuous D)
    (hsupp : ∀ x, ρ < ‖x‖ → D x = 0) (hodd : ∀ x, D (-x) = -D x)
    (hdiff : ∀ x, x ≠ 0 → DifferentiableAt ℝ D x) (hint : Integrable (fun x => ‖fderiv ℝ D x‖))
    (T : Pos → (Pos →L[ℝ] Pos)) (hT : ContDiffOn ℝ 2 T (closedBall 0 ρ))
    (hT2 : ∀ x ∈ closedBall (0 : Pos) ρ, ‖iteratedFDerivWithin ℝ 2 T (closedBall 0 ρ) x‖ ≤ K₂) :
    ‖∫ Y, ∑ m : Fin 3, inner ℝ (fderiv ℝ D Y (EuclideanSpace.single m 1)) (T Y (EuclideanSpace.single m 1))‖ ≤
      2 * K₂ * ρ ^ 2 * ∫ Y, ‖fderiv ℝ D Y‖ := by
  sorry

/-! ## 1.3  F71: exceptional spatial cover (L4645-4764) -/

/-- **1.3a `grid_interpolation`** (R2, "polynomial grids with smooth interpolation").  `F` is `Λ`-Lipschitz on `S`, `Γ` is a `δ`-net of `S` and
`‖F γ‖ ≤ B/2` on `Γ`: then `‖F s‖ ≤ B/2 + Λ δ` on `S`, hence `≤ B` once `Λ δ ≤ B/2`.  Route: triangle inequality.  Edges: `S = ∅`; `Γ = ∅` forces `S = ∅`;
`δ = 0` means `S ⊆ Γ`.  INSTANCE: `F` the centred shell field on `[b,b+h] × B(0,CL²)`, `Λ = N^{c₁}` (`|∂_t F| + |∇_x F| ≤ N^{c₁}`), spacing `N^{-c₁}B/2`.  **proved** -/
theorem grid_interpolation {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E] (F : α → E) {Λ : NNReal}
    (S Γ : Set α) (hF : LipschitzOnWith Λ F S) (δ B : ℝ) (hΓS : Γ ⊆ S)
    (hnet : ∀ s ∈ S, ∃ γ ∈ Γ, dist s γ ≤ δ) (hΓ : ∀ γ ∈ Γ, ‖F γ‖ ≤ B / 2) :
    ∀ s ∈ S, ‖F s‖ ≤ B / 2 + Λ * δ := by
  intro s hs
  obtain ⟨γ, hγ, hd⟩ := hnet s hs
  have h1 : ‖F s - F γ‖ ≤ Λ * dist s γ := by
    have := hF.dist_le_mul s hs γ (hΓS hγ)
    rwa [dist_eq_norm] at this
  have h2 : (Λ : ℝ) * dist s γ ≤ Λ * δ := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg _)
  calc ‖F s‖ ≤ ‖F γ‖ + ‖F s - F γ‖ := by
        have := norm_add_le (F γ) (F s - F γ); simpa using this
    _ ≤ B / 2 + Λ * δ := by linarith [hΓ γ hγ]

/-- **1.3b `mean_bias_bound`** (R3, L4700-4720): the mean field of the cut-off particle differs from the Coulomb mean field by `O(q + ε²)`.
`Kε` and `Δ` are the cut kernel and the odd remainder `K - Kε` (odd, supported in `B_ε`, `∫ ‖Δ‖ |u| ≤ C_Δ ε²`), `ρ` an `ℓ`-Lipschitz density,
`E x = ∫ (Kε + Δ)(u) ρ(x-u) du`, `|Kε * ρ| ≤ C_K`.  Then `‖E x - (1-q) (Kε * ρ) x‖ ≤ q C_K + C_Δ ε² ℓ`.
Route: `∫ Δ(u) ρ(x) du = 0` by oddness, then `|ρ(x-u) - ρ(x)| ≤ ℓ|u|`.  About 40 lines.
Edges: `ε > 0` (support of `Δ`); `ℓ ≥ 0`; `Δ` integrable is part of `hΔint` (else the Bochner integral is `0`, still consistent); `q` of any sign.  **ABSTRACTED**: the
paper writes `E_t = K * ρ_t` and the particle projection `(1-q) K_ε * ρ_t`. [no risk]
Correction (auditor 2, 2026-12-24): hypothesis `0 ≤ ℓ` added; for `ℓ < 0` (`toNNReal ℓ = 0`) the statement is false (`Kε = Δ = ρ = 0`, `CΔ = 1`, `ℓ = -1`: `0 ≤ -1`), refuted in Lean (`aud3/c1.lean`). -/
theorem mean_bias_bound {ε q CΔ CK ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 ≤ ℓ) (Kε Δ : Pos → Pos) (ρ : Pos → ℝ)
    (hΔint : Integrable (fun u => ‖Δ u‖ * ‖u‖)) (hΔs : ∀ u, ε < ‖u‖ → Δ u = 0) (hΔodd : ∀ u, Δ (-u) = -Δ u)
    (hΔm : ∫ u, ‖Δ u‖ * ‖u‖ ≤ CΔ * ε ^ 2) (hρ : LipschitzWith (Real.toNNReal ℓ) ρ)
    (hKint : ∀ x, Integrable (fun u => ρ (x - u) • Kε u)) (hΔint' : ∀ x, Integrable (fun u => ρ (x - u) • Δ u))
    (hK : ∀ x, ‖∫ u, ρ (x - u) • Kε u‖ ≤ CK) (x : Pos) :
    ‖(∫ u, ρ (x - u) • (Kε u + Δ u)) - (1 - q) • ∫ u, ρ (x - u) • Kε u‖ ≤ |q| * CK + CΔ * ε ^ 2 * ℓ := by
  sorry

/-- clipping of a vector at radius `s` (`F71`, "projected on `B(0, 2t_*)`"). -/
noncomputable def clipVec (s : ℝ) (a : Pos) : Pos := if ‖a‖ ≤ s then a else (s / ‖a‖) • a

/-- **1.3c `clipping_bias`** (R4): clipping a random vector `a` at radius `s > 0` (`cl s a = a` if `‖a‖ ≤ s`, else `(s/‖a‖) a`) changes the mean by at most
`E‖a‖²/s` (Chebyshev: `‖a - cl a‖ = (‖a‖ - s)₊ ≤ ‖a‖²/s`).  Needs `‖a‖² ∈ L¹` (else the right side is the junk value `0`).  **proved** (auditor 2, 12 lines).
Edges: `s > 0` (for `s = 0`, `cl = 0`); `μ` any measure.  **ABSTRACTED**: `a = a_ik` with `N E‖a_ik‖² ≤ C_L q h`, so the bias is `C_L q h/t_*`. -/

theorem clipping_bias {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s : ℝ} (hs : 0 < s) (a : Ω → Pos)
    (ha : Measurable a) (h2 : Integrable (fun ω => ‖a ω‖ ^ 2) μ) :
    ∫ ω, ‖a ω - clipVec s (a ω)‖ ∂μ ≤ (∫ ω, ‖a ω‖ ^ 2 ∂μ) / s := by
  rw [← integral_div]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _)
    (h2.div_const s) (Filter.Eventually.of_forall fun ω => ?_)
  show ‖a ω - clipVec s (a ω)‖ ≤ ‖a ω‖ ^ 2 / s
  rw [le_div_iff₀ hs]
  unfold clipVec
  by_cases h : ‖a ω‖ ≤ s
  · rw [if_pos h]; simp
  · rw [if_neg h]
    push_neg at h
    have hn : 0 < ‖a ω‖ := lt_trans hs h
    have : a ω - (s / ‖a ω‖) • a ω = (1 - s / ‖a ω‖) • a ω := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by rw [sub_nonneg, div_le_one hn]; exact h.le)]
    have : (1 - s / ‖a ω‖) * ‖a ω‖ = ‖a ω‖ - s := by field_simp
    rw [this]
    nlinarith [sq_nonneg (‖a ω‖ - s)]

/-- **1.3d `near_cover_probability`** (F71 (i): near cover, L4645-4700; R1 + Bernstein step + union bound).
ABSTRACTED: the clipped near impulse `a_ik` of the paper is a measurable function `a z z'` of the mark `z` of the receiver and `z'` of the source at
time `b` (straight flights of one step); `Bad Z` is the set of slow receivers (`‖v‖ ≤ L²`) whose centred clipped near row `Σ_{k≠i}(a(Z_i,Z_k) - m(Z_i))`,
`m z = ∫ a z z' dμ`, exceeds `thr`.  Hypotheses (all inputs of the proof): `‖a‖ ≤ 2 t_*` (clip), fast sources contribute `0` (they are treated by the arclength cover, `O_a(p)` further balls),
locality `a z z' ≠ 0 → ‖x - x'‖ ≤ ℓ` for slow receivers (`ℓ = (1+2L²)h`), variance `N ∫‖a z ·‖² ≤ σ2` (`σ2 = C_L q h`), mean `‖m z‖ ≤ mInf ≤ t_*/n`, separation `ρs > 2ℓ`.
If `λ > 0` satisfies `3(√(2 σ2 λ) + 2 t_* λ) + t_* ≤ thr` then
`P(Bad is not covered by fewer than n balls of radius ρs centred at members of Bad) ≤ 6 (6N)^n e^{-nλ}`.
Route: `bad_cover` (Part D, `Step/Exterior/Cover.lean`; the covering is exactly its conclusion); for a fixed separated `n`-tuple `i`, signs `σ_r` and coordinates `e_r` (`6^n` choices) put `Y(z') = (Σ_r σ_r e_r·(a(z_r,z') - m z_r)) e₀`,
condition on the marks of `i` (Fubini over `Fin N = I ⊔ Iᶜ`), at most one `r` has `a(z_r, z') ≠ 0` (separation), so `|Y| ≤ 3 t_*`, `∫‖Y‖² ≤ nσ2/N`, and `fibre_signed_vector` (Part D, `Step/Exterior/Bernstein.lean`) with `t = nλ`
gives `6 e^{-nλ}`; the mutual interaction of the receivers is `0` and their centring costs `(n-1) mInf ≤ t_*`; union over `N^n · 6^n`.  About 200 lines.
INSTANCE: `n = ⌈p⌉`, `thr = L^C t_*`, `σ2 = C_L q h`, `t_*² ≥ N^{c} q h` (the binding row `q h/t_*² ≪ 1`, gap `5.8e-5`), `λ = c L^{C}`, `C ≥ 3`: the bound is `≤ e^{-a p}` for `N ≥ N₀(a, C)`.
Edges: `n ≤ N` is not assumed (if `n > N` no `n`-tuple exists and the probability is `0`); `n ≥ 1`; `σ2 = 0` allowed; `t_* > 0`; `thr` large.  Non-vacuous: `a` supported where `‖x-x'‖ ≤ ℓ`.
Compare the paper: the paper says "contained in `≤ ⌈p⌉` balls"; here `n = ⌈p⌉` and `card < n`, as in `bad_cover`. [R] -/
theorem near_cover_probability {N n : ℕ} (hn : 1 ≤ n) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (a : Phase → Phase → Pos) (ha : Measurable (Function.uncurry a))
    {L ℓ ts σ2 mInf thr ρs lam : ℝ} (hts : 0 < ts) (hclip : ∀ z z', ‖a z z'‖ ≤ 2 * ts)
    (hfast : ∀ z z', L ^ 2 < ‖z'.2‖ → a z z' = 0)
    (hloc : ∀ z z', ‖z.2‖ ≤ L ^ 2 → a z z' ≠ 0 → ‖z.1 - z'.1‖ ≤ ℓ) (hρs : 2 * ℓ < ρs) (hℓ : 0 ≤ ℓ)
    (hvar : ∀ z, ‖z.2‖ ≤ L ^ 2 → (N : ℝ) * ∫ z', ‖a z z'‖ ^ 2 ∂μ ≤ σ2) (hσ2 : 0 ≤ σ2)
    (hmean : ∀ z, ‖z.2‖ ≤ L ^ 2 → ‖∫ z', a z z' ∂μ‖ ≤ mInf) (hmn : n * mInf ≤ ts)
    (hlam : 0 < lam) (hthr : 3 * (Real.sqrt (2 * σ2 * lam) + 2 * ts * lam) + ts ≤ thr) :
    have Bad : (Fin N → Phase) → Finset (Fin N) := fun Z => Finset.univ.filter (fun i =>
      ‖(Z i).2‖ ≤ L ^ 2 ∧ thr < ‖∑ k ∈ Finset.univ.erase i, (a (Z i) (Z k) - ∫ z', a (Z i) z' ∂μ)‖)
    (Measure.pi fun _ : Fin N => μ)
      {Z | ¬ ∃ M ⊆ Bad Z, M.card < n ∧ ∀ k ∈ Bad Z, ∃ b ∈ M, ‖(Z k).1 - (Z b).1‖ ≤ ρs} ≤
        ENNReal.ofReal (6 * (6 * (N : ℝ)) ^ n * Real.exp (-(n * lam))) := by
  sorry

/-- **1.3e `far_cover_probability`** (F71 (ii): far cover, dyadic `y ∈ [h,1]`, `B ≥ a_th`, L4720-4764).  Same mechanism with fixed test points: `Γ` a finite (polynomial) grid of
space-time points with positions `pos γ`; `a γ z'` the shell-field response of a source of mark `z'` at `γ` (slow sources only), centred `m γ = ∫ a γ dμ`; `Bad Z = {γ : thr < ‖Σ_{k} (a γ (Z k) - m γ)‖}`.
Hypotheses: `‖a γ z'‖ ≤ b₀` (`b₀ = C q/y²`), locality `a γ z' ≠ 0 → ‖x' - pos γ‖ ≤ ℓ` (`ℓ = (1+L²) y`), variance `N ∫‖a γ‖² ≤ σ2` (`σ2 = C q/y`),
`ρs > 2ℓ`; if `3(√(2 σ2 λ) + (2/3)·... )` — precisely `3(√(2σ2λ) + 2 b₀ λ) ≤ thr` — then
`P(Bad not covered by fewer than n balls of radius ρs around points of Bad) ≤ 6 (6|Γ|)^n e^{-nλ}`.
Route: as 1.3d, no receiver conditioning (the points are deterministic), maximal separated subfamily argument (the same as `bad_cover`, for points); `|Γ| ≤ N^C`.  About 150 lines.
INSTANCE: the numbers of balls `n = ⌈C_a (p/(N y B²) + p/(N y² B))⌉`; the binding corner is `N h a_th² = N^{5.8e-5}`; volume `n y³ = p q (y²/B² + y/B)`.
Edges: `Γ = ∅` (probability `0`); `n > |Γ|`; fast sources excluded here and counted separately (`≤ C a p/(N y² B)` balls). [R] -/
theorem far_cover_probability {N n : ℕ} (hn : 1 ≤ n) {Γ : Type*} [Fintype Γ] (pos : Γ → Pos)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (a : Γ → Phase → Pos) (ha : ∀ γ, Measurable (a γ))
    {ℓ b₀ σ2 thr ρs lam : ℝ} (hb₀ : 0 < b₀) (hbd : ∀ γ z', ‖a γ z'‖ ≤ b₀)
    (hloc : ∀ γ z', a γ z' ≠ 0 → ‖z'.1 - pos γ‖ ≤ ℓ) (hρs : 2 * ℓ < ρs) (hℓ : 0 ≤ ℓ)
    (hvar : ∀ γ, (N : ℝ) * ∫ z', ‖a γ z'‖ ^ 2 ∂μ ≤ σ2) (hσ2 : 0 ≤ σ2)
    {mInf : ℝ} (hmean : ∀ γ, ‖∫ z', a γ z' ∂μ‖ ≤ mInf) (hmn : n * mInf ≤ b₀)
    (hlam : 0 < lam) (hthr : 3 * (Real.sqrt (2 * σ2 * lam) + 2 * b₀ * lam) ≤ thr) :
    have Bad : (Fin N → Phase) → Finset Γ := fun Z => Finset.univ.filter (fun γ =>
      thr < ‖∑ k : Fin N, (a γ (Z k) - ∫ z', a γ z' ∂μ)‖)
    (Measure.pi fun _ : Fin N => μ)
      {Z | ¬ ∃ M ⊆ Bad Z, M.card < n ∧ ∀ γ ∈ Bad Z, ∃ γ' ∈ M, ‖pos γ - pos γ'‖ ≤ ρs} ≤
        ENNReal.ofReal (6 * (6 * (Fintype.card Γ : ℝ)) ^ n * Real.exp (-(n * lam))) := by
  sorry

/-! ## 1.4  F44: recipients of impulse from displaced labels (L2874-3082) -/

/-- **1.4a `random_subset_hits`** (K2 existence sampling here, and W1 of 1.13: probabilistic method).  Finite set `T` of tests ((partner, slab) pairs), each kept independently with
probability `π = min 1 (L2/m)`.  Recipients `r ∈ R` carry two sets `A r, B r ⊆ T` (the two time-separated sets of 1.4 K1) of size `≥ c₂ m`; tests are
partitioned in slabs `slab : T → S`, `λ s ≥ π |slab⁻¹ s|`.  If `2|R| e^{-c₂ L2} + 1/4 + Σ_s 2^{-2eλ_s} < 1`, there is a selection `Sel` which hits both sets of every recipient,
has `|Sel| ≤ 4 π |T|` and fewer than `2eλ_s` tests in each slab `s`.
Route: product of Bernoulli (`PMF.bernoulli`, `Measure.pi`), `(1-π)^{|A|} ≤ e^{-π|A|} ≤ e^{-c₂L2}` (Level 0 `sampling_miss_prob`), Markov for the total (`P(X > 4E) ≤ 1/4`), `row_sum_tail`
(Level 0) with `t = 2eλ_s`, `(e λ/t)^t = 2^{-t}`, union bound, `∃` from positive probability.  About 120 lines.
Edges: `m > 0`; `L2 ≥ 0`; if `L2 ≥ m` then `π = 1` and `Sel = T`; `R = ∅`; `λ_s > 0` (needed: for `λ_s = 0` the strict slab bound `< 0` is impossible); `A r` with `c₂ m > |T|`
is impossible; the hypothesis `hfail` then fails (with `c₂ ≤ 0` the first term is `≥ 2|R| ≥ 1` unless `R = ∅`).  **ABSTRACTED**: `T` is the finite set of tests (the paper's lists have `O_L(m)` elements per
partner pair); INSTANCE: `L2 = L²`, `2|R| e^{-c₂ L²} ≤ 2N^{1-c₂ L} ≤ N^{-A}`.  Used also by 1.13 (W1) with `π = ρ_Q`. [R] -/
theorem random_subset_hits {T R S : Type*} [Fintype T] [DecidableEq T] [Fintype R] [Fintype S] [DecidableEq S] (slab : T → S)
    (A B : R → Finset T) (m c₂ L2 : ℝ) (hm : 0 < m) (hL2 : 0 ≤ L2)
    (hA : ∀ r, c₂ * m ≤ (A r).card) (hB : ∀ r, c₂ * m ≤ (B r).card) (lam : S → ℝ) (hlam0 : ∀ s, 0 < lam s)
    (hlam : ∀ s, min 1 (L2 / m) * ((Finset.univ.filter (fun t => slab t = s)).card : ℝ) ≤ lam s)
    (hfail : 2 * (Fintype.card R : ℝ) * Real.exp (-(c₂ * L2)) + 1 / 4 +
      ∑ s, (1 / 2 : ℝ) ^ (2 * Real.exp 1 * lam s) < 1) :
    ∃ Sel : Finset T, (∀ r, (Sel ∩ A r).Nonempty ∧ (Sel ∩ B r).Nonempty) ∧
      (Sel.card : ℝ) ≤ 4 * min 1 (L2 / m) * (Fintype.card T : ℝ) ∧
      ∀ s, ((Sel.filter (fun t => slab t = s)).card : ℝ) < 2 * Real.exp 1 * lam s := by
  sorry

/-- **1.4b `case_inequality_small`** (K3 (ii), exact case `f+g-v < ξ`, L2990-3010): if `0 ≤ f, g, v`, `3v ≤ 2f - g`, `f + g - v < ξ ≤ 1/100` and `r ≥ 2`
then `2 max(f,g) < 2r + 3g + v`.  Route: `f + 4g < 3ξ` from the two constraints, so `f < 3ξ`, `g < 3ξ`; `linarith` after `max_cases`.  10 lines.
Edges: the hypothesis `3v ≤ 2f - g` is not used by the proof (`f + g - v < ξ` and `v ≥ 0` already give `f, g < ξ`); it is kept for fidelity with the paper's case.
The paper's values are `ξ = 0.003`, `r ≥ 2.17`; `r ≥ 2` and `ξ ≤ 1/100` are the weakest used. **proved** -/
theorem case_inequality_small {f g v ξ r : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v) (h3 : 3 * v ≤ 2 * f - g)
    (hξ : f + g - v < ξ) (hξ1 : ξ ≤ 1 / 100) (hr : 2 ≤ r) :
    2 * max f g < 2 * r + 3 * g + v := by
  rcases le_total f g with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- **1.4c `two_visit_mean_bound`** (K4, "two-visit mean", L3040-3082, time-dyadic form).  ABSTRACTED: one label with mark law `ν`; `V a ⊆ Ω` the event that its path passes within `y` of the test point `a`
at the test time `t a` (finite set `A` of mesh tests).  Two-time input (Part D `Infra/Product/P3.lean` `two_time_mass_proof`, `I:twotime`): `ν(V a ∩ V b) ≤ K y⁶/|t a - t b|³`.  Counting input: for each `a` and each dyadic window
`[D''/2·2^k, D''/2·2^{k+1})` of time separations, at most `ν₁ · (D''/2·2^k)` tests `b` (`ν₁ = C_L m̄ U/y`).  Then
`Σ_a Σ_{b : |t a - t b| ≥ D''/2} ν(V a ∩ V b) ≤ |A| ν₁ K y⁶ · 16/(3 D''²)`.
Route: dyadic decomposition of the separations, `Σ_k l_k·l_k⁻³ = Σ_k l_k⁻² = (4/D''²)(4/3)`.  About 60 lines.  INSTANCE: `|A| = C_L m̄ H U/y`, multiply by `N` labels: `C_L N m̄² H U² y⁴/D''²`.
Edges: `D'' > 0`; `t a = t b` pairs are excluded by the separation filter; `ν₁ ≥ 0`; `K ≥ 0`; `y > 0`; `A = ∅`.  Non-vacuous: `|A| = 1`. [no risk] -/
theorem two_visit_mean_bound {Ω A : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] [Fintype A]
    (t : A → ℝ) (V : A → Set Ω) {y K D2 ν₁ : ℝ} (hy : 0 < y) (hD2 : 0 < D2) (hK : 0 ≤ K) (hν₁ : 0 ≤ ν₁)
    (hpair : ∀ a b, t a ≠ t b → ν (V a ∩ V b) ≤ ENNReal.ofReal (K * y ^ 6 / |t a - t b| ^ 3))
    (hcount : ∀ a, ∀ k : ℕ, ((Finset.univ.filter (fun b => D2 / 2 * 2 ^ k ≤ |t a - t b| ∧
        |t a - t b| < D2 / 2 * 2 ^ (k + 1))).card : ℝ) ≤ ν₁ * (D2 / 2 * 2 ^ k)) :
    ∑ a, ∑ b ∈ Finset.univ.filter (fun b => D2 / 2 ≤ |t a - t b|), ν (V a ∩ V b) ≤
      ENNReal.ofReal ((Fintype.card A : ℝ) * ν₁ * K * y ^ 6 * (16 / (3 * D2 ^ 2))) := by
  sorry

/-! ## 1.5  F23: local action lemma `ad:lemma`, `ad:sum`, `ad:iter` (L846-1100) -/

/-- **1.5a `convexity_defect_hessian`** (L1, L860-900): `φ` convex, `C²`, `1`-Lipschitz on `ℝ²`; `Zi, Zj` two `C²` curves (`Z_i = (τ, P(X_i - tb))`), `Zθ = (1-θ)Zj + θ Zi`,
`z = (1-θ)φ(Zj) + θ φ(Zi) - φ(Zθ)`, `K_X = D²φ(X)[X', X']`.  Then for all `τ`, `θ ∈ [0,1]`: `0 ≤ z ≤ 2θ(1-θ)‖Zi - Zj‖`, `|z'| ≤ 2 max(‖Zi'‖,‖Zj'‖)`, and
`K_θ ≤ (1-θ)K_j + θ K_i - z'' + 2(‖Zi''‖ + ‖Zj''‖)`.
Route: `‖∇φ‖ ≤ 1` (Lipschitz and `C¹`), `z ≥ 0` is convexity (`ConvexOn.map_add_le`-type, here Jensen for two points), `z ≤ 2θ(1-θ)r` by `z = (1-θ)(φ Zj - φ Zθ) + θ(φ Zi - φ Zθ)` and `‖Zθ - Zj‖ = θ‖Zi-Zj‖`;
`z' = (1-θ)G_j·Zj' + θ G_i·Zi' - G_θ·Zθ'` and `z'' = (1-θ)(K_j + G_j·Zj'') + θ(K_i + G_i·Zi'') - (K_θ + G_θ·Zθ'')` (chain rule twice for `C²` `φ`), `|E| ≤ 2((1-θ)‖Zj''‖ + θ‖Zi''‖)`.  About 80 lines.
Edges: `θ = 0, 1` (then `z = 0`); `Zi = Zj` (`z = 0`); `K_i` may be negative only if `φ` is not convex, here `K ≥ 0`; `‖·‖` the Euclidean norm of `ℝ²`; the first component of `Z'` is `1` in the paper (not used).
`C²` of `φ` is the only smoothness used (the paper smooths by mollification, Part D `Infra/Convex/Mollifier.lean`).  Compare the paper: `h_i = Z_i'`, `|h_i'| = |P v_i'|`. [R] -/
theorem convexity_defect_hessian (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hconv : ConvexOn ℝ univ φ) (hlip : LipschitzWith 1 φ)
    (Zi Zj : ℝ → EuclideanSpace ℝ (Fin 2)) (hZi : ContDiff ℝ 2 Zi) (hZj : ContDiff ℝ 2 Zj)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    have Zθ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => (1 - θ) • Zj τ + θ • Zi τ
    have z : ℝ → ℝ := fun τ => (1 - θ) * φ (Zj τ) + θ * φ (Zi τ) - φ (Zθ τ)
    have K : (ℝ → EuclideanSpace ℝ (Fin 2)) → ℝ → ℝ := fun Z τ =>
      iteratedFDeriv ℝ 2 φ (Z τ) ![deriv Z τ, deriv Z τ]
    0 ≤ z τ ∧ z τ ≤ 2 * θ * (1 - θ) * ‖Zi τ - Zj τ‖ ∧
      |deriv z τ| ≤ 2 * max ‖deriv Zi τ‖ ‖deriv Zj τ‖ ∧
      K Zθ τ ≤ (1 - θ) * K Zj τ + θ * K Zi τ - deriv (deriv z) τ +
        2 * (‖deriv (deriv Zi) τ‖ + ‖deriv (deriv Zj) τ‖) := by
  sorry

/-- **1.5b `shell_sum_geometric`** (L5, "sum over dyadic shells", L1010-1040): the shell sums `Σ_R √(R F_R)` are geometric: with `x_k = a 2^k`, `Σ_{k ∈ K} min(√x_k, 1/√x_k) ≤ 7`, uniformly in the finite set
`K ⊆ ℤ` and in `a > 0`.  Used with `R F(R) ≤ s² min(R/ε, ε/R)` to get `Σ_R √(R F_R) ≤ 7 s`.
Route: split at the crossing index; each side is dominated by `Σ_{j≥0} 2^{-j/2} = 1/(1-2^{-1/2}) < 3.42`.  About 40 lines.
Edges: `K = ∅` (`0`); `a` arbitrary positive; `zpow` for negative `k`.  The constant `7` is `2 · 3.42` rounded up.  [no risk] -/
theorem shell_sum_geometric (a : ℝ) (ha : 0 < a) (K : Finset ℤ) :
    ∑ k ∈ K, min (Real.sqrt (a * 2 ^ k)) (1 / Real.sqrt (a * 2 ^ k)) ≤ 7 := by
  sorry

/-! ## 1.6  F102 / F101: the sub-claims of `new:prop` (L7425-8080) -/

/-- **1.6a `grid_tuple_count`** (the engine of (A), (F), (L) and of 1.7-1.12, 1.14: T1 on a polynomial grid).  `Γ` is a finite family of "tests" (polynomial grid of paths/windows/classes, prescribed before the marks);
for each `γ` a finite family of tuples `a ∈ ι γ`, `|support γ a| ≤ d`, nonnegative integrable `T γ a` depending on the marks of `support γ a` only (hypothesis (H) of T1).  There is a measurable event `G` of
probability `≥ 1 - |Γ| e^{-n}` on which, simultaneously for all `γ`, all weights `w ∈ [0,1]` and all `J ≥ 0` bounding the weighted incidence `max_i Σ_{a ∋ i} w_a T_a`:
`Σ_a w_a T_{γ a} ≤ 2e m_γ + 2 n d J`, `m_γ = Σ_a ∫ T γ a`.
Route: Part D `disjoint_tuple_test` for each `γ`, intersection of the events (`measure_iUnion_fintype_le`).  **proved**.
Edges: `d, n ≥ 1` (as in Part D); `Γ = ∅` (`G = univ`); `m_γ` may be `∞`?  No: `hTi` integrable makes it finite.  The tuple `a` with `support = ∅` is allowed
(`T` constant). -/
theorem grid_tuple_count {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N d n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) {Γ : Type v} [Fintype Γ] {ι : Γ → Type} [∀ γ, Fintype (ι γ)]
    (support : ∀ γ, ι γ → Finset (Fin N)) (hcard : ∀ γ a, (support γ a).card ≤ d)
    (T : ∀ γ, ι γ → (Fin N → α) → ℝ) (hT : ∀ γ a, Measurable (T γ a)) (hT0 : ∀ γ a Z, 0 ≤ T γ a Z)
    (hTi : ∀ γ a, Integrable (T γ a) (Measure.pi fun _ : Fin N => μ))
    (hdep : ∀ γ a (Z Z' : Fin N → α), (∀ i ∈ support γ a, Z i = Z' i) → T γ a Z = T γ a Z') :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal ((Fintype.card Γ : ℝ) * Real.exp (-(n : ℝ))) ∧
      ∀ Z ∈ G, ∀ γ (w : ι γ → ℝ), (∀ a, 0 ≤ w a ∧ w a ≤ 1) → ∀ J : ℝ, 0 ≤ J →
        (∀ i : Fin N, ∑ a with i ∈ support γ a, w a * T γ a Z ≤ J) →
          ∑ a, w a * T γ a Z ≤
            2 * Real.exp 1 * (∑ a, ∫ Z', T γ a Z' ∂(Measure.pi fun _ : Fin N => μ)) + 2 * n * d * J := by
  classical
  have key := fun γ => RepulsiveChaos.disjoint_tuple_test μ (N := N) (d := d) (n := n) hd hn (support γ)
    (hcard γ) (T γ) (hT γ) (hT0 γ) (hTi γ) (hdep γ)
  choose G hGm hGc hG using key
  refine ⟨⋂ γ, G γ, MeasurableSet.iInter hGm, ?_, ?_⟩
  · rw [Set.compl_iInter]
    calc (Measure.pi fun _ : Fin N => μ) (⋃ γ, (G γ)ᶜ) ≤ ∑ γ, (Measure.pi fun _ : Fin N => μ) (G γ)ᶜ :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ γ : Γ, ENNReal.ofReal (Real.exp (-(n : ℝ))) := Finset.sum_le_sum (fun γ _ => hGc γ)
      _ = ENNReal.ofReal ((Fintype.card Γ : ℝ) * Real.exp (-(n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
          simp
  · intro Z hZ γ w hw J hJ hinc
    exact hG γ Z (Set.mem_iInter.1 hZ γ) w hw J hJ hinc


/-- **1.6b `tree_mean_bound`** (peeling of leaves: the mean of the tree-shaped products of (A), (F), and of the four rows of 1.8, 1.12, the six-label tree of 1.10 (M2)).  Vertices `Fin (m+1)`, root `0`, non-root vertex `u.succ` has a parent
`p u` of smaller index; `θ_u z z'` the weight of the edge `(parent, u.succ)` (`z` the mark of the parent); if every edge weight has one-edge mean `∫ θ_u z z' dμ(z') ≤ ϑ_u` for **every** mark `z` of the parent, then
`∫ ∏_u θ_u(ζ_{p u}, ζ_{u.succ}) ≤ ∏_u ϑ_u` for i.i.d. marks `ζ ∼ μ`.
Route: induction on `m`, integrating out the last vertex (a leaf, its parent has smaller index) with `lintegral_prod`/`Measure.pi` for `Fin (m+1)` (`MeasureTheory.Measure.pi_succ`-type
splitting, `lintegral_mono`, `lintegral_const_mul`).  About 70 lines.  The sum over `N^{m+1}` distinct labels then gives the mean `N^{m+1} ∏ ϑ_u`.
Edges: `m = 0` (empty product, both sides `1`); `ϑ_u = ∞`; `θ` measurable jointly (`hθ`); `μ` probability (the root integrates to `1`); the parent index must be `<` the child (a tree, not a cycle): for a triangle `H_ik H_jk H_ij` the statement is false in general
(item 12's remark on coincidences).  Non-vacuous: `m = 1`. [R] -/
theorem tree_mean_bound {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ}
    (parent : Fin m → Fin (m + 1)) (hparent : ∀ u : Fin m, (parent u).val < u.val + 1)
    (θ : Fin m → α → α → ℝ≥0∞) (hθ : ∀ u, Measurable (Function.uncurry (θ u))) (ϑ : Fin m → ℝ≥0∞)
    (hmean : ∀ u z, ∫⁻ z', θ u z z' ∂μ ≤ ϑ u) :
    ∫⁻ ζ : Fin (m + 1) → α, ∏ u : Fin m, θ u (ζ (parent u)) (ζ u.succ) ∂(Measure.pi fun _ : Fin (m + 1) => μ) ≤
      ∏ u, ϑ u := by
  sorry

/-- **1.6c `boundary_volume_bound`** ((B) boundary estimate, L7440-7470, "phase volume `v³w³` times solid angle").  In relative coordinates `(x₀, w) ∈ ℝ³ × ℝ³` at the common time `a`
(`x₀` relative position, `w` relative velocity, straight free flight after `a`): the set of past-encounter marks (`‖x₀‖ ≤ v`, `W ≤ ‖w‖ ≤ 2W`) from which the relative path hits `B(0,z)` in the future (`∃ s ≥ 0, ‖x₀ + s w‖ ≤ z`)
has volume `≤ C v W³ min(v², z²)` (`= C v³W³ min(1, z²/v²)`), `C` absolute.  Route: for fixed `w` the set of `x₀ ∈ B_v` is contained in the cylinder of radius `z` and length `2v`... (`‖x₀ + s w‖ ≤ z` with `s ≥ 0` gives `x₀` within `z` of the ray; intersected with `B_v`: volume `≤ π z² · 2v`), and in `B_v`;
integrate over `w` (volume `C W³`).  About 80 lines.
Edges: `v = 0` (volume `0`); `z = 0` (null set: the ray hits `0` only on a line: measure `0`, bound `0`: true); `W = 0` (empty); `z ≥ v` (bound is the volume of `B_v × shell`).  The `min` must be `min(v², z²)` times `v` (for `z < v` the cylinder bound `z² v`; for `z ≥ v` the ball bound `v³`); `v³ min(1, z²/v²)` equals `v min(v², z²)` for `v > 0`.
**ABSTRACTED**: the relative path is the straight line (the paper's encounter is at scale `v` with force negligible between the two times).  **Algebraic form already in Level 0**: `boundary_probability_le`. [R] -/
theorem boundary_volume_bound : ∃ C : ℝ, 0 < C ∧ ∀ v W z : ℝ, 0 ≤ v → 0 ≤ W → 0 ≤ z →
    volume {p : Pos × Pos | ‖p.1‖ ≤ v ∧ W ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * W ∧ ∃ s : ℝ, 0 ≤ s ∧ ‖p.1 + s • p.2‖ ≤ z} ≤
      ENNReal.ofReal (C * v * W ^ 3 * min (v ^ 2) (z ^ 2)) := by
  sorry

/-- **1.6d `column_calculation`** ((C) column calculation, L7690-7740, algebra).  If `Θ_ik ≤ C₁ q τ/(y² u)`, the number of encountering `i` is `≤ C₂(1+Λ)` and `Λ ≥ L₀ ≥ 1` then, with the fine-partner weight sum `(q/z²)(1 + Λ f_z)` and the identities
`(q/z²) f_z = τ`, `q/z² ≤ M`: `(τ²u³/Λ)·(q/z²)(1+Λ f_z) ≤ M τ²/L₀ + τ³` (here `τ² u³ ≤ τ²`).  In the form used: for reals `θsum ≤ τ² Λ⁻¹`, `W ≤ (q/z²)(1 + Λ f)`:
`θsum · W ≤ M τ²/L₀ + τ³`.  Route: expand, `Λ ≥ L₀`, `(q/z²) f = τ`.  10 lines.
Edges: `Λ ≥ L₀ > 0` is needed (for `Λ < L₀` the claim is replaced by the `F_z'` branch of the paper); `u ≤ 1` absorbed. **proved** -/
theorem column_calculation {τ q z2 f M Λ L₀ θsum W : ℝ} (hτ : 0 < τ) (hq : 0 ≤ q) (hz : 0 < z2) (hf : 0 ≤ f)
    (hid : q / z2 * f = τ) (hM : q / z2 ≤ M) (hL₀ : 0 < L₀) (hΛ : L₀ ≤ Λ) (hθ0 : 0 ≤ θsum)
    (hθ : θsum ≤ τ ^ 2 / Λ) (hW : W ≤ q / z2 * (1 + Λ * f)) :
    θsum * W ≤ M * τ ^ 2 / L₀ + τ ^ 3 := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le hL₀ hΛ
  have hqz : 0 ≤ q / z2 := div_nonneg hq hz.le
  have hM0 : 0 ≤ M := le_trans hqz hM
  have h1 : θsum * W ≤ τ ^ 2 / Λ * (q / z2 * (1 + Λ * f)) := by
    calc θsum * W ≤ θsum * (q / z2 * (1 + Λ * f)) := mul_le_mul_of_nonneg_left hW hθ0
      _ ≤ τ ^ 2 / Λ * (q / z2 * (1 + Λ * f)) :=
        mul_le_mul_of_nonneg_right hθ (by positivity)
  have h2 : τ ^ 2 / Λ * (q / z2 * (1 + Λ * f)) = q / z2 * τ ^ 2 / Λ + τ ^ 2 * (q / z2 * f) := by
    field_simp
  have h3 : q / z2 * τ ^ 2 / Λ ≤ M * τ ^ 2 / L₀ := by
    calc q / z2 * τ ^ 2 / Λ ≤ M * τ ^ 2 / Λ := by gcongr
      _ ≤ M * τ ^ 2 / L₀ := by gcongr
  rw [h2, hid] at h1
  nlinarith [h1, h3]

/-! ## 1.7  F106(b): `sg:error` in the weighted norm (L8497-8890) -/

/-- **1.7a `heavy_entry_bound`** (Step 0 of the proof of record: the exclusion "`h²B ≤ γ₀`", which REPLACES the false bound `h² B_* ≪ 1` of `new:prop` once the cut-off is `r`).  If a visit at dyadic scale `y ≥ r` and
relative-speed scale `u` survives the exclusion (`y u ≥ Z₀`) and `Z₀ = q h/(r γ₀)` then its contribution `q h/(y² u)` to `h² B_il` is `≤ γ₀`.
Route: `y² u = y · (y u) ≥ r Z₀`, so `q h/(y² u) ≤ q h/(r Z₀) = γ₀`.  8 lines.
Edges: `u > 0` is forced by `y u ≥ Z₀ > 0` and `y > 0`; `q, h ≥ 0`; `γ₀ > 0`; `r > 0`.  Compare the paper: `b_e = q/(v w) ≤ q/Z₀ = γ₀ r/h` is the same inequality with `y = v`.  **proved** -/
theorem heavy_entry_bound {q h r y u Z₀ γ₀ : ℝ} (hq : 0 ≤ q) (hh : 0 ≤ h) (hr : 0 < r) (hry : r ≤ y) (hZ : 0 < Z₀)
    (hyu : Z₀ ≤ y * u) (hγ : 0 < γ₀) (hZ₀ : Z₀ = q * h / (r * γ₀)) : q * h / (y ^ 2 * u) ≤ γ₀ := by
  have hy : 0 < y := lt_of_lt_of_le hr hry
  have hu : 0 < u := by
    by_contra hneg
    have hneg := not_lt.mp hneg
    have : y * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.le hneg
    linarith
  have h1 : r * Z₀ ≤ y ^ 2 * u := by
    calc r * Z₀ ≤ y * (y * u) := mul_le_mul hry hyu hZ.le hy.le
      _ = y ^ 2 * u := by ring
  have h2 : 0 < r * Z₀ := by positivity
  have h3 : q * h / (y ^ 2 * u) ≤ q * h / (r * Z₀) :=
    div_le_div_of_nonneg_left (mul_nonneg hq hh) h2 h1
  have hqh : q * h ≠ 0 := by
    intro h0; rw [h0] at hZ₀; simp at hZ₀; linarith
  have h4 : q * h / (r * Z₀) = γ₀ := by
    rw [hZ₀]; field_simp; exact div_self hqh
  linarith

/-- **1.7b `schur_test`** (Step 2 (i): "Schur test with `min(1,B)` row/column bounds"): a nonnegative matrix `A` with row sums `≤ r` and column sums `≤ c`
satisfies `|Σ_{ij} A_ij x_i y_j| ≤ √(r c) ‖x‖₂ ‖y‖₂`.
Route: `A_ij |x_i y_j| ≤ A_ij (λ x_i² + y_j²/λ)/2` with `λ = √(c/r)`; if `r = 0` or `c = 0` then `A = 0`.  About 30 lines.
Edges: `r = 0` forces `A = 0` (nonneg entries, row sums `≤ 0`); `ι = ∅`; `x` or `y` zero.  INSTANCE: the matrix `h² min(1,B_ml)` against the testing vectors `Θ W^z`, `‖T‖₂ ≤ C_L h² √h`.  **proved** (auditor 2; Cauchy-Schwarz on `ι × κ` with weights `√A`). -/
theorem schur_test {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (hA : ∀ i j, 0 ≤ A i j) {r c : ℝ}
    (hr : ∀ i, ∑ j, A i j ≤ r) (hc : ∀ j, ∑ i, A i j ≤ c) (x : ι → ℝ) (y : κ → ℝ) :
    |∑ i, ∑ j, A i j * x i * y j| ≤ Real.sqrt (r * c) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2) := by
  have h1 : |∑ i, ∑ j, A i j * x i * y j| ≤ ∑ i, ∑ j, A i j * |x i| * |y j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hA i j)]
  have hcs : (∑ i, ∑ j, A i j * |x i| * |y j|) ^ 2 ≤
      (∑ i, ∑ j, A i j * x i ^ 2) * (∑ i, ∑ j, A i j * y j ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
      (fun p => Real.sqrt (A p.1 p.2) * |x p.1|) (fun p => Real.sqrt (A p.1 p.2) * |y p.2|)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at this
    have e1 : ∀ i j, Real.sqrt (A i j) * |x i| * (Real.sqrt (A i j) * |y j|) = A i j * |x i| * |y j| := by
      intro i j
      have := Real.mul_self_sqrt (hA i j)
      calc _ = (Real.sqrt (A i j) * Real.sqrt (A i j)) * |x i| * |y j| := by ring
        _ = _ := by rw [this]
    have e2 : ∀ i j, (Real.sqrt (A i j) * |x i|) ^ 2 = A i j * x i ^ 2 := by
      intro i j; rw [mul_pow, Real.sq_sqrt (hA i j), sq_abs]
    have e3 : ∀ i j, (Real.sqrt (A i j) * |y j|) ^ 2 = A i j * y j ^ 2 := by
      intro i j; rw [mul_pow, Real.sq_sqrt (hA i j), sq_abs]
    simpa only [e1, e2, e3] using this
  have hX : ∑ i, ∑ j, A i j * x i ^ 2 ≤ r * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have hY : ∑ i, ∑ j, A i j * y j ^ 2 ≤ c * ∑ j, y j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
  have hY0 : 0 ≤ ∑ i, ∑ j, A i j * y j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (sq_nonneg _)
  have hSx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hSy : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (y j)
  have hr0 : Nonempty ι → 0 ≤ r := fun ⟨i⟩ => (Finset.sum_nonneg fun j _ => hA i j).trans (hr i)
  have hc0 : Nonempty κ → 0 ≤ c := fun ⟨j⟩ => (Finset.sum_nonneg fun i _ => hA i j).trans (hc j)
  have hprod : (∑ i, ∑ j, A i j * |x i| * |y j|) ^ 2 ≤ (r * c) * (∑ i, x i ^ 2) * (∑ j, y j ^ 2) := by
    calc _ ≤ _ := hcs
      _ ≤ (r * ∑ i, x i ^ 2) * (c * ∑ j, y j ^ 2) := mul_le_mul hX hY hY0 ?_
      _ = _ := by ring
    rcases isEmpty_or_nonempty ι with h | h
    · simp
    · exact mul_nonneg (hr0 h) hSx
  have hrc : 0 ≤ r * c ∨ ∑ i, ∑ j, A i j * |x i| * |y j| = 0 := by
    rcases isEmpty_or_nonempty ι with h | h
    · right; simp
    rcases isEmpty_or_nonempty κ with h' | h'
    · right; simp
    left; exact mul_nonneg (hr0 h) (hc0 h')
  refine h1.trans ?_
  rcases hrc with hrc | hz
  · rw [← Real.sqrt_mul hrc, ← Real.sqrt_mul (mul_nonneg hrc hSx)]
    exact Real.le_sqrt_of_sq_le hprod
  · rw [hz]; positivity

/-- **1.7c `price_engine_bound`** (the "engine" sentence of the proof of record: every price is `τ Σ W Θ (…) ≤_L m + p J`): from the output `Σ ≤ 2 e m + 2 n d J` of `grid_tuple_count` with `n = ⌈a p⌉ ≤ (a+1) p`
(`p ≥ 1`, `a ≥ 0`): `Σ ≤ (2e + 2(a+1)d)(m + p J)`.  Route: `2 e m ≤ C m`, `2 n d J ≤ 2 (a+1) p d J`.  5 lines.
Edges: `p ≥ 1` needed for `⌈a p⌉ ≤ (a+1) p`; `a = 0` gives `n = 0`, excluded by `n ≥ 1` in `grid_tuple_count`, so `n ≤ (a+1) p` is a hypothesis.  **proved** -/
theorem price_engine_bound {m J p a d S : ℝ} {n : ℕ} (hm : 0 ≤ m) (hJ : 0 ≤ J) (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hn : (n : ℝ) ≤ (a + 1) * p) (hS : S ≤ 2 * Real.exp 1 * m + 2 * n * d * J) :
    S ≤ (2 * Real.exp 1 + 2 * (a + 1) * d) * (m + p * J) := by
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h1 : 2 * (n : ℝ) * d * J ≤ 2 * ((a + 1) * p) * d * J := by
    have : (n : ℝ) * (d * J) ≤ ((a + 1) * p) * (d * J) := mul_le_mul_of_nonneg_right hn (mul_nonneg hd hJ)
    nlinarith
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have e1 : (2 * Real.exp 1 + 2 * (a + 1) * d) * (m + p * J) =
      2 * Real.exp 1 * m + 2 * ((a + 1) * p) * d * J + (2 * Real.exp 1 * (p * J) + 2 * (a + 1) * d * m) := by ring
  have e2 : 0 ≤ 2 * Real.exp 1 * (p * J) + 2 * (a + 1) * d * m := by positivity
  linarith

/-! ## 1.8  F109: `sg:impulseweight`, the four tree rows (L9188-9460) -/

/-- **1.8 `tree_row_probability`** (`sg:impulseweight`, the claim `Σ_{tuples} π_s |Ĵ_s|^m ≤_L W A₀^m`).  ABSTRACTED: a tree shape with `m+1` vertices (root `0`, parent of `u.succ` is `parent u` of smaller index) placed on **distinct** labels `a : Fin (m+1) ↪ Fin N` (the paper's
hypothesis "distinct vertices in the displayed trees", L9211, used L9527); the factor of the edge `(parent u, u.succ)` is a nonnegative function `θ u` of the marks of its two endpoints; this absorbs the row weights `Θ_ik`, `W^z_ij`, `H_ik`, and
the placement of the impulse at a vertex `s` (the factor `|Ĵ_s|^m` is an edge factor of an edge at `s`: the hatted impulse projected on `B(0,T₀)` is a function of the marks of its source and of the vertex it hits).
If every edge has one-edge mean `∫ θ_u(z,·) dμ ≤ ϑ_u` for every `z` (this is the paper's list of "mean of one leaf given the others": `E_k Θ_ik`, `N E_l min(1,B_il)`, two-time densities…), then with probability `≥ 1 - e^{-n}`,
simultaneously for all weights `w ∈ [0,1]` (the retained candidates) and all incidence bounds `J` (`≤_L 1`):
`Σ_{a injective} w_a ∏_u θ_u(Z_{a(parent u)}, Z_{a(u.succ)}) ≤ 2e N^{m+1} ∏_u ϑ_u + 2 n (m+1) J`.
Route: `tree_mean_bound` (1.6b) for the mean, `Σ_a` over `≤ N^{m+1}` injective tuples, Part D `disjoint_tuple_test` (hypothesis (H): the factor depends on the marks of `support a = range a` only).  About 80 lines.
INSTANCE (Level 2): for the four rows the edge means are the exponent products listed in `enum_f109_f110.py` (14 shapes in 7 classes) and the comparison `N^{m+1}∏ϑ ≲_L W A₀^m` is a certificate row (`F109F110`).
Edges: `m = 0` (one vertex, empty product, the bound `2eN + 2nJ` holds since the sum is `≤ N`); `N < m+1` (no injective tuple, sum `0`); coincidences of labels are NOT covered (triangle `H_ik H_jk H_ij` is false in general: the paper's remark); `n ≥ 1`;
`ϑ_u = ∞` is excluded: `ϑ` is real, and `hint` gives integrability.  Non-vacuous: `m = 1`, `θ = 1`, `ϑ = 1`. [R] -/
theorem tree_row_probability {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N m n : ℕ}
    (hn : 1 ≤ n) (parent : Fin m → Fin (m + 1)) (hparent : ∀ u : Fin m, (parent u).val < u.val + 1)
    (θ : Fin m → α → α → ℝ) (hθ0 : ∀ u z z', 0 ≤ θ u z z') (hθ : ∀ u, Measurable (Function.uncurry (θ u)))
    (ϑ : Fin m → ℝ) (hint : ∀ u z, Integrable (θ u z) μ) (hmean : ∀ u z, ∫ z', θ u z z' ∂μ ≤ ϑ u) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) ∧
      ∀ Z ∈ G, ∀ (w : {a : Fin (m + 1) → Fin N // Function.Injective a} → ℝ), (∀ a, 0 ≤ w a ∧ w a ≤ 1) →
        ∀ J : ℝ, 0 ≤ J →
          (∀ i : Fin N, ∑ a with i ∈ Finset.univ.image a.1,
            w a * ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)) ≤ J) →
          ∑ a, w a * ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)) ≤
            2 * Real.exp 1 * ((N : ℝ) ^ (m + 1) * ∏ u, ϑ u) + 2 * n * (m + 1) * J := by
  sorry

/-! ## 1.9  F110: staged restoration of positions (L9420-9590) -/

/-- **1.9a `shell_derivative_majorant`** (K1, "majorant", L9430-9460): the derivative `DD_z` of a dyadic force piece has a translation majorant with a `min(1, l/z)` gain.
Fix `σ ∈ (0,1)`.  There is `C = C(σ)` such that for `C₀ ≥ 0`, `0 < ε ≤ z`, `l ≥ 0` and every `D : ℝ³ → ℝ³` supported in `B(0,2z)`, of class `C²` off `0` (and `C²` everywhere if `z ≠ ε`) with
`‖DD x‖ ≤ C₀ z⁻³ (1 + 1_{z=ε}(z/‖x‖)^σ)`, `‖D²D x‖ ≤ C₀ z⁻⁴ (1 + 1_{z=ε}(z/‖x‖)^{σ+1})`
there is a measurable `G ≥ 0` with `‖DD x - DD y‖ ≤ min(1, l/z) (G x + G y)` whenever `‖x - y‖ ≤ l`, and `∫ G ≤ C C₀` (uniformly in `z`, `ε`, `l`).  (The paper's `G_z = z⁻³ 1_{|x|≤Cz}(1 + (z/|x|)^{σ_*+1})`.)
Route: as 1.1a one derivative higher: `l ≥ z` (triangle inequality, `G ≥ |DD|`), `l < z`: mean value of `DD` on segments avoiding `0`, and for `|x| < 2l` the direct bound with
`(l/z)(z/|x|)^{σ+1} ≥ (z/|x|)^σ` (as `|x| ≲ l`); `∫ G ≤ C C₀` since `σ + 1 < 3`.  About 180 lines.
Edges: `l = 0` (`G = 0`); `z = ε` core only has the singular term; for `z > ε` the piece is smooth (`ContDiff ℝ 2`); `‖·‖` on `fderiv` is the operator norm.  `σ + 1 < 3` is the only condition on `σ`.  [R] (same difficulty as 1.1a). -/
theorem shell_derivative_majorant (σ : ℝ) (hσ : 0 < σ ∧ σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (C₀ ε z l : ℝ), 0 ≤ C₀ → 0 < ε → ε ≤ z → 0 ≤ l →
      ∀ D : Pos → Pos, (∀ x, 2 * z < ‖x‖ → D x = 0) → ContDiffOn ℝ 2 D {x | x ≠ 0} →
      (z ≠ ε → ContDiff ℝ 2 D) →
      (∀ x, x ≠ 0 → ‖fderiv ℝ D x‖ ≤ C₀ * z ^ (-(3 : ℝ)) * (1 + (if z = ε then (z / ‖x‖) ^ σ else 0))) →
      (∀ x, x ≠ 0 → ‖iteratedFDeriv ℝ 2 D x‖ ≤
          C₀ * z ^ (-(4 : ℝ)) * (1 + (if z = ε then (z / ‖x‖) ^ (σ + 1) else 0))) →
      ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ x y, ‖x - y‖ ≤ l → ‖fderiv ℝ D x - fderiv ℝ D y‖ ≤ min 1 (l / z) * (G x + G y)) ∧
        ∫⁻ x, ENNReal.ofReal (G x) ≤ ENNReal.ofReal (C * C₀) := by
  sorry

/-- **1.9b `majorant_split`** (K1, last sentence): `l = C R B_C`, `0 ≤ D_C ≤ D₀`, `z ≥ ε > 0`: `D₀ min(1, l/z) ≤ D_C + (D₀ - D_C) l/ε`, i.e. the part of the force coming from the other pairs of the class costs `R B_C/ε` only.
Route: `D₀ min(1,l/z) = D_C min(...) + (D₀-D_C) min(...)`, `min(1,l/z) ≤ 1` and `≤ l/z ≤ l/ε`.  5 lines.  Edges: `l ≥ 0`; `z ≥ ε` is needed (for `z < ε` the second bound is false); `D_C ≤ D₀`.  **proved** -/
theorem majorant_split {D₀ D_C l z ε : ℝ} (hC : 0 ≤ D_C) (hCD : D_C ≤ D₀) (hl : 0 ≤ l) (hε : 0 < ε) (hz : ε ≤ z) :
    D₀ * min 1 (l / z) ≤ D_C + (D₀ - D_C) * (l / ε) := by
  have hz0 : 0 < z := lt_of_lt_of_le hε hz
  have h1 : min 1 (l / z) ≤ 1 := min_le_left _ _
  have h2 : min 1 (l / z) ≤ l / ε := by
    calc min 1 (l / z) ≤ l / z := min_le_right _ _
      _ ≤ l / ε := by gcongr
  have h3 : 0 ≤ min 1 (l / z) := le_min zero_le_one (div_nonneg hl hz0.le)
  have h4 : D_C * min 1 (l / z) ≤ D_C := by nlinarith
  have h5 : (D₀ - D_C) * min 1 (l / z) ≤ (D₀ - D_C) * (l / ε) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

/-! ## 1.10  F97: time markers, six-label estimate, derivative bounds (L6869-7190) -/

/-- The time marker `w_ik^s(E)` of the paper (L6869-6890): `w = ∫ ψ(ξ) sup_{t ∈ [a,T]} E(t) ω(R⁻¹ |x_ik(t) + R ξ|) dξ`, `ψ` a probability density on `|ξ| ≤ 1/10`, `ω` a smooth cut-off, `= 1` on `[0,3.2]`, `= 0` on `[3.8,∞)`;
the supremum is inside the `ξ`-integral (no maximising time is differentiated). -/
noncomputable def markerW (E : ℝ → ℝ) (x : ℝ → Pos) (R : ℝ) (ω : ℝ → ℝ) (ψ : Pos → ℝ) (a T : ℝ) : ℝ :=
  ∫ ξ, ψ ξ * ⨆ t : Icc a T, E t * ω (R⁻¹ * ‖x t + R • ξ‖)

/-- **1.10a `marker_properties`** (M0): `0 ≤ E ≤ 1`, `ω` `Cω`-Lipschitz with `0 ≤ ω ≤ 1`, `ω = 1` on `[0,3.2]`, `ω = 0` on `[3.8,∞)`, `ψ ≥ 0`, `∫ ψ = 1`, `ψ = 0` off `B(0,1/10)`, `R > 0`.
(i) if the path meets `B(0,3R)` at a time `t ∈ [a,T]` where `E t = 1` ("the plateau") then `w = 1`;
(ii) if `‖x t‖ ≥ 3.9 R` whenever `E t ≠ 0` ("avoids `4R`" on the support of `E`, with the `0.1R` jitter) then `w = 0`;
(iii) if `‖x t - x' t‖ ≤ δ` whenever `E t ≠ 0` then `|w(x) - w(x')| ≤ Cω δ/R` (`C/R`-Lipschitz in the uniform position change).
Route: `‖x + Rξ‖ ∈ [‖x‖ - R/10, ‖x‖ + R/10]`; `iSup` of a bounded nonneg family (`ciSup_le`, `le_ciSup`); `|sup f - sup g| ≤ sup |f - g|` (`abs_ciSup_sub_ciSup_le`-type), `∫ ψ = 1`.  About 70 lines.
Edges: `T < a` (empty index: `iSup = 0`, `w = 0`: (i) is then vacuous, (ii),(iii) hold); `ψ` not integrable is excluded by `∫ ψ = 1` (a nonintegrable `ψ` has Bochner integral `0 ≠ 1`); the junk value of `⨆` over an unbounded family is avoided: all values lie in `[0,1]`;
`R = 0` excluded.  Compare the paper: "w = 1 if the paths meet `3R`", "w = 0 if they avoid `4R`": with a jitter radius `1/10` and `ω = 0` from `3.8`, the exact threshold is `3.9R`; this is a stricter reading of the paper's "`4R`" and costs nothing.
Correction (chief, 2026-12-24): `0 ≤ δ` added in (iii); if `E = 0` on `[a,T]` the hypothesis on `δ` is void and the bound is false for `δ < 0`.
INSTANCE: `E = E_s` (outer: `φ((t-s)/h')`, inner: indicator of the preceding inner step).  [R] (`iSup` bookkeeping) -/
theorem marker_properties {R Cω : ℝ} (hR : 0 < R) (E : ℝ → ℝ) (hE : ∀ t, 0 ≤ E t ∧ E t ≤ 1) (ω : ℝ → ℝ)
    (hω : ∀ r, 0 ≤ ω r ∧ ω r ≤ 1) (hω1 : ∀ r, 0 ≤ r → r ≤ 3.2 → ω r = 1) (hω0 : ∀ r, 3.8 ≤ r → ω r = 0)
    (hωL : LipschitzWith (Real.toNNReal Cω) ω) (ψ : Pos → ℝ) (hψ0 : ∀ ξ, 0 ≤ ψ ξ) (hψs : ∀ ξ, 1 / 10 < ‖ξ‖ → ψ ξ = 0)
    (hψ1 : ∫ ξ, ψ ξ = 1) (a T : ℝ) (x x' : ℝ → Pos) :
    (((∃ t ∈ Icc a T, E t = 1 ∧ ‖x t‖ ≤ 3 * R) → markerW E x R ω ψ a T = 1) ∧
      ((∀ t ∈ Icc a T, E t ≠ 0 → 3.9 * R ≤ ‖x t‖) → markerW E x R ω ψ a T = 0) ∧
      ∀ δ : ℝ, 0 ≤ δ → (∀ t ∈ Icc a T, E t ≠ 0 → ‖x t - x' t‖ ≤ δ) →
        |markerW E x R ω ψ a T - markerW E x' R ω ψ a T| ≤ Cω * δ / R) := by
  sorry

/-- **1.10b `prod_one_sub_diff_le`** (M0, "`|d^a(E_a) - d^a(I)| ≲_L 1/J_t` by the degree bound"): for `w, w' ∈ [0,1]` on a finite set `s`:
`|∏_{k∈s}(1 - w k) - ∏_{k∈s}(1 - w' k)| ≤ Σ_{k∈s} |w k - w' k|` (so the change of `d_ij = ∏_{k≠i,j}(1-w_ik)(1-w_jk)` is at most the sum of the changes of the `w`, and
only the `O_L(1)` indices `k` with `w_ik` or `w'_ik` non-zero count: the degree bound).  Route: induction on `s` with `|ab - a'b'| ≤ |a-a'| + |b-b'|` for `a,a',b,b' ∈ [0,1]`.  15 lines.
Edges: `s = ∅` (`0 ≤ 0`); the hypotheses `0 ≤ w, w' ≤ 1` are necessary (for `w = 2`, `w' = 0`, `s` a singleton the left side is `2 > |2 - 0|`? equal; for two factors `(1-2)(1-2) = 1` vs `1·1`: `0 ≤ 4`, still true; the real obstruction is `w = 3`, two factors: `4` vs `1`, `|...| = 3 ≤ 6`;
the claim is kept with `[0,1]` as in the paper).  **proved** below if the induction goes through; otherwise `sorry`. -/
theorem prod_one_sub_diff_le {ι : Type*} (s : Finset ι) (w w' : ι → ℝ) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1)
    (hw' : ∀ k, 0 ≤ w' k ∧ w' k ≤ 1) :
    |∏ k ∈ s, (1 - w k) - ∏ k ∈ s, (1 - w' k)| ≤ ∑ k ∈ s, |w k - w' k| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hP : 0 ≤ ∏ k ∈ s, (1 - w k) ∧ ∏ k ∈ s, (1 - w k) ≤ 1 :=
      ⟨Finset.prod_nonneg (fun k _ => by linarith [(hw k).2]),
        Finset.prod_le_one₀ (fun k _ => by linarith [(hw k).2]) (fun k _ => by linarith [(hw k).1])⟩
    have hP' : 0 ≤ ∏ k ∈ s, (1 - w' k) ∧ ∏ k ∈ s, (1 - w' k) ≤ 1 :=
      ⟨Finset.prod_nonneg (fun k _ => by linarith [(hw' k).2]),
        Finset.prod_le_one₀ (fun k _ => by linarith [(hw' k).2]) (fun k _ => by linarith [(hw' k).1])⟩
    set P := ∏ k ∈ s, (1 - w k)
    set P' := ∏ k ∈ s, (1 - w' k)
    have h1 : (1 - w a) * P - (1 - w' a) * P' = (1 - w a) * (P - P') + (w' a - w a) * P' := by ring
    have h2 : |(1 - w a) * (P - P')| ≤ |P - P'| := by
      rw [abs_mul]
      have : |1 - w a| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hw a).1, (hw a).2]
      nlinarith [abs_nonneg (P - P'), abs_nonneg (1 - w a)]
    have h3 : |(w' a - w a) * P'| ≤ |w a - w' a| := by
      rw [abs_mul, abs_sub_comm]
      have : |P'| ≤ 1 := by rw [abs_of_nonneg hP'.1]; exact hP'.2
      nlinarith [abs_nonneg (w a - w' a), abs_nonneg P']
    calc |(1 - w a) * P - (1 - w' a) * P'| = |(1 - w a) * (P - P') + (w' a - w a) * P'| := by rw [h1]
      _ ≤ |(1 - w a) * (P - P')| + |(w' a - w a) * P'| := abs_add_le _ _
      _ ≤ |P - P'| + |w a - w' a| := add_le_add h2 h3
      _ ≤ |w a - w' a| + ∑ k ∈ s, |w k - w' k| := by linarith [ih]

/-! ## 1.11  F104: marker excess at a restart (L8079-8347) -/

/-- **1.11 `marker_excess_cost`** (K1, "a change of the factor for `(i,k)` costs `O_L(h'(δ_i + δ_k)/R)`", L8100-8140).  Two time profiles `E, E'` (the markers of the two arrays `s, s'`) and the same paths displaced by `δ_i + δ_k` in the uniform sense on the support: by 1.10a (iii)
`|w - w'| ≤ Cω(δ_i+δ_k)/R` for each of the `≤ deg` partners `k` with a nonzero marker in either version, and by 1.10b `|d - d'| ≤ Σ_k (|w_ik - w'_ik| + |w_jk - w'_jk|)`.  Stated in the form of the algebraic consequence: for `w, w' ∈ [0,1]` with
`w k = w' k = 0` off a finset `s` of at most `deg` indices and `|w k - w' k| ≤ η` on it, `|∏_{k}(1 - w k) - ∏_k (1 - w' k)| ≤ deg · η`.
Route: 1.10b and `Finset.sum_le_card_nsmul`.  3 lines.  INSTANCE: `η = Cω(δ_i+δ_k)/R = O_L(h'/τ)` (the displacement of the paths changes by `h'`-scale amounts, `h'/τ` after `δ ≤ h'`).
The exact identity (K2) `x^{s'}_ik - x^s_ik = ∫_s^{s'}(t-u)(F - E^s) du + ∫_{s'}^t (t-u)(E^{s'} - E^s) du` is Level 0 `ref_position_difference` (already stated); (K3) is the sum of the displayed terms and the scale rows (Certificates `F97F104`).
Edges: `deg = 0` (`s = ∅`: both products are `1`... the empty product, difference `0`); `η ≥ 0`.  **proved** (from 1.10b) -/
theorem marker_excess_cost {ι : Type*} (s : Finset ι) (w w' : ι → ℝ) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1)
    (hw' : ∀ k, 0 ≤ w' k ∧ w' k ≤ 1) {η : ℝ} (hη : ∀ k ∈ s, |w k - w' k| ≤ η) :
    |∏ k ∈ s, (1 - w k) - ∏ k ∈ s, (1 - w' k)| ≤ s.card * η := by
  calc _ ≤ ∑ k ∈ s, |w k - w' k| := prod_one_sub_diff_le s w w' hw hw'
    _ ≤ ∑ k ∈ s, η := Finset.sum_le_sum hη
    _ = s.card * η := by simp
/-- **1.13a `factorial_tail_arith`** (end of W2: `m^b/b! ≤ (e m/b)^b ≤ e^{-b}` when `e² m ≤ b`).  From `b^b/b! ≤ e^b` (`Real.pow_div_factorial_le_exp`).
Edges: `b ≥ 1` (for `b = 0` the right side `1` is still `≥ 1`, but `e² m ≤ 0` forces `m = 0`, true too; kept `1 ≤ b`); `m ≥ 0`.  **proved** -/
theorem factorial_tail_arith {m : ℝ} {b : ℕ} (hm : 0 ≤ m) (hb : 1 ≤ b) (h : Real.exp 2 * m ≤ b) :
    m ^ b / (b.factorial : ℝ) ≤ Real.exp (-(b : ℝ)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have h1 : (b : ℝ) ^ b / b.factorial ≤ Real.exp b := Real.pow_div_factorial_le_exp _ hb0.le b
  have h2 : m ≤ Real.exp (-2) * b := by
    have e1 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos (-2)).le
    calc m = Real.exp (-2) * (Real.exp 2 * m) := by rw [← mul_assoc, e1, one_mul]
      _ ≤ Real.exp (-2) * b := this
  have h3 : m ^ b ≤ (Real.exp (-2) * b) ^ b := pow_le_pow_left₀ hm h2 b
  have h4 : m ^ b / b.factorial ≤ (Real.exp (-2) * b) ^ b / b.factorial :=
    div_le_div_of_nonneg_right h3 hf.le
  have h5 : (Real.exp (-2) * b) ^ b / b.factorial = Real.exp (-2 * b) * ((b : ℝ) ^ b / b.factorial) := by
    rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf
  calc m ^ b / b.factorial ≤ _ := h4
    _ = _ := h5
    _ ≤ Real.exp (-2 * b) * Real.exp b := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (-(b : ℝ)) := by rw [← Real.exp_add]; ring_nf


/-! ## 1.12  F112: inner current term (L9657-9880) -/

/-- **1.12 `scalar_bernstein_independent`** (F3, "Bernstein at confidence `p_+L^C`": the sum of the conditionally independent edge differences).  ABSTRACTED: after freezing the coarse marks and the shifts, the differences
`Y_e = J_ij(…) Δ_ij` are independent functions of one free endpoint mark each (`Y e` of the `e`-th coordinate), `|Y_e - E Y_e| ≤ c` (the cap `C_L s_*² / C_L M Δ_c`), `Σ Var ≤ V` (the variance `M Δ_c · B Σ J Δ`), and the paper's output is
`P(|Σ Y - Σ E Y| ≥ √(2Vt) + c t/3) ≤ 2 e^{-t}`.  The remaining claims of 1.12 are tuple counts, i.e. `grid_tuple_count` (1.6a) with the rows `W^z_ij B^c_ik` (`tree_row_probability`, 1.8) and the scale rows `F112` of `Certificates.lean`.
Route: Bernstein for independent bounded variables (Mathlib has no Bernstein inequality: reuse the proof of Part D `fibre_signed_vector` (Step/Exterior/Bernstein.lean), which is the vector case with `k`-fibre; the scalar case is `d = 1` there), applied to `±Y`.  About 60 lines using D.
Edges: `n = 0` (`Σ = 0`, event empty for `t > 0`; for `t = 0` the threshold is `0` and `0 < 0` is false: the statement uses `<` so the event is empty); `t < 0` excluded; `V` must dominate the variances (a hypothesis, junk-free since `Y` bounded hence integrable);
`c ≥ 0`.  INSTANCE: `n = |E|` free endpoints, `t = L² log N`. [R] (`fibre_signed_vector` signature adaptation). -/
theorem scalar_bernstein_independent {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ}
    (Y : Fin n → α → ℝ) (hY : ∀ e, Measurable (Y e)) {c V t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hcap : ∀ e z, |Y e z - ∫ z', Y e z' ∂μ| ≤ c)
    (hV : ∑ e, ∫ z, (Y e z - ∫ z', Y e z' ∂μ) ^ 2 ∂μ ≤ V) :
    (Measure.pi fun _ : Fin n => μ)
        {ω | Real.sqrt (2 * V * t) + c * t / 3 < |∑ e, Y e (ω e) - ∑ e, ∫ z', Y e z' ∂μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  sorry

/-! ## 1.13  F118: erased-list pair counting (L10446-10519) -/

/-- **1.13b `catalogue_family_tail`** (W2, W3: T2 plus the union over the prescribed grid family).  `F` is a finite family of grid-rounded catalogues (prescribed before the marks, `|F| ≤ exp(C ℓ₀ log N)`), for each `c ∈ F` and each tuple index `a`
(a label for W2; the launch group of a target, of size `≤ m_0`, for W3: the tuple is the group, Level 2) an event `W c a` depending on the marks of `support c a` only.  If for every `c` the mean `Σ_a P(W c a) ≤ m` with `e² m ≤ b`, then
`P(∃ c ∈ F, ∃ b pairwise disjoint witnessed tuples) ≤ |F| e^{-b}`.
Route: Level 0 `disjoint_witness_tail` (T2) for each `c`, `factorial_tail_arith`, `measure_iUnion_fintype_le`.  About 20 lines.  **This statement restates T2 inside a union, so it is proved from T2 once Level 0 is proved; here `sorry`.**
Edges: `F = ∅` (probability `0`); `b = 0` excluded by `1 ≤ b` (for `b = 0` the event is everything and the bound `|F|` is false when `|F| = 0`... the event is then empty, and when `|F| ≥ 1` bound `≥ 1`: true; kept `1 ≤ b` for `factorial_tail_arith`);
`support c a = ∅` allowed; the realised catalogue belongs to `F` only after rounding (Level 2: rounding error `≤ N^{-C}` below the mesh).  ABSTRACTED: the events `E_i(c)` (path of `i` visits `c` twice) are not defined here; the mean `m ≤ p N^{-c₀}` is a certificate row (`F118` rows of `Certificates.lean`).
W1 (existence of the catalogue) is `random_subset_hits` (1.4a) with `π = ρ_Q`, `A r, B r` = the first and the last quarter of the partner pairs of the target `r`. [R] (the family must be independent of the marks) -/
theorem catalogue_family_tail {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    {Fam : Type} [Fintype Fam] {ι : Type v} [Fintype ι] (support : Fam → ι → Finset (Fin N))
    (W : Fam → ι → Set (Fin N → α)) (hW : ∀ c a, MeasurableSet (W c a))
    (hdep : ∀ c a (Z Z' : Fin N → α), (∀ i ∈ support c a, Z i = Z' i) → (Z ∈ W c a ↔ Z' ∈ W c a))
    {m : ℝ} {b : ℕ} (hb : 1 ≤ b) (hmean : ∀ c, ∑ a, ((Measure.pi fun _ : Fin N => μ) (W c a)).toReal ≤ m)
    (hmb : Real.exp 2 * m ≤ b) :
    (Measure.pi fun _ : Fin N => μ)
        {Z | ∃ c : Fam, ∃ s : Finset ι, s.card = b ∧ (s : Set ι).PairwiseDisjoint (support c) ∧ ∀ a ∈ s, Z ∈ W c a} ≤
      ENNReal.ofReal ((Fintype.card Fam : ℝ) * Real.exp (-(b : ℝ))) := by
  sorry

/-- **1.13c `family_union_exponent`** (end of W2): `|F| ≤ exp(A)` and `b ≥ A + a log N` give `|F| e^{-b} ≤ N^{-a}`.  With `A = C ℓ₀ log N` (`ℓ₀ ≤ p N^{-c₂}`), `b = ⌈p/L^{1/2}⌉`: `b ≥ A + a log N` for large `N`
(certificate row `F118`).  Edges: `N > 0` (for `N = 0`, `log 0 = 0` and `0^{-a} = 0 ^ (-a)` is junk: excluded).  **proved** -/
theorem family_union_exponent {Fcard A b a N : ℝ} (hN : 0 < N) (hF : Fcard ≤ Real.exp A) (hF0 : 0 ≤ Fcard)
    (hb : A + a * Real.log N ≤ b) : Fcard * Real.exp (-b) ≤ N ^ (-a) := by
  have h1 : Fcard * Real.exp (-b) ≤ Real.exp A * Real.exp (-b) :=
    mul_le_mul_of_nonneg_right hF (Real.exp_pos _).le
  have h2 : Real.exp A * Real.exp (-b) ≤ Real.exp (-(a * Real.log N)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
  have h3 : N ^ (-a) = Real.exp (-(a * Real.log N)) := by
    rw [Real.rpow_def_of_pos hN]; ring_nf
  linarith

/-! ## 1.14  F119: negative scalar test at small speeds (L10520-10602) -/

/-- **1.14a `rlog_opnorm_le`** (S2, eigenvalues of `DG`, UPPER bound with the factor `L`): `G = radialLog ε` of Part D (`G(x) = (x/|x|) log(1+|x|/ε)`, checked equal: `radialLog ε x = log(1+‖x‖/ε)/‖x‖ • x`).
`‖DG(x)‖ ≤ 4 (1 + log(1+‖x‖/ε))/(ε+‖x‖)`, hence `≤ C L/(ε+r)` on the polynomial box.  The paper has `2(1+log(1+t))/(ε+r)` for the eigenvalues; the constant `4` here is what D's `fderiv_rlog_opNorm_le` (`‖DG‖ ≤ 2 rlogCoef`) and `rlogCoef_mul_add_le`
(`rlogCoef (ε+a) ≤ 2 + 2 log(1+a/ε)`) give, so it is a (harmless) factor-2 deviation.  The LOWER bound `⟨w,DG w⟩ ≥ ‖w‖²/(ε+‖x‖)` is D's `rlog_hessian_ne`/`radialLog_facts`, not restated.
Edges: `x = 0` (`DG(0) = ε⁻¹ I`: `‖·‖ = 1/ε ≤ 4/ε`); `fderiv` junk where `radialLog` is not differentiable: it is differentiable everywhere for `ε > 0` (D). **proved** -/
theorem rlog_opnorm_le (ε : ℝ) (hε : 0 < ε) (x : Pos) :
    ‖fderiv ℝ (radialLog ε) x‖ ≤ 4 * (1 + Real.log (1 + ‖x‖ / ε)) / (ε + ‖x‖) := by
  have h1 := fderiv_rlog_opNorm_le ε hε x
  have h2 := rlogCoef_mul_add_le ε ‖x‖ hε (norm_nonneg x)
  have h3 : 0 < ε + ‖x‖ := by linarith [norm_nonneg x]
  rw [le_div_iff₀ h3]
  nlinarith

/-- **1.14b `speed_ratio_lower`** (S2): for `U > 0` and `U/2 ≤ ‖v‖ ≤ 2U`, `1/5 ≤ ‖v‖²/(U² + ‖v‖²)` (the paper's `|v|² c_U(v) ≥ 1/5`).  **proved** -/
theorem speed_ratio_lower {U s : ℝ} (hU : 0 < U) (hs1 : U / 2 ≤ s) (hs2 : s ≤ 2 * U) : 1 / 5 ≤ s ^ 2 / (U ^ 2 + s ^ 2) := by
  have h0 : 0 < U ^ 2 + s ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) h0]
  nlinarith

/-- **1.14c `bounded_overlap_sum`** (S3, `Σ_c β_c ≤ 36`): weights `0 ≤ β_c ≤ 1` supported in sets `S_c`, any point in at most `36` of them: `Σ_c β_c x ≤ 36`.  (The count `6² = 36` of fivefold boxes of side `1/100` containing a point of the plane of transported coordinates
is Level 2.)  **proved** -/
theorem bounded_overlap_sum {X κ : Type*} [Fintype κ] [DecidableEq κ] (β : κ → X → ℝ) (S : κ → Set X) (hβ : ∀ c x, 0 ≤ β c x ∧ β c x ≤ 1)
    (hsupp : ∀ c x, x ∉ S c → β c x = 0) (x : X) [∀ c, Decidable (x ∈ S c)]
    (hcount : (Finset.univ.filter (fun c => x ∈ S c)).card ≤ 36) : ∑ c, β c x ≤ 36 := by
  have h1 : ∑ c, β c x = ∑ c ∈ Finset.univ.filter (fun c => x ∈ S c), β c x := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun c _ => by by_cases h : x ∈ S c <;> simp [h, hsupp c x])
  rw [h1]
  calc ∑ c ∈ Finset.univ.filter (fun c => x ∈ S c), β c x ≤ ∑ c ∈ Finset.univ.filter (fun c => x ∈ S c), (1 : ℝ) :=
        Finset.sum_le_sum (fun c _ => (hβ c x).2)
    _ = (Finset.univ.filter (fun c => x ∈ S c)).card := by simp
    _ ≤ 36 := by exact_mod_cast hcount

/-- **1.14d `occupation_from_test`** (S5, "integrated bound from the negative test"): `g` the test, `Q` the occupation density, `c > 0`.  If the free-transport derivative gives `g(b) - g(a) ≥ c ∫_a^b Q - η (b - a) - Jmp`
(`Jmp` = total jump of the additions, `≤ C_L k s²/U`; `η` the negligible `C L d_s/U`) and `-A₀ ≤ g(a)`, `g(b) ≤ A₁` (`|g| ≤ C L k s²/U` at both ends), then `c ∫ Q ≤ A₀ + A₁ + Jmp + η (b-a)`.
ABSTRACTED: the test `g` and its jumps are Level 2 (they need the piecewise-smooth path structure of Part D, PLAN G5); this is the integrated inequality with the jump term as a hypothesis.  Edges: `a > b` is harmless (all terms are signed: stated for `a ≤ b`). **proved** -/
theorem occupation_from_test {gA gB c intQ η Jmp A₀ A₁ a b : ℝ} (hab : a ≤ b)
    (hg : c * intQ - η * (b - a) - Jmp ≤ gB - gA) (hA : -A₀ ≤ gA) (hB : gB ≤ A₁) :
    c * intQ ≤ A₀ + A₁ + Jmp + η * (b - a) := by linarith

/-! ## 1.15  F116: integrated occupation (L10082-10256) -/

/-- **1.15a `line_occupation_integral`** (E1, Claim A): for a straight relative path `a + s w` (`w ≠ 0`) and `ε > 0`, over any interval `I`: `∫_I (1 + ‖a + s w‖/ε)^{-2} ds ≤ 2ε/‖w‖`.
Route: `‖a + s w‖ ≥ ‖w‖ |s - s*|`, `s* = -⟨a,w⟩/‖w‖²` (orthogonal projection), then `∫_ℝ (1 + ‖w‖|s-s*|/ε)^{-2} ds = 2ε/‖w‖` (`integral_comp_abs`/`integral_rpow`-type).  About 50 lines.
Edges: `w = 0` excluded (then the integrand is constant and the bound false for long `I`); `I` unbounded: the integrand is integrable, the bound holds; Bochner integral junk avoided by integrability (`Integrable` is automatic here, stated by the proof). [no risk] -/
theorem line_occupation_integral (ε : ℝ) (hε : 0 < ε) (a w : Pos) (hw : w ≠ 0) (lo hi : ℝ) :
    ∫ s in Icc lo hi, (1 + ‖a + s • w‖ / ε) ^ (-(2 : ℝ)) ≤ 2 * ε / ‖w‖ := by
  sorry

/-- **1.15b `occupation_sum`** (Claim A, assembly: fast pairs by E1, slow pairs by the trivial bound): the sources `j ∈ J` are split into fast `F` (relative speed `≥ w_j`, integral `≤ 2ε/w_j`) and slow `S` (integrand `≤ 1`).  Then
`∫_I Σ_j f_j ≤ 2ε Σ_{F} 1/w_j + |S| |I|`.  ABSTRACTED: the integrands `f_j` and the split are given; the number `|S|` and the sum `Σ 1/w_j` are bounded by the counting hypotheses (G2), (G3) of the standing good event, which is Level 2
(setting of F-S1: reference marks, balls, groups): `Σ_F 1/w_j ≤ C_L(…)` gives the terms `ε/W_r` and `M ε/V°`; the slow count gives the `|I|` term (the paper's `|I|` term has the factor `Σ_{slow} 1` bounded by `C_L`).  Route: `integral_finset_sum`, `integral_mono`.  **proved** -/
theorem occupation_sum {J : Type*} [Fintype J] [DecidableEq J] (f : J → ℝ → ℝ) (F : Finset J) (w : J → ℝ) {lo hi ε : ℝ} (hlohi : lo ≤ hi) (hε : 0 < ε)
    (hf0 : ∀ j u, 0 ≤ f j u) (hfi : ∀ j, IntegrableOn (f j) (Icc lo hi))
    (hfast : ∀ j ∈ F, ∫ u in Icc lo hi, f j u ≤ 2 * ε / w j)
    (hslow : ∀ j ∉ F, ∀ u, f j u ≤ 1) :
    ∫ u in Icc lo hi, ∑ j, f j u ≤ 2 * ε * ∑ j ∈ F, 1 / w j + ((Finset.univ \ F).card : ℝ) * (hi - lo) := by
  have hsum : ∫ u in Icc lo hi, ∑ j, f j u = ∑ j, ∫ u in Icc lo hi, f j u :=
    MeasureTheory.integral_finsetSum _ (fun j _ => hfi j)
  rw [hsum, ← Finset.sum_sdiff (Finset.subset_univ F)]
  have h1 : ∑ j ∈ F, ∫ u in Icc lo hi, f j u ≤ 2 * ε * ∑ j ∈ F, 1 / w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => by rw [mul_one_div]; exact hfast j hj)
  have h2 : ∑ j ∈ Finset.univ \ F, ∫ u in Icc lo hi, f j u ≤ ((Finset.univ \ F).card : ℝ) * (hi - lo) := by
    calc ∑ j ∈ Finset.univ \ F, ∫ u in Icc lo hi, f j u ≤ ∑ j ∈ Finset.univ \ F, (hi - lo) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjF : j ∉ F := (Finset.mem_sdiff.1 hj).2
          calc ∫ u in Icc lo hi, f j u ≤ ∫ u in Icc lo hi, (1 : ℝ) :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall (hf0 j)) (integrableOn_const (by simp))
                  (Filter.Eventually.of_forall (hslow j hjF))
            _ = hi - lo := by simp [hlohi]
      _ = _ := by simp; ring
  linarith

/-- **1.15c `tent_scaling`** (Claim B, the scaling `θ = ε/W`, `ℓ = λ = s²/W²`; the algebra of the inequality, NOT the insertion into `negative_from_occupation`, which needs G5/G4).  Claim A in the dimensionless variable (`u~ = u/θ`, interval of half-width `h`, length `2h`) reads
`Jint ≤ C (2h + W/W_r + M W/V°)`.  With `ℓ h² ≤ κ²` (`κ = L^{-4}`, i.e. `h ≤ κ W/s`), `ℓ = s²/W²` and `tent ≤ h`:
`ℓ h Jint ≤ 2 C κ² + C κ s (1/W_r + M/V°)`.  (The paper: `C_L L^{-8} + C_L L^{-4}(s/W_r + M s/V°)`.)  Edges: `s, W > 0`, `h ≥ 0`, `κ ≥ 0`, `C ≥ 0`, `W_r, V° > 0`. **proved** -/
theorem tent_scaling {s W h κ C Wr V0 M Jint : ℝ} (hs : 0 < s) (hW : 0 < W) (hh : 0 ≤ h) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hWr : 0 < Wr) (hV0 : 0 < V0) (hM : 0 ≤ M) (hℓ : (s ^ 2 / W ^ 2) * h ^ 2 ≤ κ ^ 2)
    (hJ : Jint ≤ C * (2 * h + W / Wr + M * W / V0)) :
    (s ^ 2 / W ^ 2) * h * Jint ≤ 2 * C * κ ^ 2 + C * κ * s * (1 / Wr + M / V0) := by
  have hsh : s * h / W ≤ κ := by
    have : (s * h / W) ^ 2 ≤ κ ^ 2 := by
      calc (s * h / W) ^ 2 = (s ^ 2 / W ^ 2) * h ^ 2 := by field_simp
        _ ≤ κ ^ 2 := hℓ
    exact (pow_le_pow_iff_left₀ (by positivity) hκ (by norm_num)).1 this
  have hℓ0 : 0 ≤ (s ^ 2 / W ^ 2) * h := by positivity
  have h1 : (s ^ 2 / W ^ 2) * h * Jint ≤ (s ^ 2 / W ^ 2) * h * (C * (2 * h + W / Wr + M * W / V0)) :=
    mul_le_mul_of_nonneg_left hJ hℓ0
  have e1 : (s ^ 2 / W ^ 2) * h * (C * (2 * h)) = 2 * C * ((s ^ 2 / W ^ 2) * h ^ 2) := by ring
  have e2 : (s ^ 2 / W ^ 2) * h * (C * (W / Wr + M * W / V0)) = C * (s * (s * h / W)) * (1 / Wr + M / V0) := by
    field_simp
  have h3 : 2 * C * ((s ^ 2 / W ^ 2) * h ^ 2) ≤ 2 * C * κ ^ 2 := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h4 : C * (s * (s * h / W)) * (1 / Wr + M / V0) ≤ C * (s * κ) * (1 / Wr + M / V0) := by
    have hp : 0 ≤ C * s := by positivity
    have : C * (s * (s * h / W)) ≤ C * (s * κ) := by
      have := mul_le_mul_of_nonneg_left hsh hp
      linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  nlinarith [h1, e1, e2, h3, h4]

/-! ## 1.16  M10: `macro:moderate` count (L11015-11130) -/

/-- **1.16 `moderate_levels_union`** (M10 steps 1-3 and the closing union).  The count `#{i : I_i ≥ D'} ≤ C p R'` is T2 per dyadic `D'` and per catalogue-like family with `b = ⌈C p R'⌉`: statement through `catalogue_family_tail` (1.13b) with `Fam` = the family of lists and
`ι` = the tuples (launch groups); here the final numerical step: if `b ≥ A + a log N` and `|F| ≤ e^A` then the failure probability of one level is `≤ N^{-a}`, and over `J + 1 ≤ C log N` dyadic levels `≤ (J+1) N^{-a}`.
Level 0 `moderate_charge_sum` converts the count `cnt_j ≤ C p 2^j` into the charge `Σ_j 2 (D/2^j) cnt_j ≤ 2 C p D (J+1)`.  Together: the moderate impulse count of the paper.  The non-numerical content (the list `macro:list`, the trigger/regular split, the entry-count template L10603-11010) is **Level 2**
(needs F-S1/F-S2 and G5).  **proved** (levels union) -/
theorem moderate_levels_union (J : ℕ) (a N : ℝ) (pfail : ℕ → ℝ) (hN : 0 < N) (hpf : ∀ j ≤ J, pfail j ≤ N ^ (-a)) :
    ∑ j ∈ Finset.range (J + 1), pfail j ≤ (J + 1) * N ^ (-a) := by
  calc ∑ j ∈ Finset.range (J + 1), pfail j ≤ ∑ j ∈ Finset.range (J + 1), N ^ (-a) :=
        Finset.sum_le_sum (fun j hj => hpf j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    _ = (J + 1) * N ^ (-a) := by simp

/-! ## Name list -/
#check @shell_translation_majorant
#check @product_estimate
#check @moment_kernel_exists
#check @kernel_shift_derivatives
#check @first_order_cancellation
#check @grid_interpolation
#check @mean_bias_bound
#check @clipping_bias
#check @near_cover_probability
#check @far_cover_probability
#check @random_subset_hits
#check @case_inequality_small
#check @two_visit_mean_bound
#check @convexity_defect_hessian
#check @shell_sum_geometric
#check @grid_tuple_count
#check @tree_mean_bound
#check @boundary_volume_bound
#check @column_calculation
#check @heavy_entry_bound
#check @schur_test
#check @price_engine_bound
#check @tree_row_probability
#check @shell_derivative_majorant
#check @majorant_split
#check @marker_properties
#check @prod_one_sub_diff_le
#check @marker_excess_cost
#check @factorial_tail_arith
#check @scalar_bernstein_independent
#check @catalogue_family_tail
#check @family_union_exponent
#check @rlog_opnorm_le
#check @speed_ratio_lower
#check @bounded_overlap_sum
#check @occupation_from_test
#check @line_occupation_integral
#check @occupation_sum
#check @tent_scaling
#check @moderate_levels_union

end PartF.Level1
