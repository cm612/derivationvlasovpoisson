module

public import ChaosF.Level1.Proofs.ProductEstimate
public import ChaosF.Level1.Proofs.KernelShift
public import ChaosF.Level1.Proofs.MomentKernel
public import ChaosF.Level1.Proofs.ShellTranslation
public import ChaosF.Level1.Proofs.FirstOrderCancellation
public import ChaosF.MathlibImports
public import ChaosF.Level1.Defs
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Infra.Product
public import RepulsiveChaos.Step.Exterior.Cover
public import RepulsiveChaos.Step.Exterior.Bernstein
public import RepulsiveChaos.Infra.Convex.DeterminantIntegrability
public import RepulsiveChaos.Blocks.MixedBounds

@[expose] public section

/-!
# Part F, Level1: 1.1-1.2: shell majorants, product estimate, moment kernels, signed outer shift

Statements and docstrings VERBATIM from `harness/blueprint/lean/Level1.lean` (library split by topic).
Every theorem of this file is proved, with no `sorry` in the library: the proofs are in
this file or reduce to lemmas of the modules imported above.  5 theorems.
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PartF.Level1

open RepulsiveChaos

universe u v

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
        ∫⁻ x, ENNReal.ofReal (G x) ≤ ENNReal.ofReal (C * C₀ * min z d) :=
  ChaosF.Proofs.shell_translation_majorant_proof σ hσ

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
      ∏ e, (16 * M₀ * (∫⁻ t in I e, w e t) * ∑ z, ∫⁻ y, G z (d e) y) :=
  ChaosF.Proofs.product_estimate_proof Ω hc ho h0 h1 π hπ I hI w hw d G hG yF yZ hmeas hΦ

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
          ∫ x, L (fun _ => x) • D x = 0 :=
  ChaosF.Proofs.moment_kernel_exists_of_radial radialField (fun _ _ => rfl) χ₀ hχ₀ hχ0 hχ1 ψ a b hψ hψ0 hψne hψs ha hab hb34 hord C₁ hC₁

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
            C * R ^ (-(m : ℝ)) * (R + ‖y xh‖) ^ (-(3 : ℝ)) * Δ :=
  ChaosF.Proofs.kernel_shift_derivatives_proof (E := Pos) Cs A c hA hc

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
      2 * K₂ * ρ ^ 2 * ∫ Y, ‖fderiv ℝ D Y‖ :=
  ChaosF.Proofs.first_order_cancellation_proof hρ D hDc hsupp hodd hdiff hint T hT hT2

end PartF.Level1
