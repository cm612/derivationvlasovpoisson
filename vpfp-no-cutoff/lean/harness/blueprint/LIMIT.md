# BLUEPRINT LIMIT: the limiting equation (paper section 2, L216-323), node group G5

Statements elaborated in `scratch/blueprint/Limit.lean` (compiles, only `sorry`); every Lean block below is copied from it.
Target: the frozen `LimitEquationPart` (`Setting/MainStatement.lean`) with `IsProbSolution` (`Setting/Limit.lean`), whole space and torus.
Modules proposed: `Limit/{Kernel,Gauss,Shear,Norms,Duhamel,Measures,Probability,Regularity,Main}.lean`.

## 0. Design decisions and deviations from the paper

1. **No abstract semigroup theory.** `S_τ` is the explicit operator `T_Γ` of `shearOp`: `(S_τ h)(z') = ∫ Γ_τ(a,b) h(x'-a-τ(v'-b), v'-b) d(a,b)`. All estimates are Hölder/Jensen
   against one fixed kernel lemma (`shearOp_normB_le`) plus Gaussian moments (`gam_moments`). `Γ_τ` is written as a product of two Gaussians (`b ~ N(0,2στ)`, `a - τb/2 ~ N(0,στ³/6)`): this
   is exactly the law of `(√(2σ)∫_0^τ B, √(2σ)B_τ)`, density `exp(-¼...)` computed by completing the square from the covariance `2σ[[τ³/3, τ²/2],[τ²/2, τ]]` (check `det = σ²τ⁴/3`).
   Dimensionless variables `u = (a-τb/2)/τ^{3/2}`, `w = b/τ^{1/2}` give `Γ_τ d(a,b) = γ(u,w) d(u,w)` with fixed `γ`, hence all moment bounds and all the powers of `τ` below
   (`gamD = -(3u/(στ^{1/2}) + w/(2στ^{1/2})) Γ`, `gamX = -(6u/(στ^{3/2})) Γ`).
2. **Duhamel formula in dual form for measures, in direct form for `B`-functions.** `S_τ(∇_v·g)(z') = ∫ ⟨gamD(a,b), g(z)⟩ dz` (integration by parts in `v`: `-(τ∇_a + ∇_b)Γ` pulled back, sign as in `gamD`).
   Dual: `∇_v P_τφ(z) = -∫ φ(z'') gamD(...) dz''`, so `|∇_v P_τ φ| ≤ ‖gamD‖_{L¹} ‖φ‖_∞ ≲ τ^{-1/2}‖φ‖_∞`: this is all that the TV-uniqueness needs.
3. **Probability and positivity without continuous-time Girsanov.** The paper builds the probability solution of the linear equation from Girsanov. Decision P1 forbids stochastic integrals. Instead:
   (i) solve the nonlinear Duhamel equation in `C([0,T],B)`; (ii) prove eq:lip for it (group R); (iii) then `E = K∗ρ_h` satisfies `OneField`, the one-particle law `onePathLaw` exists pathwise, its wrapped
   marginals are narrowly continuous probability measures solving the weak form with `E` (DYNKIN `dynkin_killed` with `N = k = 1`, `ζ = ζ_M` the hitting time of `{|V| ≥ M}`, `M → ∞`, drift `b = E_{t∧T}(X_t)`; `onePath_marginals_weak`);
   (iv) TV uniqueness for the linear equation (group M) identifies them with `h dz`, so `h ≥ 0` and `h` is a probability solution. This is a different order of arguments from the paper (paper: Girsanov first); the statement is the same.
4. **eq:lip through translation differences.** `lip_bound` and `translation_bound` use `‖h_t(·+ξ) - h_t‖_B ≲ |ξ| t^{-3/2}` instead of `∇_x`: no weak derivatives, Lipschitz constants come out directly (what `OneField.lip` needs).
   Only `n = 1` and only spatial translations are needed (so the paper's `A_{j,n}` with `∇_{x,v}^n` and the commutation `∇_v S_a = S_a(∇_v - a∇_x)` are not needed). The kernel facts are `gamX` bounds.
5. **Not formalised (declared deviations, consistent with PLAN):** smoothness for `t > 0` (paper L286-294; nothing in sections 3-5 or in the frozen statements uses smoothness: joint continuity of `E` follows from
   `f ∈ C([0,T],B)`, see `field_continuous`), and the Remark (L295-323, identification with the Fefferman-Wang-type solution): uniqueness is proved in the class of `IsProbSolution`, as in L252-265.
6. **Torus.** All functions are `ℤ³`-periodic in `x`; norms are taken over `Ω = cell × ℝ³` (`normB`, `volume.restrict G.domain`); the datum is replaced by `perExt G f_in`. `S_τ` and `P_τ` preserve periodicity and
   the shear commutes with lattice translations, so `lintegral_shear_domain` (tiling) replaces measure preservation. Facts about `K` that are used on the torus are in group K and derived below from `Interaction`.
7. **Time interval.** `limit_equation_part` is stated for every `T ≤ T0` (the hierarchy shrinks `T` finitely often, paper L328; the main statement fixes one `T` for all parts).
8. **Data.** `T0` and the radius `Bd` depend only on `(I, B0)`, `B0 = B0(α, M_α, Λ)` from `data_normB_le`: `‖f‖_1 = 1` and `∫⟨v⟩^{4p} f^p ≤ Λ^{p-1} ∫⟨v⟩^{4p} f ≤ Λ^{p-1} C_{α,p} M_α` since `⟨v⟩^{4p} ≤ C_{α,p} e^{α|v|²}`.
   The ball radius in the contraction is `2 C₁ B0 + 1`, with `C₁` the bound `(E1)` (so no division by a possibly zero `sup ‖S_t f_in‖`).

## 1. What the later sections use from section 2 (read L325-1186), and nothing else

* (U1) `‖ρ_t‖_{L¹} = 1`, `‖ρ_t‖_{L^p} ≲ 1` uniformly on `[0,T]` (hence `‖ρ_t‖_{L²} ≲ 1` by interpolation): L329-345 (`sup_x ∫ Q(|x-y|) ρ_t(y) dy ≲ 1` by Hölder), L352 (`‖ρ_0‖_2`), L902 (density of a difference `≤ ‖ρ_t‖_2²`).
  Provided by: `rho_bounds` applied to `h_t` with `normB (h_t) ≤ Bd`.
* (U2) `‖E_t‖_∞ ≲ 1` and `‖K_D ∗ ρ_t - E_t‖_∞ ≲ D^{d_0-2}` (L821): `kconv_bound`, `kconv_near_bound` (explicit radius `r = D`).
* (U3) `E` jointly continuous on `[0,T] × ℝ³` and `‖E_t(x) - E_t(y)‖ ≤ C t^{-9/(2p)} |x-y|` with `t^{-9/(2p)} ∈ L¹(0,T)` (L757-758): `field_continuous`, `lip_bound`; gives `OneField`.
* (U4) `P = onePathLaw` with this field and `P^{⊗N}` as reference (L750-790): `limit_equation_part` (existence/uniqueness of the one-particle path).
* (U5) Nothing about exponential moments of `f_t`, nothing about `L^∞` of `f_t`, nothing about smoothness or `∇_v`: the exponential weights in the hierarchy are those of `f_in` (L420-428, `IsInitialDensity`), and `f_t` enters only via `ρ_t`.
  (Checked by search for `f_t`, `\rho_t`, `E_t`, `eq:lip`, `\mathcal B` in L325-1186; also L940-1050 (end of proof) uses only (U1)-(U4)).

## 2. Lemmas in proof order

Independent groups (can be given to different writers): **K** (kernel, only `Setting`), **G** (Gaussian kernel and shear operator, pure analysis), **N** (norms and Hölder bounds for `K∗ρ`, needs K and G0); **D** (needs G, N), **M** (needs G, N, D), **P** (needs DYNKIN D9, ODE, M), **R** (needs D, N), **F** (assembly, needs all).
K, G0-G6, N1-N3 are mutually independent (six writers could start at once).

### Group K. The kernel `K` from the `Interaction` structure (~450 lines)
```lean
/-- Distance to the singular set `periods` (`{0}` on `ℝ³`, `ℤ³` on the torus). -/
noncomputable def dper (G : Geometry) (x : Pos) : ℝ := Metric.infDist x G.periods

```
```lean
theorem kernel_measurable (I : Interaction) : Measurable I.K := by sorry
```
```lean
theorem kernel_differentiableAt (I : Interaction) {x : Pos} (hx : x ∉ I.geom.periods) :
    DifferentiableAt ℝ I.K x := by sorry
```
```lean
theorem kernel_continuousOn (I : Interaction) : ContinuousOn I.K I.geom.periodsᶜ := by sorry
```
```lean
/-- `|K(x)| ≲ d(x)^{-2}` and `|DK(x)| ≲ d(x)^{-3}`, `d = dist(x, periods)`. -/
theorem kernel_bounds (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∉ I.geom.periods,
    ‖I.K x‖ ≤ C * dper I.geom x ^ (-2 : ℝ) ∧ ‖fderiv ℝ I.K x‖ ≤ C * dper I.geom x ^ (-3 : ℝ) := by
  sorry
```
```lean
theorem kernel_periodic (I : Interaction) (h : I.geom = .torus) :
    ∀ x ∉ I.geom.periods, ∀ y ∈ I.geom.periods, I.K (x + y) = I.K x := by sorry
```
```lean
/-- Local `L^q` integrability of `d^{-s}`, uniformly in the centre: for `s < 3`, `0 < r ≤ 1/2`,
`∫_{y ∈ cell, d(x-y) < r} d(x - y)^{-s} dy = 4π r^{3-s}/(3-s)`. -/
theorem integral_dper_rpow_near (G : Geometry) {s r : ℝ} (hs : s < 3) (hr : 0 < r) (hr2 : r ≤ 1 / 2)
    (x : Pos) :
    ∫ y in G.cell, (if dper G (x - y) < r then dper G (x - y) ^ (-s) else 0)
      = 4 * Real.pi * r ^ (3 - s) / (3 - s) := by sorry
```
Facts needed on the torus, and only these: (T1) `K` periodic and smooth off `ℤ³` (`kernel_periodic`, `kernel_continuousOn`, `kernel_differentiableAt`); (T2) `|K(x)| ≲ d(x)^{-2}`, `|DK(x)| ≲ d(x)^{-3}` (`kernel_bounds`);
(T3) `K` Borel; (T4) the near integral over the cell (`integral_dper_rpow_near`). They are all consequences of the fields `g_smooth, g_periodic, g_singular, K_eq` of `Interaction` (`g_laplacian`, `g_mean` are not used).
Proofs.
* `kernel_differentiableAt`/`continuousOn`: `K_eq : K = -gradient g` off `periods` and `g_smooth : ContDiffOn ℝ ⊤ g periodsᶜ` on the open set `periodsᶜ` (`geom.periods` closed: `{0}` or the lattice `= ⋃ closed`, use
  `isClosed_discrete`-type lemma for `ℤ³`, or `IsClosed` of the preimage of `ℤ` under coordinates); `gradient` of a `C^∞` function is `C^∞` (`ContDiffOn.fderiv_of_isOpen`, `InnerProductSpace.toDual_symm`).
* `kernel_measurable`: `K` is continuous on the open set `periodsᶜ` (Borel) and `periods` is countable (`{0}` or `ℤ³`, `Set.Countable`), so `K` is Borel: `measurable_of_measurable_on_compl_singleton`
  (or `Measurable.piecewise` for `periods`, measurable and the restriction to it is measurable because `periods` is countable, `measurable_of_countable`).
* `kernel_periodic`: `g_periodic` gives `g(· + y) = g` so `gradient g (x+y) = gradient g x` (`gradient_comp_add_right`-style via `fderiv_comp_add_right`), for `x ∉ lattice` (then `x + y ∉ lattice`).
* `kernel_bounds` whole space: `K = coulombKernel (εc)` off `0` (`g_whole`, `K_eq`, the gradient of `x ↦ ‖x‖⁻¹` is `-x/‖x‖³`, use `hasStrictFDerivAt_norm_sq`, `HasStrictFDerivAt.inv` or `Real.rpow` chain rules);
  `‖K x‖ = |εc| ‖x‖^{-2}` is `norm_coulombKernel_eq` (Part A). For `DK`: `K` is homogeneous of degree `-2` so `DK(λx) = λ^{-3} DK(x)`; `DK` is continuous on the unit sphere (compact), hence bounded there:
  `‖DK(x)‖ ≤ C‖x‖^{-3}`. Torus: let `r₀ > 0`, `h` be as in `g_singular` (take `r₀ ≤ 1/4`). On `B(0,r₀)∖{0}`: `g = εc/|x| + h`, so `K = coulombKernel(εc) - ∇h`, and `∇h`, `D²h` are bounded on `B(0,r₀/2)` (`ContDiffOn` on the open ball,
  restrict to the closed ball of radius `r₀/2`, compact). On `F = {x : d(x) ≥ r₀/2}` `K` and `DK` are continuous and periodic, and `F ∩ [0,1]³` is compact, so they are bounded on `F`. For `d(x) < r₀/2` use the nearest lattice point `n`
  (exists: `Metric.infDist` attained on the closed discrete set; `Metric.exists_mem_closure_infDist_eq_dist` or by coordinates `n_i = round x_i`) and periodicity `K(x) = K(x - n)`, `|x - n| = d(x)`. The bound `d^{-2}` for `d ≥ r₀/2` follows from boundedness (`d ≤ √3/2`).
* `integral_dper_rpow_near`: whole space: `dper G z = ‖z‖`, translate the ball (`integral_sub_left_eq_self`, `Measure.IsAddLeftInvariant`) and use `integral_rpow_norm_ball` (Part A, `LocalIntegrability.lean:51`, `s < 3`).
  Torus: the integrand `F(x-y)` with `F = (dper ·)^{-s}1_{dper < r}` is `ℤ³`-periodic and `y ↦ x - y` maps the cell to a fundamental domain; `∫_cell F(x - y) dy = ∫_{[-1/2,1/2)³} F` (`IsAddFundamentalDomain.setLIntegral_eq`, confirmed name `MeasureTheory.IsAddFundamentalDomain.setLIntegral_eq`), and on `[-1/2,1/2)³`, `dper = ‖·‖`, `{‖·‖ < r} ⊆` it as `r ≤ 1/2`.
Dependencies: Part A `norm_coulombKernel_eq`, `integral_rpow_norm_ball`, `integrableOn_coulombKernel_ball`. Size 450 lines; independent of everything else.

### Group G. The Gaussian kernel and the shear operators (~1100 lines)
```lean
/-- The Japanese bracket `⟨v⟩ = (1 + |v|²)^{1/2}`. -/
noncomputable def jb (v : Pos) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

```
```lean
/-- **Minkowski's integral inequality** for `ℝ≥0∞`-valued functions (not in Mathlib; Mathlib has only the
finite-sum form `lintegral_Lp_add_le`). Proof by Hölder duality or by Riemann/simple-function
approximation in `β` with `lintegral_Lp_add_le` and monotone convergence. -/
theorem minkowski_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [SFinite μ] [SFinite ν] {F : β → α → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ a, (∫⁻ b, F b a ∂ν) ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ b, (∫⁻ a, F b a ^ p ∂μ) ^ (1 / p) ∂ν := by
  sorry
```
```lean
/-- The Gaussian density of `(a, b) = (√(2σ)∫_0^τ B_s ds, √(2σ) B_τ)` on `ℝ³ × ℝ³`, written as
`b ~ N(0, 2στ)` and `a - τ b/2 ~ N(0, στ³/6)` independent. -/
noncomputable def gam (σ τ : ℝ) (q : Pos × Pos) : ℝ :=
  (2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(3 * ‖q.1 - (τ / 2) • q.2‖ ^ 2 / (σ * τ ^ 3))) *
    ((4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖q.2‖ ^ 2 / (4 * σ * τ))))

```
```lean
/-- `(τ ∇_a + ∇_b) Γ_τ`: the kernel of `S_τ ∇_v·` (vector valued). -/
noncomputable def gamD (σ τ : ℝ) (q : Pos × Pos) : Pos :=
  -(gam σ τ q) • ((3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * σ * τ)) • q.2)

```
```lean
/-- `∇_a Γ_τ`: the kernel of `∇_x S_τ`. -/
noncomputable def gamX (σ τ : ℝ) (q : Pos × Pos) : Pos :=
  -(gam σ τ q) • ((6 / (σ * τ ^ 3)) • (q.1 - (τ / 2) • q.2))

```
```lean
/-- The point `z` with `(x' - x - τ v, v' - v) = (a, b)` for the end point `z' = (x', v')`:
`z = (x' - a - τ (v' - b), v' - b)`. -/
def shearPt (τ : ℝ) (q : Pos × Pos) (z' : Phase) : Phase :=
  (z'.1 - q.1 - τ • (z'.2 - q.2), z'.2 - q.2)

```
```lean
/-- `(T_κ^τ h)(z') = ∫ κ(a,b) h(shearPt τ (a,b) z') d(a,b)`; `S_τ = T_Γ` for `τ > 0` (and `S_0 = id`). -/
noncomputable def shearOp (τ : ℝ) (κ : Pos × Pos → ℝ) (h : Phase → ℝ) (z' : Phase) : ℝ :=
  ∫ q, κ q * h (shearPt τ q z')

```
```lean
/-- Vector version: `∫ ⟨κ(a,b), g(shearPt …)⟩`. With `κ = gamD`, this is `S_τ(∇_v · g)`. -/
noncomputable def shearOpD (τ : ℝ) (κ : Pos × Pos → Pos) (g : Phase → Pos) (z' : Phase) : ℝ :=
  ∫ q, inner ℝ (κ q) (g (shearPt τ q z'))

```
```lean
/-- The free kinetic semigroup `S_t`. -/
noncomputable def Sfree (σ τ : ℝ) (h : Phase → ℝ) : Phase → ℝ :=
  if 0 < τ then shearOp τ (gam σ τ) h else h

```
```lean
/-- `S_τ ∇_v · g` for a vector field `g`. -/
noncomputable def SdivV (σ τ : ℝ) (g : Phase → Pos) : Phase → ℝ := shearOpD τ (gamD σ τ) g

```
```lean
/-- The dual (backward) free semigroup on test functions:
`P_τ φ (z) = ∫ Γ_τ(a,b) φ(x + τ v + a, v + b) d(a,b)`. -/
noncomputable def Pfree (σ τ : ℝ) (φ : Phase → ℝ) (z : Phase) : ℝ :=
  if 0 < τ then ∫ q, gam σ τ q * φ (z.1 + τ • z.2 + q.1, z.2 + q.2) else φ z

```
**G0** (`minkowski_integral`, 100 lines, independent). Mathlib has only the finite-sum form (`lintegral_Lp_add_le`, confirmed). Proof: for `p = 1` Tonelli; for `p > 1` Hölder duality: let `I(a) = ∫⁻ F(b,a) dν(b)`, then
`∫⁻ I^p dμ = ∫⁻ I^{p-1} I dμ = ∫⁻_b ∫⁻_a F(b,a) I(a)^{p-1} dμ dν ≤ ∫⁻_b (∫⁻_a F^p)^{1/p} (∫⁻ I^p)^{1-1/p} dν` (`ENNReal.lintegral_mul_le_Lp_mul_Lq`, confirmed name) and divide (care when `∫⁻ I^p ∈ {0,⊤}`:
truncate `F ∧ n 1_{A_n}` with `A_n` of finite measure and pass to the limit by monotone convergence).

**G1** (`gam_nonneg`, `gam_integral`, ~120 lines)
```lean
theorem gam_nonneg (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (q : Pos × Pos) : 0 ≤ gam σ τ q := by
  sorry
```
```lean
theorem gam_integral (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) : ∫ q, gam σ τ q = 1 := by sorry
```
Proof. `gam σ τ (a,b) = g₁(a - τb/2) g₂(b)` with `g₁` the density of `N(0, στ³/6 I₃)`, `g₂` that of `N(0, 2στ I₃)`: `3‖u‖²/(στ³) = ‖u‖²/(2·στ³/6)`, `‖b‖²/(4στ) = ‖b‖²/(2·2στ)` and the constants are `(2π s)^{-3/2}`, `s = στ³/6, 2στ`. The change of variables `(a,b) ↦ (a - τb/2, b)` has Jacobian `1`
(`measurePreserving_add_prod`-type shear, or `MeasurePreserving.skew_product`, `MeasureTheory.measurePreserving_add_right`, confirmed). Each factor integrates to one by `integral_gaussian` coordinatewise (`Real.exp`, `integral_gaussian`, confirmed) via the product measure on `Fin 3 → ℝ`
(`integral_fin_nat_prod_eq_prod`, `EuclideanSpace` volume as a product: `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `volume_preserving_piFinTwo`).

**G2** (`gam_moments`, ~150 lines; the conclusion contains the integrability of the integrand, so that the Bochner integral is genuine, and `0 ≤ C`)
```lean
/-- Scaled Gaussian moments: for `u = (a - τb/2)/τ^{3/2}`, `w = b/τ^{1/2}`, any `m, n`:
`∫ |u|^m |w|^n Γ_τ ≤ C_{m,n}` (`Γ_τ(a,b) d(a,b) = γ(u,w) d(u,w)` with `γ` fixed). Also with the
weight `⟨b⟩⁴` for `τ ≤ 1`. -/
theorem gam_moments (σ : ℝ) (hσ : 0 < σ) (m n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
    Integrable (fun q : Pos × Pos => (‖q.1 - (τ / 2) • q.2‖ / τ ^ (3 / 2 : ℝ)) ^ m
        * (‖q.2‖ / τ ^ (1 / 2 : ℝ)) ^ n * jb q.2 ^ 4 * gam σ τ q) ∧
    ∫ q, (‖q.1 - (τ / 2) • q.2‖ / τ ^ (3 / 2 : ℝ)) ^ m * (‖q.2‖ / τ ^ (1 / 2 : ℝ)) ^ n
        * jb q.2 ^ 4 * gam σ τ q ≤ C := by sorry
```
Proof. Substitute `a = τ^{3/2}u + τ b/2`, `b = τ^{1/2} w` (Jacobian `τ^{3}·τ^{3/2}`... per coordinate `τ^{3/2}τ^{1/2}`, total `τ^6`; the density becomes `γ(u,w) = g_{1/6}(u) g_{2}(w)·` with `σ`-dependent variances `σ/6, 2σ`) and use `jb(b)⁴ = (1 + τ|w|²)² ≤ 2(1 + |w|⁴)` for `τ ≤ 1`.
All moments of a Gaussian are finite: `IsGaussian.memLp_id` (confirmed) or `integral_rpow_...`/`integral_mul_cexp_neg_mul_sq`; for `‖·‖` of a vector use `‖w‖^n ≤ 3^{n} ∑_i |w_i|^n` and the product structure. Dependency: G1 (scaling lemma).

**G3** (`shearPt_measurePreserving`, `lintegral_shear_domain`, ~120 lines)
```lean
/-- The shear map `z' ↦ shearPt τ q z'` preserves Lebesgue measure on `Phase`. -/
theorem shearPt_measurePreserving (τ : ℝ) (q : Pos × Pos) :
    MeasurePreserving (shearPt τ q) volume volume := by sorry
```
```lean
/-- ... and preserves integrals over the domain `Ω` of functions periodic in `x` (on the torus
the shear commutes with the lattice translations, tiling argument). -/
theorem lintegral_shear_domain (G : Geometry) (τ : ℝ) (q : Pos × Pos) {F : Phase → ℝ≥0∞}
    (hF : Measurable F) (hper : ∀ y ∈ G.periods, ∀ z : Phase, F (z.1 + y, z.2) = F z) :
    ∫⁻ z in G.domain, F (shearPt τ q z) = ∫⁻ z in G.domain, F z := by sorry
```
Proof. `z' ↦ (x' - a - τ(v' - b), v' - b)` is a composition of the translation `v' ↦ v' - b`, the translation `x' ↦ x' - a + τ b` and the linear shear `(x',v') ↦ (x' - τv', v')` of determinant `1`
(`MeasureTheory.Measure.addHaar_preimage_linearMap`, confirmed, or `MeasurePreserving.skew_product`, confirmed); `measurePreserving_add_right` (confirmed) for translations. Domain version: whole space trivial (`G.domain = univ`).
Torus: `Ω = cell × ℝ³` and `T = shearPt τ q` satisfies `T(x + y, v) = T(x, v) + (y, 0)`, so `F∘T` is again `ℤ³`-periodic; `∫⁻_{cell×ℝ³} F∘T = ∫⁻_{ℝ³ × ℝ³ / ℤ³}`: use `IsAddFundamentalDomain` for the action of `ℤ³` on `Phase` (translations `(y,0)`), the fundamental domain `Ω`, and
invariance of the quotient integral `IsAddFundamentalDomain.lintegral_eq_tsum` for two fundamental domains `Ω` and `T⁻¹Ω`. Dependencies: none.

**G4** (the kernel lemma, ~200 lines; the heart of group G)
```lean
/-- **The kernel lemma.** `‖T_κ^τ h‖_B ≤ 4 (∫ |κ| ⟨b⟩⁴) ‖h‖_B` (Jensen/Hölder, `⟨u+w⟩ ≤ √2⟨u⟩⟨w⟩`). -/
theorem shearOp_normB_le (G : Geometry) (τ : ℝ) {κ : Pos × Pos → ℝ} (hκ : Measurable κ)
    (hκi : Integrable (fun q => |κ q| * jb q.2 ^ 4))
    {h : Phase → ℝ} (hh : Measurable h) (hper : ∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) :
    normB G (shearOp τ κ h) ≤ 4 * ENNReal.ofReal (∫ q, |κ q| * jb q.2 ^ 4) * normB G h := by
  sorry
```
```lean
theorem shearOpD_normB_le (G : Geometry) (τ : ℝ) {κ : Pos × Pos → Pos} (hκ : Measurable κ)
    (hκi : Integrable (fun q => ‖κ q‖ * jb q.2 ^ 4))
    {g : Phase → Pos} (hg : Measurable g)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    normB G (shearOpD τ κ g) ≤ 4 * ENNReal.ofReal (∫ q, ‖κ q‖ * jb q.2 ^ 4) * normB G g := by
  sorry
```
Proof. (a) `L¹`: `‖T_κ h‖_{L¹(Ω)} ≤ ∫|κ(q)| ∫_Ω |h(shearPt q z')| dz' dq = ∫|κ| ‖h‖_{L¹(Ω)}` (Tonelli on `ℝ≥0∞`, `lintegral_shear_domain` with `F = |h|`, `norm_integral_le_integral_norm`);
(b) `L^p`, `p = 256`: `⟨v'⟩ ≤ √2 ⟨b⟩ ⟨v' - b⟩` (`1 + |v'|² ≤ 2(1 + |b|²)(1 + |v'-b|²)`, expand), so `⟨v'⟩⁴ |T_κ h(z')| ≤ 4 ∫ |κ(q)| ⟨b⟩⁴ ⟨v'-b⟩⁴ |h(shearPt q z')| dq = 4 ∫ |κ(q)|⟨b⟩⁴ (jb⁴ |h|)(shearPt q z') dq`
(the second `v`-component of `shearPt q z'` is `v' - b`). Apply `minkowski_integral` (G0) to `F(q, z') = |κ(q)| ⟨b⟩⁴ (jb⁴|h|)(shearPt q z')` and `lintegral_shear_domain` with `F^p`: `‖⟨v⟩⁴ T_κ h‖_p ≤ 4 ∫|κ|⟨b⟩⁴ dq ‖⟨v⟩⁴ h‖_p`. (c) Add. The vector version is identical with `‖⟨κ, g⟩‖ ≤ ‖κ‖‖g‖`.
Measurability of `z' ↦ shearOp ...`: `StronglyMeasurable.integral_prod_right` (confirmed) applied to `(z',q) ↦ κ q h(shearPt q z')`. Dependencies: G0, G3.

**G5** (`S_estimates`, ~250 lines)
```lean
/-- (E1) `‖S_τ h‖_B ≲ ‖h‖_B` and (E2) `‖S_τ ∇_v·g‖_B ≲ τ^{-1/2} ‖g‖_B`, `0 < τ ≤ 1`
(paper L233-239), (E3) `‖∇_x S_τ h‖_B ≲ τ^{-3/2} ‖h‖_B`, in translation form:
`‖S_τ h(· + ξ) - S_τ h‖_B ≲ |ξ| τ^{-3/2} ‖h‖_B`. -/
theorem S_estimates (G : Geometry) (σ : ℝ) (hσ : 0 < σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
    (∀ h : Phase → ℝ, Measurable h → (∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) →
      normB G (Sfree σ τ h) ≤ ENNReal.ofReal C * normB G h) ∧
    (∀ g : Phase → Pos, Measurable g → (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (SdivV σ τ g) ≤ ENNReal.ofReal (C * τ ^ (-(1 / 2 : ℝ))) * normB G g) ∧
    (∀ (h : Phase → ℝ) (ξ : Pos), Measurable h → (∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) →
      normB G (fun z => Sfree σ τ h (z.1 + ξ, z.2) - Sfree σ τ h z)
        ≤ ENNReal.ofReal (C * ‖ξ‖ * τ ^ (-(3 / 2 : ℝ))) * normB G h) ∧
    (∀ (g : Phase → Pos) (ξ : Pos), Measurable g → (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (fun z => SdivV σ τ g (z.1 + ξ, z.2) - SdivV σ τ g z)
        ≤ ENNReal.ofReal (C * ‖ξ‖ * τ ^ (-(2 : ℝ))) * normB G g) := by sorry
```
Proof. (E1) `shearOp_normB_le` with `κ = gam`, `∫ gam jb⁴ ≤ C` for `τ ≤ 1` by `gam_moments` (`m = n = 0`). (E2) `κ = gamD` : `‖gamD‖ ≤ τ^{-1/2}(3|u|/σ + |w|/(2σ)) gam`, so `∫ ‖gamD‖ jb⁴ ≤ C τ^{-1/2}` by `gam_moments` (`m + n = 1`).
(E3) translation difference of `S_τ h`: `S_τh(z'+(ξ,0)) - S_τh(z') = ∫ [gam(a - ξ... )]`: by the change of variables `a ↦ a + ξ` (translation of the first component, absolute continuity), `S_τ h(x'+ξ, v') = ∫ gam(a - ξ, b) h(shearPt (a,b) z') d(a,b)` (shearPt shifts `x'` by `-a`),
so the difference is `T_κ h` with `κ(a,b) = gam(a - ξ, b) - gam(a, b) = -∫_0^1 ⟨ξ, gamX(a - sξ, b)⟩ ds`; `∫‖κ‖ jb⁴ ≤ ‖ξ‖ sup_s ∫‖gamX(a - sξ,b)‖ jb⁴ d(a,b)` and `∫‖gamX(a - sξ,b)‖ jb⁴ = ∫‖gamX(a,b)‖ jb⁴` (translation invariance in `a`, `jb` depends on `b` only) `≲ τ^{-3/2}` by `gam_moments`. (E4) same with `gamD` in place of `gam`: extra `τ^{-1/2}` ⇒ `τ^{-2}`;
`‖gamD(a - sξ... )‖`: the translation form is applied to `∂_a gamD` which is `gamX`-times-polynomial: `∂_a gamD = -(3/(στ²))Γ I + gamX ⊗ (...)` : bound `τ^{-2}` from `gam_moments` with `(m,n) ≤ (2,1)` (write it dimensionless, each `a`-derivative costs `τ^{-3/2}`, each `b`-factor `τ^{-1/2}`).
Dependencies: G2, G4.

**G6, correction and simpler route (orchestrator; this replaces the first paragraph of the proof below).** The composition formula in the text below is wrong. Correct:
`shearPt τ_b q₂ (shearPt τ_a q₁ z') = shearPt (τ_a+τ_b) (a₁ + a₂ + τ_a b₂, b₁ + b₂) z'`. No covariance theory is needed. With `g_s(x) = (2πs)^{-3/2} e^{-|x|²/(2s)}` on `ℝ³`, `T = τ_a+τ_b`,
`s_τ = στ³/6`, `t_τ = 2στ`, `Γ_τ(a,b) = g_{s_τ}(a - τb/2) g_{t_τ}(b)`:
1. *Convolution* `∫ g_s(x - y) g_t(y) dy = g_{s+t}(x)`, `s,t > 0` (from `integral_cexp_neg_mul_sq_norm_add` or `integral_rexp_neg_mul_sq_norm`, Mathlib `Gaussian/FourierTransform.lean`, after completing the square).
2. *Product identity* (algebra) `g_{t_{τ_a}}(B - y) g_{t_{τ_b}}(y) = g_{t_T}(B) g_{r}(y - (τ_b/T)B)`, `r = 2στ_aτ_b/T`.
3. Put `A = a₁+a₂+τ_a b₂`, `B = b₁+b₂`. Integrate over `a₂` with 1: `g_{s_{τ_a}+s_{τ_b}}((A - τ_a B/2) - (T/2) b₂)`. At `b₂ = (τ_b/T)B + y` the argument is `(A - TB/2) - (T/2) y`. Integrate over `y` with 2 and 1
   (scaled: `g_r(y)` becomes `g_{(T/2)² r}` in the variable `(T/2) y`): the variance is `σ(τ_a³+τ_b³)/6 + (T/2)² r = σT³/6 = s_T`. Result: `Γ_T(A,B)`. (Checked in exact arithmetic.)

**G7, identities (orchestrator, checked numerically).** Two different equations hold for the kernel: forward `∂_τΓ = σΔ_bΓ - b·∇_aΓ`, and backward `∂_τΓ = σ (τ∇_a+∇_b)·(τ∇_a+∇_b)Γ`.
`Pfree_backward` uses the second: `P_τφ(z) = ∫ φ(z'') Γ_τ(x''-x-τv, v''-v) dz''`; `∂_τ` of the kernel is `∂_τΓ - v·∇_aΓ`, `v·∇_x` of it is `-v·∇_aΓ`, and `Δ_v` of it is `(τ∇_a+∇_b)²Γ`.

**G6** (`Sfree_semigroup`, `Sfree_strongly_continuous`, ~250 lines)
```lean
/-- Semigroup property `S_{a+b} = S_a S_b` (composition of the two Gaussian steps). -/
theorem Sfree_semigroup (σ a b : ℝ) (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) {h : Phase → ℝ}
    (hh : Integrable h) : Sfree σ (a + b) h =ᵐ[volume] Sfree σ a (Sfree σ b h) := by sorry
```
```lean
/-- Strong continuity at `0` on `B`: `‖S_τ h - h‖_B → 0` as `τ → 0⁺`, for `h` of finite `B`-norm. -/
theorem Sfree_strongly_continuous (G : Geometry) (σ : ℝ) (hσ : 0 < σ) {h : Phase → ℝ}
    (hh : Measurable h) (hper : ∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z)
    (hfin : normB G h < ⊤) :
    Tendsto (fun τ : ℝ => normB G (fun z => Sfree σ τ h z - h z)) (𝓝[>] 0) (𝓝 0) := by sorry
```
Proof of the semigroup law. By Fubini `S_a(S_b h)(z') = ∫∫ Γ_a(q₁) Γ_b(q₂) h(z)` with `z = shearPt q₂ (shearPt q₁ z')`; compute `shearPt q₂ (shearPt q₁ z')`: `v = v' - b₁ - b₂`, `x = x' - a₁ - τ_a(v'-b₁) - a₂ - τ_b(v'-b₁-b₂)`, i.e. the shear point of `q = (a₁ + τ_b b₁... )`
precisely `(a, b) = (a₁ + a₂ + τ_b b₁, b₁ + b₂)` for the time `a + b`. The pushforward of `Γ_a ⊗ Γ_b` under `((a₁,b₁),(a₂,b₂)) ↦ (a₁ + a₂ + τ_b b₁, b₁ + b₂)` is `Γ_{a+b}`: both are centred Gaussians on `ℝ³×ℝ³` with the same covariance
(`b`: `2σ(τ_a+τ_b)`; `a`-`b` cross: `σ(τ_a+τ_b)²`; `a`: `2σ(τ_a+τ_b)³/3`), and a centred Gaussian is determined by its covariance; or directly: convolve the explicit densities (completing squares in `b₁`, 60 lines of algebra; verify with `ring`/`field_simp`).
For `Γ_{a+b}` Gaussian-ness: `IsGaussian` and `charFun` uniqueness (`ProbabilityTheory.IsGaussian.ext`-type lemma: check name `IsGaussian.ext_of_charFun`? not confirmed; fallback is the direct convolution).
Strong continuity: first for `h ∈ C_c`: `Γ_τ` concentrates (`∫ Γ_τ ‖q‖... → 0` by `gam_moments`) and `h(shearPt q z') → h(z')` uniformly, supports in a fixed compact (`‖q‖ ≤ 1` on a set of `Γ_τ`-measure `→ 1`); both norms (`L¹` and weighted `L^p`) converge since `h` is bounded with compact support and `shearPt` moves the support by a bounded amount.
General `h` of finite `B`-norm: approximate by `C_c` functions in `B` (truncate with `1_{|z|<R}` by dominated convergence, then mollify in both norms, `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` (confirmed, for `L^p`; the `L¹` norm of a compactly supported function is controlled by the `L^p` norm by Hölder, so approximation in `L^p_w` of a compactly supported truncation suffices)) and `‖S_τ h - h‖_B ≤ ‖S_τ(h - h_ε)‖_B + ‖S_τh_ε - h_ε‖_B + ‖h_ε - h‖_B ≤ (C+1)‖h-h_ε‖_B + o(1)` by (E1). On the torus the same with periodic functions on `Ω`.
Dependencies: G1, G2, G4, G5.

**G7** (`Pfree_gradv_bound`, `Pfree_backward`, ~250 lines)
```lean
/-- The dual semigroup: `P_τ φ` is bounded by `‖φ‖_∞`, smooth for `τ > 0`, and
`|∇_v P_τ φ| ≤ C τ^{-1/2} ‖φ‖_∞` (kernel `gamD`); `∫ P_τ φ dμ = ∫ φ d(S_τ μ)`. -/
theorem Pfree_gradv_bound (σ : ℝ) (hσ : 0 < σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
    ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z : Phase, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g : Pos, HasGradientAt (fun v => Pfree σ τ φ (z.1, v)) g z.2 ∧
        ‖g‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0 := by sorry
```
```lean
/-- The backward equation: for `φ` of class `IsPhaseTest` the function `(τ, z) ↦ P_τ φ(z)` is `C¹` in `τ`
on `[0, ∞)`, `C²` in `z`, and `∂_τ P_τ φ = v·∇_x P_τ φ + σ Δ_v P_τ φ`, with
`P_τ φ → φ` and the same bounds for the derivatives, uniformly in `τ ∈ [0,1]`, and Gaussian decay in `v`:
`|D^α P_τ φ (x, v)| ≤ C_{α,φ} e^{-c|v|²}` for `|α| ≤ 2`. -/
theorem Pfree_backward (I : Interaction) {φ : Phase → ℝ} (hφ : IsPhaseTest I.geom φ) :
    (∀ τ > 0, ∀ z : Phase, HasDerivAt (fun s => Pfree I.σ s φ z)
      (pdeOp I (fun _ => 0) (Pfree I.σ τ φ) z) τ) ∧
    (∃ C c : ℝ, 0 < c ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z : Phase, |Pfree I.σ τ φ z| ≤ C * Real.exp (-c * ‖z.2‖ ^ 2)) := by
  sorry
```
Proof of the gradient bound: `P_τ φ(z) = ∫ φ(z'') Γ_τ(x'' - x - τv, v'' - v) dz''` (translation of the variables `x'' = x + τ v + a`, `v'' = v + b`), differentiate under the integral in `v`: the `v`-derivative of `Γ_τ(x''-x-τv, v''-v)` is `-(τ∂_a + ∂_b)Γ_τ = gamD` evaluated at the same point;
so `∇_v P_τ φ(z) = -∫ φ(z'') ((τ∂_a + ∂_b)Γ_τ)(x''-x-τv, v''-v) dz''`, and `(τ∂_a+∂_b)Γ = gamD` as defined. (The sign is irrelevant for the bound; it is fixed once and for all by the identity `S_τ(∇_v·g) = ∫⟨gamD, g(shearPt)⟩`, `⟨g, ∇_vP_τφ⟩`-duality: `∫ S_τ(∇_v·g) φ = -∫ g·∇_v P_τ φ`, to be checked by the writer of M2 Step 1 with a direct computation.)
Differentiation under the integral: `hasFDerivAt_integral_of_dominated_of_fderiv_le` (confirmed), domination `‖φ‖_∞ sup_{|ε|<δ} ‖gamD‖`... use the Gaussian bound `‖gamD(q + (small))‖ ≤ C_τ e^{-c|q|²}`. Bound: `‖gamD‖_{L¹} ≲ τ^{-1/2}` (G5).
Backward equation: `u(τ,z) = E φ(x + τ v + (τ/2) b + c, v + b)` with `b = √(2στ) ξ`, `c = √(στ³/6) ζ` (`ξ, ζ` standard Gaussians), differentiate in `τ` under the expectation (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`, confirmed), then Gaussian integration by parts `E[ξ g(ξ)] = E[g'(ξ)]` (in one dimension: `integral_mul_gaussianPDFReal`-type lemma; derive from `HasDerivAt` of the Gaussian density and `integral_deriv_eq_zero`/`integral_mul_deriv_eq_deriv_mul`, confirm names) reduces `∂_τ u` to `v·∇_x u + σΔ_v u`.
This computation is the most error-prone algebra of the group: first verify with a computer algebra check that `∂_τ Γ_τ(a,b) = σ Δ_b Γ + ...` for the kernel in the `(a,b)` variables; an alternative proof is the semigroup law + the generator identity `d/dτ|_{0} P_τ φ = L φ` (from the Taylor expansion of `φ` in the three Gaussian moments: `E b = 0, E b b^T = 2στ, E (a) = 0`, `E a ⊗ b = στ²`, which give `τ(v·∇_xφ + σΔ_vφ) + o(τ)`).
Gaussian decay: `|P_τφ(z)| ≤ ‖φ‖_∞ P(|v + b| ≤ R) ≤ C e^{-c|v|²}` uniformly in `τ ≤ 1` (`φ(x,v) = 0` for `|v| > R`), likewise for the derivatives (they are `P_τ` of derivatives of `φ`, which are again `IsPhaseTest`-type functions; `∇_x P_τφ = P_τ ∇_xφ`, `∇_v P_τ φ = P_τ(∇_vφ) + τ P_τ ∇_xφ`).
Dependencies: G1, G2, G5.

### Group N. Norms and the field `K ∗ ρ` (~600 lines)
```lean
/-- `‖h‖_B = ‖h‖_1 + ‖⟨v⟩⁴ h‖_p`, `p = 256`, over the phase-space domain `Ω` (paper L225-228).
Valued in `[0,∞]`, so that no integrability hypothesis is needed to state bounds. Works for
functions with values in any normed space (scalars, or vectors for `h E`). -/
noncomputable def normB {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Geometry)
    (h : Phase → F) : ℝ≥0∞ :=
  eLpNorm h 1 (volume.restrict G.domain) +
    eLpNorm (fun z => jb z.2 ^ 4 • h z) 256 (volume.restrict G.domain)

```
```lean
/-- `∫ K(x - y) ρ(y) dy` over the cell, for a density `ρ` on position space (periodic on the
torus, only its values on the cell matter). -/
noncomputable def kconv (I : Interaction) (ρ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y in I.geom.cell, ρ y • I.K (x - y)

```
```lean
/-- Spatial density of `h : Phase → ℝ`: `ρ_h(y) = ∫ h(y, v) dv`. -/
noncomputable def rhoOf (h : Phase → ℝ) (y : Pos) : ℝ := ∫ v, h (y, v)

```
```lean
/-- Periodic extension of a function carried by `Ω` (on the torus `f_in` is a function on the cell; the
operators `S_τ` act on periodic functions, so every `B`-statement is applied to `perExt G f_in`; on `ℝ³` this is `f_in`). -/
noncomputable def perExt (G : Geometry) (f : Phase → ℝ) (z : Phase) : ℝ := f (G.wrap z.1, z.2)

```
```lean
/-- The field generated by a time-dependent phase-space density. -/
noncomputable def fieldOf (I : Interaction) (h : ℝ → Phase → ℝ) : ℝ → Pos → Pos :=
  fun t x => kconv I (rhoOf (h t)) x

```
**N1** (`rho_bounds`, 80 lines; `C` depends on `G` only and is quantified before `h`).
```lean
theorem rho_bounds (G : Geometry) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : Phase → ℝ}, Measurable h →
    (∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) →
    eLpNorm (rhoOf h) 1 (volume.restrict G.cell) + eLpNorm (rhoOf h) 256 (volume.restrict G.cell)
      ≤ ENNReal.ofReal C * normB G h := by sorry
```
Proof. `‖ρ‖_1 ≤ ‖h‖_1` (Tonelli); `|ρ(y)| ≤ ‖⟨v⟩⁻⁴‖_{L^{p'}}‖⟨v⟩⁴h(y,·)‖_{L^p}` (Hölder, `ENNReal.lintegral_mul_le_Lp_mul_Lq`) with `‖⟨v⟩⁻⁴‖_{p'}^{p'} = ∫⟨v⟩^{-4p'} dv < ∞` since `4p' > 3` (`integrable_rpow_neg_one_add_norm_sq`, confirmed in `Mathlib.Analysis.SpecialFunctions.JapaneseBracket`: `∫ (1+‖x‖²)^{-r/2} < ∞` iff `r > dim`; here `r = 4p' > 3`);
then `∫|ρ|^p dy ≤ C^p ∫∫ |⟨v⟩⁴h|^p dv dy` (Jensen/Hölder inside the `y`-slice and Tonelli).

**N2** (`kconv_bound`, `kconv_near_bound`, 150 lines).
```lean
/-- Hölder splitting at `r = 1/2` (explicit `L^{p'}(B_r)` norm via `integral_dper_rpow_near`, `s = 2p'`):
`‖K ∗ ρ‖_∞ ≤ C (‖ρ‖_1 + ‖ρ‖_p)`, and the integrand is integrable. -/
theorem kconv_bound (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : Pos → ℝ), Measurable ρ →
    eLpNorm ρ 1 (volume.restrict I.geom.cell) < ⊤ → eLpNorm ρ 256 (volume.restrict I.geom.cell) < ⊤ →
    ∀ x, Integrable (fun y => ρ y • I.K (x - y)) (volume.restrict I.geom.cell) ∧
      ‖kconv I ρ x‖ ≤ C * (eLpNorm ρ 1 (volume.restrict I.geom.cell)
        + eLpNorm ρ 256 (volume.restrict I.geom.cell)).toReal := by sorry
```
```lean
/-- The near part, with explicit radius (used for `‖K_D ∗ ρ_t - E_t‖_∞ ≲ D^{d_0-2}`, paper L821, `d_0 = 3/p'`):
`|∫_{d(x-y)<r} ρ(y) K(x-y) dy| ≤ C r^{1-3/p} ‖ρ‖_p`, `0 < r ≤ 1/2`. -/
theorem kconv_near_bound (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : Pos → ℝ), Measurable ρ → ∀ x : Pos,
    ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ‖∫ y in I.geom.cell, (if dper I.geom (x - y) < r then ρ y • I.K (x - y) else 0)‖
        ≤ C * r ^ (1 - 3 / (256 : ℝ)) * (eLpNorm ρ 256 (volume.restrict I.geom.cell)).toReal := by sorry
```
Proof. Split `K = K 1_{d<r} + K 1_{d≥r}`. Near: Hölder in `y` over the cell, `∫_{cell} |K(x-y)|^{p'} 1_{d<r}` `≤ C ∫ d^{-2p'}1_{d<r} = C 4π r^{3-2p'}/(3-2p')` by `kernel_bounds` and `integral_dper_rpow_near` (`s = 2p' = 512/255 < 3`), then the `p'`-th root: `r^{(3-2p')/p'} = r^{3/p' - 2} = r^{1 - 3/p}`;
far: `|K| ≤ C r^{-2}` on `d ≥ r` and `∫_{cell}|ρ| = ‖ρ‖_1`. Integrability of the integrand follows from the same domination. `r = 1/2` gives `kconv_bound`. Part A has the `L^∞`-version only (`norm_kernelConv_le` : `|ω|(4π r R + r^{-2}‖ρ‖_1)`, whole space, `ρ` bounded), whose proof is the template (`aux_pointwise`);
the new ingredient is Hölder instead of `|ρ| ≤ R`. Dependencies: K.

**N3** (`kconv_continuous`, 120 lines).
```lean
/-- `K ∗ ρ` is continuous for `ρ ∈ L¹ ∩ L^p` (near part uniformly small by Hölder, far part by dominated
convergence); on the torus `K ∗ ρ` is also periodic. -/
theorem kconv_continuous (I : Interaction) {ρ : Pos → ℝ} (hρ : Measurable ρ)
    (h1 : eLpNorm ρ 1 (volume.restrict I.geom.cell) < ⊤)
    (hp : eLpNorm ρ 256 (volume.restrict I.geom.cell) < ⊤) : Continuous (kconv I ρ) := by sorry
```
Proof. Fix `x₀`, `ε`; by `kconv_near_bound`, choose `r` with `C r^{1-3/p}‖ρ‖_p < ε`, uniformly in `x`. The far part `x ↦ ∫_{cell} ρ(y) K(x-y)1_{d(x-y) ≥ r}` is continuous: the integrand is continuous in `x` for every `y` outside the null set `{y : d(x₀ - y) = r}` (`kernel_continuousOn` and the indicator of a set whose boundary is null), bounded by `C r^{-2}|ρ(y)|` integrable
(`continuous_of_dominated`, confirmed; `tendsto_integral_of_dominated_convergence`, confirmed). Dependencies: K, N2.

**N4** (`data_normB_le`, 80 lines), `canonicalField_eq` (60 lines) and `fieldOf_periodic` (40 lines).
```lean
/-- `fieldOf` is periodic in `x` (the cell integral of the periodic kernel; `K` is periodic off the null set
`periods`). -/
theorem fieldOf_periodic (I : Interaction) (h : ℝ → Phase → ℝ) (t : ℝ) :
    ∀ y ∈ I.geom.periods, ∀ x : Pos, fieldOf I h t (x + y) = fieldOf I h t x := by sorry
```
`fieldOf_periodic`: `K` is periodic off `periods` (`kernel_periodic`), and `∫_{cell} ρ(y)K(x + y' - y)dy = ∫_{cell + y'}ρ(y - y')K(x - y)dy` with `ρ` periodic (`ρ_h` is, as `h` is), `cell` and `cell + y'` both fundamental domains (tiling as in `lintegral_shear_domain`). On `ℝ³`, `periods = {0}` and there is nothing to prove.
This periodicity is essential on the torus: `E` must be periodic for `h E` to be periodic (so that `S_τ` acts on it, group G) and for `onePath_marginals_weak` (the path is unwrapped, the marginal wrapped).
```lean
/-- The size of the initial datum in `B` depends only on the data parameters. -/
theorem data_normB_le (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) : ∃ B0 : ℝ, 0 ≤ B0 ∧
    ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn → normB I.geom (perExt I.geom fIn) ≤ ENNReal.ofReal B0 := by
  sorry
```
```lean
/-- The canonical field of a measure family with density `h_t ≥ 0` on `Ω` is `fieldOf`. -/
theorem canonicalField_eq (I : Interaction) (h : ℝ → Phase → ℝ) (f : ℝ → Measure Phase) (t : ℝ)
    (hf : f t = (volume.restrict I.geom.domain).withDensity (fun z => ENNReal.ofReal (h t z)))
    (hnn : ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h t z) (hm : Measurable (h t)) (x : Pos) :
    canonicalField I f t x = fieldOf I h t x := by sorry
```
Proof of `canonicalField_eq`: `marginalX (withDensity ρ-part) = (volume.restrict cell).withDensity (ofReal ∘ rhoOf h_t)` (`Measure.map_apply`, Tonelli in `v`), then `integral_withDensity_eq_integral_toReal_smul` (confirmed, root namespace, `Integral/Bochner/ContinuousLinearMap.lean:322`).

### Group D. Duhamel in `C([0,T],B)` (~1000 lines; needs G, N)
**D0** (`weighted_gronwall`, 100 lines, independent; used in D3, D4, D5, M2, R1; first item of group D)
```lean
/-- **Weighted singular Gronwall** (used in D3, D4, D5, M2, R1): `u` measurable, bounded by a finite constant on `[0,T]`,
`u(t) ≤ A + B ∫_{(0,t)} (t-s)^{-1/2} u(s) ds` on `[0,T]`, `T ≤ 1` ⇒ `u ≤ C(B) A` (`A = 0` gives `u = 0`).
Proof: with `u_λ = sup_t e^{-λ t} u(t) < ∞` and `∫_0^t (t-s)^{-1/2} e^{λ s} ds ≤ e^{λ t} √(π/λ)`, choose `λ` with
`B √(π/λ) ≤ 1/2`: `u_λ ≤ A + u_λ/2`. -/
theorem weighted_gronwall (B : ℝ≥0) : ∃ C : ℝ≥0, ∀ T ∈ Ioc (0 : ℝ) 1, ∀ (u : ℝ → ℝ≥0∞) (A : ℝ≥0∞),
    Measurable u → (∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, u t ≤ K) →
    (∀ t ∈ Icc (0 : ℝ) T, u t ≤ A + B * ∫⁻ s in Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * u s) →
    ∀ t ∈ Icc (0 : ℝ) T, u t ≤ C * A := by sorry
```
Proof. `λ > 0` to be fixed. `u_λ := sup_{t ≤ T} e^{-λt}u(t) ≤ K < ∞`; multiply the hypothesis by `e^{-λt}`: `e^{-λt}u(t) ≤ A + B ∫_0^t (t-s)^{-1/2}e^{-λ(t-s)} e^{-λ s}u(s) ds ≤ A + B u_λ ∫_0^∞ r^{-1/2}e^{-λ r}dr = A + B u_λ √(π/λ)` (`Real.integral_rpow_mul_exp_neg_mul_Ioi`-type lemma or `Real.Gamma_one_half_eq`: `∫_0^∞ r^{-1/2}e^{-λr} dr = Γ(1/2)λ^{-1/2}`; names to be confirmed by the writer). Take `λ = (2B√π)²`: `u_λ ≤ A + u_λ/2`, so `u_λ ≤ 2A` (`u_λ` finite; trivial if `A = ⊤`), `u(t) ≤ 2e^{λ}A` for `t ≤ T ≤ 1`: `C = 2e^{λ}`. Measurability of `u` only makes the integral meaningful.
```lean
/-- The Duhamel map for a bounded Borel field `E` (paper L240): `S_t f_in - ∫_0^t S_{t-s} ∇_v·(E_s h_s) ds`. -/
noncomputable def duhamel (σ : ℝ) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos) (h : ℝ → Phase → ℝ)
    (t : ℝ) (z : Phase) : ℝ :=
  Sfree σ t fIn z - ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h s w • E s w.1) z

```
```lean
/-- A solution in `C([0,T], B)`: jointly measurable, periodic, bounded in `B`, norm-continuous
(including at `t = 0`). -/
structure BSolution (G : Geometry) (T : ℝ) (h : ℝ → Phase → ℝ) (Bd : ℝ) : Prop where
  meas : Measurable fun p : ℝ × Phase => h p.1 p.2
  periodic : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z
  bound : ∀ t ∈ Icc (0 : ℝ) T, normB G (h t) ≤ ENNReal.ofReal Bd
  cont : ∀ t₀ ∈ Icc (0 : ℝ) T,
    Tendsto (fun t => normB G (fun z => h t z - h t₀ z)) (𝓝[Icc (0 : ℝ) T] t₀) (𝓝 0)
```
**D1** (`duhamel_estimate`, ~250 lines)
```lean
/-- The Duhamel map is controlled by the singular Volterra kernel `(t-s)^{-1/2}`:
`‖∫_0^t S_{t-s}∇_v·(E_s g_s) ds‖_B ≤ C M ∫_0^t (t-s)^{-1/2} ‖g_s‖_B ds`, and is again measurable, periodic and
norm-continuous in `t` (continuity of the Volterra term uses `Sfree_semigroup`, `Sfree_strongly_continuous`
and dominated convergence). -/
theorem duhamel_estimate (G : Geometry) (σ : ℝ) (hσ : 0 < σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ), T ∈ Ioc (0 : ℝ) 1 →
    ∀ (E : ℝ → Pos → Pos) (M : ℝ), Measurable (fun p : ℝ × Pos => E p.1 p.2) →
      (∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ M) →
    ∀ (g : ℝ → Phase → ℝ) (Bd : ℝ), BSolution G T g Bd →
    ∀ (fIn : Phase → ℝ) , Measurable fIn → (∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) →
    normB G fIn < ⊤ →
      (∀ t ∈ Icc (0 : ℝ) T, normB G (fun z => duhamel σ fIn E g t z - Sfree σ t fIn z)
        ≤ ENNReal.ofReal (C * M) * ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))
            * normB G (g s)) := by sorry
```
Proof. Fix `t`. Write the time integral as a function of `(s, q)` and apply the kernel lemma to the pair `(s, q)` with `minkowski_integral` for the `s`-integral first: `‖∫_0^t F_s ds‖_B ≤ ∫_0^t ‖F_s‖_B ds` (G0 for the weighted `L^p` part, Tonelli for `L¹`) where `F_s = S_{t-s}∇_v·(E_s g_s)`;
`‖F_s‖_B ≤ C(t-s)^{-1/2}‖E_s g_s‖_B ≤ C M (t-s)^{-1/2} ‖g_s‖_B` (E2, and `‖E_s g_s‖_B ≤ M‖g_s‖_B` pointwise). Joint measurability of `(s,z) ↦ F_s(z)` from `StronglyMeasurable.integral_prod_right`.
The statement keeps `∫⁻` of the singular kernel against `normB (g s)` (measurable in `s` since `g` is jointly measurable: `Measurable.lintegral_prod_right'`). Dependencies: G0, G4, G5.

**D2** (continuity of the Duhamel term in `B`, `BSolution.cont` for `duhamel`; 200 lines) Let `V(t) = ∫_0^t S_{t-s} G_s ds` with `‖G_s‖` as above, `‖S_τ ∇_v· (E_s g_s)‖_B ≤ C M τ^{-1/2} ‖g_s‖_B`. For `0 ≤ t < t'`:
`V(t') - V(t) = ∫_t^{t'} S_{t'-s}G_s ds + (S_{t'-t} - I) V(t)` (semigroup law, `Sfree_semigroup`, in the `a.e.` sense and Fubini). First term `≤ C M Bd √(t'-t)`; second tends to `0` by `Sfree_strongly_continuous` applied to `V(t) ∈ B` (finite norm by D1), uniformly for `t` in the compact `[0,T]` because the family `{V(t)}` is compact in `B`
(or argue by the same decomposition with `S_{t'-t}` applied inside the integral and dominated convergence in `s` with dominating function `C M Bd (t-s)^{-1/2}`; this avoids compactness). Continuity of `t ↦ S_t f_in` in `B` for `t > 0`: `S_{t'}f = S_{t'-t} S_t f`, and at `0`: `Sfree_strongly_continuous`. Dependencies: G6, D1.

**D3** (`linear_exists_unique`, ~250 lines)
```lean
/-- **Linear theory.** For a bounded Borel field `E` (`‖E‖ ≤ M`) and `f_in ∈ B`, the linear Duhamel equation
`h = duhamel σ fIn E h` has a solution in `C([0,T],B)`, `T ≤ 1`, unique (singular Gronwall,
`Γ(1+n/2)` denominators). -/
theorem linear_exists_unique (G : Geometry) (σ : ℝ) (hσ : 0 < σ) (T : ℝ) (hT : T ∈ Ioc (0 : ℝ) 1)
    (E : ℝ → Pos → Pos) (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) (M : ℝ)
    (hM : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ M) (fIn : Phase → ℝ) (hf : Measurable fIn)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) (hfin : normB G fIn < ⊤) :
    ∃ Bd : ℝ, ∃ h : ℝ → Phase → ℝ, BSolution G T h Bd ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict G.domain), h t z = duhamel σ fIn E h t z) ∧
      ∀ (Bd' : ℝ) (h' : ℝ → Phase → ℝ), BSolution G T h' Bd' →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict G.domain), h' t z = duhamel σ fIn E h' t z) →
        ∀ t ∈ Icc (0 : ℝ) T, h' t =ᵐ[volume.restrict G.domain] h t := by sorry
```
Proof. Existence: Picard iterates `h_0 = S_t f_in`, `h_{j+1} = duhamel(h_j)`; by D1 and induction `‖h_{j+1}-h_j‖_B(t) ≤ C_*^{j+1}(CM)^{j+1} Γ(1/2)^{j+1} t^{(j+1)/2}/Γ(1+(j+1)/2) · (sup‖h_1 - h_0‖)`, using `∫_0^t (t-s)^{-1/2} s^{m/2} ds = B(1/2, 1+m/2) t^{(m+1)/2}` (Beta function, `Complex.betaIntegral`/`Real.Gamma`; or avoid the Beta function:
compare with the explicit sequence `U_{n+1}(t) = A ∫_0^t (t-s)^{-1/2} U_n(s) ds`, `U_0 ≡ 1`, and prove `U_n(t) ≤ (2A√T)^n`·`2^{-n}...`: simplest is the *exponentially weighted sup norm* `‖g‖_λ = sup_t e^{-λ t}‖g_t‖_B`: `∫_0^t (t-s)^{-1/2} e^{λ s} ds ≤ e^{λ t} ∫_0^∞ r^{-1/2}e^{-λ r} dr = e^{λ t} √(π/λ)`, so the Duhamel term is a contraction in `‖·‖_λ` once `A√(π/λ) ≤ 1/2`; no Gamma function and no smallness of `T`.)
Limit: the series `h_0 + ∑ (h_{j+1} - h_j)` converges absolutely in `B` for each `t`, uniformly in `t`; define `h` by the pointwise a.e. limit (`tendsto` of the partial sums where it exists; joint measurability from `measurableSet_exists_tendsto`/`measurable_of_tendsto_metrizable`), `normB` of the limit by Fatou (`lintegral_liminf_le`, `eLpNorm_lim_le_liminf_eLpNorm`).
This avoids constructing the Banach space `C([0,T],B)`. Continuity in `B` follows from D2 passing to the uniform limit (`BSolution.cont` is closed under uniform limits in `normB`: triangle inequality). Uniqueness: difference `δ` of two solutions satisfies `‖δ_t‖_B ≤ CM ∫(t-s)^{-1/2}‖δ_s‖_B ds` (D1), apply `weighted_gronwall` (D0) with `A = 0` (`‖δ_t‖_B ≤ Bd + Bd'` and measurable in `t`: `BSolution`), so `δ = 0`. `E` periodic is a hypothesis of `duhamel_estimate` and `linear_exists_unique`: `h_s E_s` is then periodic, so `SdivV` applies (D1) and the Duhamel term is again periodic.
Dependencies: D1, D2.

**D4** (`nonlinear_exists`, ~200 lines)
```lean
/-- **Nonlinear existence on a short time depending only on `(I, B0)`** (paper L240-248): `h ↦ duhamel`
with `E = fieldOf I h` is a contraction on the closed ball of radius `2 sup_t ‖S_t f_in‖_B` of `C([0,T0],B)`, with
Lipschitz constant `C B √T`. -/
theorem nonlinear_exists (I : Interaction) (B0 : ℝ) (hB0 : 0 ≤ B0) :
    ∃ T0 : ℝ, T0 ∈ Ioc (0 : ℝ) 1 ∧ ∃ Bd : ℝ, ∀ fIn : Phase → ℝ, Measurable fIn →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) → normB I.geom fIn ≤ ENNReal.ofReal B0 →
      ∃ h : ℝ → Phase → ℝ, BSolution I.geom T0 h Bd ∧
        ∀ t ∈ Icc (0 : ℝ) T0, ∀ᵐ z ∂(volume.restrict I.geom.domain),
          h t z = duhamel I.σ fIn (fieldOf I h) h t z := by sorry
```
Proof. For `h` in the ball `𝔅 = {h : BSolution T Bd}` with `Bd = 2C₁B0 + 1`, put `E_h = fieldOf I h` (bounded by `C_K (1 + ...) Bd` by N1, N2: `‖E_h(t,x)‖ ≤ C_N Bd`; Borel in `(t,x)` by continuity in `x` for fixed `t` (N3) and measurability in `t` (`kconv` of a jointly measurable integrand: `StronglyMeasurable.integral_prod_right`); and `‖E_h - E_{h'}‖_∞(t) ≤ C_N ‖h_t - h'_t‖_B` (linearity of `kconv`, N2).
`Φ(h) = duhamel(f_in, E_h, h)`. D1 gives `‖Φ(h)_t‖_B ≤ C₁B0 + C C_N Bd² · 2√T`, and `‖Φ(h)_t - Φ(h')_t‖_B ≤ C C_N Bd (1 + 1)·2√T sup‖h - h'‖`, since `E_h h - E_{h'}h' = (E_h - E_{h'})h + E_{h'}(h - h')` (paper's "Lipschitz constant at most `C B √T`").
Choose `T0 = min(1, 1/(16 C C_N Bd)²)` (depends only on `(I, B0)`: `C, C_N, C₁` depend on `I`). Then `Φ` maps the ball into itself and is a `1/2`-contraction in sup-`B` norm; fixed point by the iteration of D3 (Picard series with geometric rate `1/2`, Fatou, as in D3). Dependencies: D1, D2, N1, N2, N3.

**D5** (`nonlinear_unique_B`, ~120 lines)
```lean
/-- **Uniqueness in `C([0,T],B)`** (singular Gronwall, `‖K∗(ρ_h - ρ_{h'})‖_∞ ≲ ‖h - h'‖_B`): two
`B`-solutions of the nonlinear Duhamel equation (with `E = fieldOf`) coincide. -/
theorem nonlinear_unique_B (I : Interaction) (T : ℝ) (hT : T ∈ Ioc (0 : ℝ) 1) (fIn : Phase → ℝ)
    (hf : Measurable fIn) (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    (hfin : normB I.geom fIn < ⊤) {Bd Bd' : ℝ} {h h' : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) (hh' : BSolution I.geom T h' Bd')
    (e : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain), h t z = duhamel I.σ fIn (fieldOf I h) h t z)
    (e' : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain), h' t z = duhamel I.σ fIn (fieldOf I h') h' t z) :
    ∀ t ∈ Icc (0 : ℝ) T, h' t =ᵐ[volume.restrict I.geom.domain] h t := by sorry
```
Proof. Both `h, h'` are bounded by `Bd, Bd'` on `[0,T]`, `T ≤ 1`; `δ = h - h'` satisfies `‖δ_t‖_B ≤ C(C_N Bd' + C_N Bd + ...) ∫_0^t (t-s)^{-1/2}‖δ_s‖_B ds` as in D4; apply `weighted_gronwall` (D0) with `A = 0` (no smallness of `T`) to get `δ = 0`. (The paper: "uniqueness by the integral inequality".) Dependencies: D1, D3.

### Group M. Measure-valued linear theory: upgrading the weak form to the Duhamel formula (~800 lines)
```lean
/-- The weak-form fields of `IsProbSolution`, without `fieldIdentified`: a narrowly continuous probability
solution of the *linear* equation with the bounded Borel field `E`. -/
structure IsLinSol (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (f : ℝ → Measure Phase)
    (E : ℝ → Pos → Pos) : Prop where
  prob : ∀ t ∈ Icc (0 : ℝ) T, IsProbabilityMeasure (f t)
  carried : ∀ t ∈ Icc (0 : ℝ) T, f t I.geom.domainᶜ = 0
  initial : f 0 = initialMeasure fIn
  narrow : ∀ φ : Phase → ℝ, IsPhaseBCF I.geom φ → ContinuousOn (fun t => ∫ z, φ z ∂(f t)) (Icc (0 : ℝ) T)
  bdd : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ M
  periodic : ∀ t, ∀ y ∈ I.geom.periods, ∀ x : Pos, E t (x + y) = E t x
  borel : Measurable (fun p : ℝ × Pos => E p.1 p.2)
  weak : ∀ φ : Phase → ℝ, IsPhaseTest I.geom φ → ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable (fun s => ∫ z, pdeOp I (E s) φ z ∂(f s)) volume 0 t ∧
      ∫ z, φ z ∂(f t) = ∫ z, φ z ∂(initialMeasure fIn)
        + ∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (E s) φ z ∂(f s)
```
```lean
/-- A probability solution is a linear solution for the periodised field `E_t(wrap x)`: the weak form only
integrates `E_s(x)` against `f_s`, which is carried by `Ω` where `wrap x = x` on the torus (on `ℝ³`, `wrap = id`). -/
theorem IsProbSolution.toLin {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (h : IsProbSolution I T fIn f E) :
    IsLinSol I T fIn f (fun t x => E t (I.geom.wrap x)) := by sorry
```
`IsProbSolution.toLin`: the weak form integrates `E_s(x)` only against `f_s`, carried by `Ω`, where `wrap x = x`; hence the periodised field `E_s(wrap x)` (periodic, bounded, Borel since `wrap` is) has the same weak form; the other fields are verbatim. (`IsProbSolution` has no periodicity of `E`; `IsLinSol` is stated for the periodised field and the frozen statement is untouched.)
```lean
/-- `s ↦ f_s` is a kernel on `[0,T]`: `s ↦ ∫ H(s,z) df_s(z)` is measurable for every bounded Borel `H` (narrow
continuity gives `s ↦ ∫ φ df_s` continuous for bounded continuous periodic `φ`; these generate the Borel
sets of `Ω`; monotone class in `(s,z)` for products, then `H`). -/
theorem narrow_kernel (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (hf : IsLinSol I T fIn f E) {H : ℝ × Phase → ℝ} (hH : Measurable H) {C0 : ℝ}
    (hC0 : ∀ p, |H p| ≤ C0) :
    AEStronglyMeasurable (fun s => ∫ z, H (s, z) ∂(f s)) (volume.restrict (Icc (0 : ℝ) T)) := by sorry
```
**M0** (`narrow_kernel`, ~120 lines). Proof: for `H(s,z) = φ(z) 1_{(a,b]}(s)` with `φ` bounded continuous periodic, `s ↦ ∫φ df_s` is continuous on `[0,T]` (`narrow`) so the claim holds; bounded continuous periodic functions generate the Borel `σ`-algebra of `Ω` (`HasOuterApproxClosed`: indicators of closed sets are monotone limits of such functions), and the class of bounded Borel `H` for which the claim holds is closed under linear combinations and bounded monotone limits (`MeasurableSpace.induction_on_inter`, `Measurable.induction`-type monotone class on products `(a,b] × A`). Needed in M1 for the time integral and the Riemann sums to be meaningful.
**M1** (`dual_duhamel`, ~350 lines)
```lean
/-- **Dual Duhamel formula.** If `(f, E)` is a probability solution on `[0,T]`, `T ≤ 1`, then for every bounded Borel
`G` on phase space (periodic on the torus) and `t ∈ [0,T]`:
`∫ G df_t = ∫ P_t G df_in + ∫_0^t ∫ E_s(x) · ∇_v (P_{t-s} G)(z) df_s(z) ds`.
Proof: test with `ψ(s) = P_{t-s}φ` for `φ ∈ IsPhaseTest` (smooth, Gaussian decay in `v`), cut-offs removed by dominated
convergence (`Pfree_backward`), then bounded continuous `φ` and bounded Borel `G` by monotone class. -/
theorem dual_duhamel (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ}
    {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos} (hf : IsLinSol I (T.toNNReal) fIn f E)
    {G : Phase → ℝ} (hG : Measurable G) {C0 : ℝ} (hC0 : ∀ z : Phase, |G z| ≤ C0)
    (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, G (z.1 + y, z.2) = G z) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
    ∫ z, G z ∂(f t) = ∫ z, Pfree I.σ t G z ∂(initialMeasure fIn)
      + ∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
          (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s) := by sorry
```
Proof. (i) Fix `t ∈ (0,T]` and `φ` of class `IsPhaseTest`. Put `ψ(s,z) = P_{t-s}φ(z)` for `s ∈ [0,t)`, `ψ(t,·) = φ`. By `Pfree_backward` `ψ` is `C¹` in `s`, `C²` in `z`, `∂_sψ = -(v·∇_xψ + σΔ_vψ)` (`τ = t-s`), and bounded with bounded derivatives, with Gaussian decay in `v`
(`|ψ|+|∇ψ|+|D²ψ| ≤ C e^{-c|v|²}`, uniformly in `s` except `∇_v ψ`, `D²_v ψ` near `s = t` where they are bounded by those of `φ`: smoothness of `φ` makes `D^αP_τφ = P_τ(D^α φ)`-type formulas uniform up to `τ = 0`).
(ii) The weak form of `IsProbSolution` is for `φ` independent of `s`; to use the time-dependent `ψ`, apply it on the partition `0 = s_0 < … < s_n = t` of `[0,t]` to `φ_k = ψ(s_k,·)` (a legitimate test function after cut-off: the weak form holds for every `IsPhaseTest` function) and telescope:
`∫ψ(s_{k+1})df_{s_{k+1}} - ∫ψ(s_k)df_{s_k} = ∫(ψ(s_{k+1}) - ψ(s_k))df_{s_{k+1}} + [∫φ_k df_{s_{k+1}} - ∫φ_k df_{s_k}]`, the bracket being `∫_{s_k}^{s_{k+1}}∫ pdeOp(E_s)φ_k df_s ds`;
sum and let the mesh → 0: the sum `∫_{s_k}^{s_{k+1}} ∫ (pdeOp E_s)(ψ(s_k)) df_s ds + ∫(ψ(s_{k+1}) - ψ(s_k))df_{s_{k+1}}` converges to `∫_0^t ∫ (∂_sψ + pdeOp(E_s)ψ)(s) df_s ds = ∫_0^t∫ E_s·∇_vψ df_s ds` by dominated convergence (uniform bounds, narrow continuity gives
the pointwise convergence in the `df_{s_{k+1}}` terms) — this is a *Riemann-sum proof of the Itô-type formula for time-dependent test functions with a measure-valued solution*, it uses only the weak form for time-independent tests, no distribution theory. Cut-off removal: `IsPhaseTest` requires compact support in `v` (and `x` on `ℝ³`): the test `ψ_R = ψ χ_R`; the error terms are bounded by `C(1+|v|)|∇χ_R| e^{-c|v|²}`-type integrands, dominated (probability measures) and `→ 0` pointwise as `R → ∞`.
On the torus `ψ` is periodic in `x`: no `x`-cutoff, only `v`.
(iii) `s = 0`: `∫ψ(0)df_0 = ∫P_tφ d(f_in dz)`; `s = t`: `∫φ df_t`. (iv) Extend from `IsPhaseTest` to bounded Borel `G`: both sides are integrals of `G` against finite measures (`f_t`, `(P_t)^*(f_in dz)`, `∫_0^t (…)ds`), bounded convergence in `G` and Dynkin's `π-λ` theorem (`MeasurableSpace.induction_on_inter` confirmed or `ext_of_forall_integral_eq_of_IsFiniteMeasure`, confirmed, for the identification of two finite measures from bounded continuous test functions; to pass from `C_c^∞` to `BCF`: mollify and cut off, then monotone class to Borel).
**The upgrade is exactly: weak form for time-independent tests ⇒ Riemann-sum identity for the backward free semigroup ⇒ dual Duhamel for all bounded Borel `G`.** The bound `|∇_vP_τG| ≤ Cτ^{-1/2}‖G‖_∞` (G7) makes the time integral absolutely convergent. Dependencies: G7 (`Pfree_backward`, `Pfree_gradv_bound`).

**M2** (`prob_solution_is_B`, ~300 lines)
```lean
/-- **Every probability solution lies in `C([0,T],B)`** and is the `B`-solution of the linear equation with its own field:
`f_t = h_t dz` (TV-uniqueness for the linear equation via `dual_duhamel`, singular Gronwall with the sup
`u(t) = sup_{|G| ≤ 1} |∫ G d(f_t - h_t dz)|`, the non-measurable `u` is replaced by its monotone majorant). -/
theorem prob_solution_is_B (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ}
    {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos} (hf : IsLinSol I (T.toNNReal) fIn f E)
    (hfm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z) (hfin : normB I.geom (perExt I.geom fIn) < ⊤) :
    ∃ (Bd : ℝ) (h : ℝ → Phase → ℝ), BSolution I.geom T h Bd ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
        h t z = duhamel I.σ (perExt I.geom fIn) E h t z) ∧
      (∀ t ∈ Icc (0 : ℝ) T, f t = (volume.restrict I.geom.domain).withDensity
          (fun z => ENNReal.ofReal (h t z)) ∧ ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h t z) := by sorry
```
Proof (hypotheses: `IsLinSol`, so that it applies to `f^P` before `fieldIdentified` is known; `0 ≤ f_in`, because `initialMeasure` takes the positive part `ofReal f_in` while the Duhamel formula with `perExt f_in` uses `f_in` itself; the conclusion contains the Duhamel equation of `h` with `E` and the datum `perExt f_in`, which group F uses for the uniqueness argument). `E` is Borel and bounded by the `IsLinSol` fields; let `h` be the solution of the linear equation with `E` and `perExt f_in` (D3, `fIn` in `B` by `data_normB_le`/hypothesis). Put `g_t := h_t dz` (signed) and `μ_t := f_t - g_t`.
Step 1. `g` satisfies the dual Duhamel formula of M1 with the same `E`: pair the direct Duhamel formula against bounded Borel `G` and move `S` to `P` (`∫ (S_τ h)G dz = ∫ h (P_τ G) dz`, Fubini + `shearPt` change of variables; `∫ S_{t-s}(∇_v·(E h))G = -∫ E h·∇_v P_{t-s}G`: integration by parts in `v` for the Gaussian kernel, i.e. the identity `gamD`/`∇_vP` of G7).
Step 2. `μ` satisfies the homogeneous formula `∫G dμ_t = ∫_0^t ∫ E_s·∇_vP_{t-s}G dμ_s ds`. Let `u(t) = sup{|∫G dμ_t| : G Borel (periodic), |G| ≤ 1}` (`≤ 2` since `|μ_t| ≤ f_t + |g_t|` and `‖h_t‖_{L¹} ≤ Bd`) and `ū(t) = sup_{s ≤ t}u(s)`, non-decreasing hence measurable. Then
`|∫G dμ_t| ≤ ∫_0^t M C (t-s)^{-1/2} ū(s) ds` for `|G| ≤ 1` (the integrand `s ↦ ∫E_s·∇_vP_{t-s}G dμ_s` is bounded by `M C(t-s)^{-1/2}u(s)`: apply the definition of `u(s)` to the Borel function `E_s·∇_vP_{t-s}G / (M C (t-s)^{-1/2})`, which has sup norm `≤ 1` by G7). So `ū(t) ≤ A ∫_0^t (t-s)^{-1/2}ū(s)ds` (monotonicity, as `ū` is monotone, absorbing `sup_{s ≤ t}`).
Step 3. Singular Gronwall: iterate to `ū(t) ≤ 2 (A√π ... )^n t^{n/2}/Γ(1+n/2) → 0` (or with the weighted sup: `ū_λ = sup e^{-λt}ū(t) ≤ ½ ū_λ`, `ū_λ ≤ 2` finite). Hence `μ = 0` (`ext_of_forall_integral_eq_of_IsFiniteMeasure` with `μ_t^±`; or directly: `u(t) = 0` means `∫G d f_t = ∫ G h_t dz` for bounded Borel `G`, so `f_t = h_t dz` by `Measure.ext` via indicators; positivity of `h_t` follows: `∫_{h_t < 0} h_t dz = f_t({h_t<0}) ≥ 0`).
Note on the "non-measurable `u`" of the coordinator's list: `ū` is monotone, so no measurability issue arises. Dependencies: M1, D3, G7.

### Group P. Probability: the fixed point is a probability solution (~450 lines)
```lean
/-- The wrapped marginal of the one-particle law at time `t`. -/
noncomputable def margAt (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos)
    (W : Measure C(ℝ≥0, Pos)) (t : ℝ) : Measure Phase :=
  ((onePathLaw I T fIn E W).map fun γ => γ (Set.projIcc (0 : ℝ) (T : ℝ) T.2 t)).map
    (fun z => (I.geom.wrap z.1, z.2))

```
**P1** (`onePath_marginals_weak`, ~350 lines)
```lean
/-- **One-particle marginals solve the linear weak equation** (the only place where `DYNKIN` is used for
the limit equation, with `N = k = 1`, `ζ = ζ_M` the hitting time of `{|V| ≥ M}` and `M → ∞`, drift `b = E_{t∧T}(X_t)`): for `E` continuous bounded with
`OneField`, `f_t := margAt` is a narrowly continuous family of probability measures carried by `Ω`,
`f_0 = f_in dz`, satisfying the weak form with the field `E` for every `IsPhaseTest`. -/
theorem onePath_marginals_weak (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ}
    (hfIn : ∃ α Mα Λ : ℝ, 0 < α ∧ IsInitialDensity I.geom α Mα Λ fIn) {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) (hb : ∃ M, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ M)
    (hEper : ∀ t, ∀ y ∈ I.geom.periods, ∀ x : Pos, E t (x + y) = E t x)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) :
    (∀ t ∈ Icc (0 : ℝ) T, IsProbabilityMeasure (margAt I T fIn E W t)) ∧
    margAt I T fIn E W 0 = initialMeasure fIn ∧
    (∀ φ, IsPhaseBCF I.geom φ → ContinuousOn (fun t => ∫ z, φ z ∂(margAt I T fIn E W t)) (Icc (0 : ℝ) T)) ∧
    (∀ φ, IsPhaseTest I.geom φ → ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => ∫ z, pdeOp I (E s) φ z ∂(margAt I T fIn E W s)) volume 0 t ∧
      ∫ z, φ z ∂(margAt I T fIn E W t) = ∫ z, φ z ∂(initialMeasure fIn)
        + ∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (E s) φ z ∂(margAt I T fIn E W s)) := by sorry
```
Proof. (a) Probability measure and initial datum: `margAt` is a pushforward of the probability measure `onePathLaw` (a pushforward of `initialMeasure fIn ⊗ W`) under measurable maps (`measurable_onePath`, `Measurable.piecewise` as in GIRSANOV G4); `margAt 0 = initialMeasure fIn` since `onePath ... 0 = z0` for `w 0 = 0` (a.e. `W`: `IsBrownianReal.eval_zero_ae_eq_zero`, confirmed) and `wrap` is the identity on `Ω` ⊇ support of `initialMeasure` (`IsInitialDensity`: `f z = 0` off the domain).
(b) Narrow continuity: for `φ ∈ BCF`, `t ↦ φ(wrap(γ_t))` is continuous (`γ` continuous, `φ` periodic hence `φ∘wrap = φ`), bounded, dominated convergence (`tendsto_integral_of_dominated_convergence` along a sequence; `ContinuousOn` via `continuousOn_of_dominated`, confirmed name `MeasureTheory.continuousOn_of_dominated`).
(c) Weak form. For `φ` of class `IsPhaseTest`, `φ∘wrap = φ`. By DYNKIN `dynkin_killed` (D9, `c = 0`) with `N = k = 1`: `ζ = ζ_M` := the first time that `‖V‖ ≥ M` (hitting time of a closed set, D6; `ζ ≡ ⊤` is not admissible because `StoppedSys` requires `‖V‖ ≤ M` before `ζ` and the one-particle velocity is unbounded), `Z` = the one-particle solution `onePath` extended constantly after `T`, `b(t) = E_{t∧T}(X_t)` (extension of `E` by `E_{t∧T}` so that `b_cont` holds: `E` is continuous on `[0,T] × ℝ³`, `OneField.cont`), `C` = sup bound of `E`; adaptedness: `onePath` is a continuous function of `(z0, w|_{[0,t]})` by `onePath_lipschitz` (for `w 0 = 0`). On `[0, t∧ζ_M]` we get `E φ(Z_{t∧ζ_M}) - E φ(Z_0) = E ∫_0^{t∧ζ_M} (genK φ)(Z_s) ds`; let `M → ∞`: `ζ_M → ∞` pointwise (the path is continuous on `[0,T]`, hence bounded) and `φ`, `genK φ` are bounded (compact support in `v`, `E` bounded), so bounded convergence gives, for `t ≤ T`,
`E φ(Z_t) - E φ(Z_0) = E ∫_0^t (genK φ)(Z_s) ds` with `genK = v·∇_xφ + b·∇_vφ + σΔ_vφ = pdeOp I (E_s) φ` (`E`, `φ` periodic: `φ∘wrap = φ`, `E∘wrap = E`, so the unwrapped path and the wrapped marginal give the same integrals); Fubini turns it into `∫_0^t ∫ pdeOp(E_s)φ d(margAt s) ds`. The interval integrability: bounded measurable integrand (`Measurable.lintegral_prod_right'`; boundedness: `φ` has compact support in `v`, `E` bounded).
Dependencies: DYNKIN D5-D9 (`dynkin_killed`, `StoppedSys`), ODE `onePath_exists_unique`/`measurable_onePath`, GIRSANOV's interface `measurable_onePath`.


### Group R. Regularity: translation bound, eq:lip, continuity of the field (~800 lines; needs D, N)
**R1** (`translation_bound`, ~150 lines; no Picard iterates, no splitting of `K`)
```lean
/-- Translation Lipschitz seminorm of a `B`-solution for `t > 0` (the Picard recursion of paper L252-266, only for
`n = 1`, spatial translations): for the solution `h` of the nonlinear Duhamel equation,
`‖h_t(· + ξ) - h_t‖_B ≤ C |ξ| t^{-3/2}` for `0 < t ≤ T`, `T ≤ 1` small. -/
theorem translation_bound (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ} {Bd : ℝ}
    {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain), h t z = duhamel I.σ fIn (fieldOf I h) h t z)
    (hfm : Measurable fIn) (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    (hfin : normB I.geom fIn < ⊤) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ : Pos,
      normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) ≤ ENNReal.ofReal (C * ‖ξ‖ * t ^ (-(3 / 2 : ℝ))) := by
  sorry
```
Proof. Fix `ξ ≠ 0` and write `[g]_ξ = g(·+ξ) - g`. Put `b(s) := ‖[h_s]_ξ‖_B ≤ 2Bd` (finite for free; measurable in `s` as `h` is jointly measurable, `Measurable.lintegral_prod_right'`). Since `kconv` is linear and commutes with translations in `x` (periodic `ρ`, `fieldOf_periodic` on the torus),
`[E_s]_ξ = K ∗ [ρ_s]_ξ` with `[ρ_s]_ξ = ρ_{[h_s]_ξ}`, hence `‖[E_s]_ξ‖_∞ ≤ C_N b(s)` by `kconv_bound` and `rho_bounds` (that is all that is needed from the field: `kconv_bound` for the density difference, no near/far splitting).
Apply `[·]_ξ` to the Duhamel formula (`S` commutes with `x`-translations: `shearPt` is equivariant): `[h_t]_ξ = [S_tf_in]_ξ - ∫_0^t S_{t-s}∇_v·([E_s h_s]_ξ) ds`, where `[E h]_ξ = E(·+ξ)[h]_ξ + [E]_ξ h`, so `‖[E_s h_s]_ξ‖_B ≤ M‖[h_s]_ξ‖_B + ‖[E_s]_ξ‖_∞ ‖h_s‖_B ≤ C(M + Bd) b(s)` (and it is periodic, so `S` applies).
By regions: `[S_tf_in]_ξ`: E3 of `S_estimates`: `≤ C|ξ| t^{-3/2}‖f_in‖_B`. `s < t/2`: translate the kernel, E4: `‖[S_{t-s}∇_v·(E_sh_s)]_ξ‖_B ≤ C|ξ|(t-s)^{-2}M Bd ≤ C|ξ| t^{-2}`, integral over `(0,t/2)`: `C|ξ| t^{-1} ≤ C|ξ|t^{-3/2}`. `s ≥ t/2`: translate the function, E2: `≤ C(t-s)^{-1/2}(M + Bd) b(s)`. So
`b(t) ≤ C|ξ| t^{-3/2} + C ∫_{t/2}^t (t-s)^{-1/2} b(s) ds`, `C` independent of `ξ`. Put `a(t) = t^{3/2} b(t)` (bounded: `a ≤ 2Bd` on `[0,T]`, `T ≤ 1`); for `s ∈ (t/2,t)`, `t^{3/2} ≤ 2^{3/2} s^{3/2}`, so `a(t) ≤ C|ξ| + C ∫_0^t (t-s)^{-1/2} a(s) ds` and `weighted_gronwall` (D0) gives `a ≤ C'|ξ|`, i.e. `b(t) ≤ C'|ξ| t^{-3/2}` with `C'` independent of `ξ`.
This is the paper's `A_{j,1}` recursion (L252-266) without the iteration: the a priori bound `b ≤ 2Bd` makes the right side finite for the solution itself. `R2` is used once afterwards, for eq:lip.
Dependencies: D0, D1, D4 (the solution), G5 (E3, E4), N1, N2.

**R2** (`lip_bound`, ~200 lines)
```lean
/-- **eq:lip** (paper L282-285): `‖E_t(x) - E_t(y)‖ ≤ C t^{-9/(2p)} ‖x - y‖` for `0 < t ≤ T`, `E = fieldOf h`.
Split `K` at `r = t^{3/2}/8` (Part A-style near/far, here with `L^{p'}` norm of `K 1_{|x|<r}` and
`|∇K| ≲ d^{-3}` on the far part; translation form so that no derivative of `ρ_t` is needed). -/
theorem lip_bound (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) (C1 : ℝ)
    (htr : ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ : Pos,
      normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) ≤ ENNReal.ofReal (C1 * ‖ξ‖ * t ^ (-(3 / 2 : ℝ)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) T, ∀ x y : Pos,
      ‖fieldOf I h t x - fieldOf I h t y‖ ≤ C * t ^ (-(9 / (2 * 256) : ℝ)) * ‖x - y‖ := by sorry
```
Proof. For `0 < t ≤ T`, `r = t^{3/2}/8 ≤ 1/8`. `[E_t]_ξ(x) = kconv([ρ_t]_ξ)(x)` where `ρ(·+ξ) - ρ` is the translation difference of the density. Split `K = K_{near} + K_{far}` smoothly at scale `r` (`K_near = χ(·/r)K`, `χ` a cut-off, Part A has the one-scale version: `kNear`, `kFar`, `kcut`
in `Infra/Potential/Derivative.lean`: `kNear ω z = kcut z • K z` with the *fixed* cut `kcut` at scale 1–2; scale by `r` via `K(rz) = r^{-2}K(z)`).
Near: `‖K_{near} ∗ [ρ]_ξ‖_∞ ≤ C r^{1-3/p} ‖[ρ_t]_ξ‖_{L^p} ≤ C r^{1-3/p} A |ξ| t^{-3/2}` (`kconv_near_bound` on the translation difference, `rho_bounds`). Far: `K_{far} ∗ [ρ]_ξ(x) = ∫ ρ(y) [K_{far}]_{-ξ}(x - y) dy` (translate the kernel instead of the density), `‖[K_far]_{-ξ}(z)‖ ≤ ‖ξ‖ sup_{s∈[0,1]}‖DK_far(z + sξ)‖ ≤ C‖ξ‖ d(z)^{-3} 1_{d ≥ r/2}` for `‖ξ‖ ≤ r/2` (mean value inequality, `Convex.norm_image_sub_le_of_norm_fderiv_le`)
(`kernel_bounds`), and `∫ d^{-3}1_{d≥r/2}ρ ≤ ‖ρ‖_p (∫_{d ≥ r/2, cell} d^{-3p'})^{1/p'} + ... ≲ r^{-3/p}`: `∫_{r/2}^1 s^{2-3p'}ds ≲ r^{3-3p'}`, `^{1/p'}` gives `r^{3/p' - 3} = r^{-3/p}`; the tail `d ≥ 1` bounded by `‖ρ‖_1`. Only `|ξ| ≤ r/2` is treated: the Lipschitz constant on a convex set is the supremum of the local ones (`‖E(x) - E(y)‖ ≤ ∑_k ‖E(x_{k+1}) - E(x_k)‖` along the segment cut into pieces of length `≤ r/2`; `dist_le_range_sum_dist`-type telescoping, `Finset.sum_range_sub`).
Exponent: `r^{1-3/p}t^{-3/2} = c t^{(3/2)(1-3/p) - 3/2} = c t^{-9/(2p)}`, `r^{-3/p} = c t^{-9/(2p)}`, `1 ≤ t^{-9/(2p)}` for `t ≤ 1`. `9/(2p) = 9/512 < 1`: `t^{-9/512} ∈ L¹(0,T)` (`intervalIntegral.intervalIntegrable_rpow'`, confirmed form `intervalIntegrable_rpow'` for `-1 < r`).
Dependencies: K, N2; R1 supplies `htr` (R2 is used once, after R1, for eq:lip; it is not used inside R1).

**R3** (`field_continuous`, ~100 lines)
```lean
/-- Joint continuity of the field on `[0,T] × ℝ³`, boundedness, and integrability of `K(x - ·)` against `ρ_t`
(from `kconv_continuous`, `kconv_bound`, `rho_bounds` and norm continuity of `t ↦ h_t`). -/
theorem field_continuous (I : Interaction) {T : ℝ} {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd) :
    ContinuousOn (fun p : ℝ × Pos => fieldOf I h p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
    (∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖fieldOf I h t x‖ ≤ M) := by sorry
```
Proof. Let `(t₀,x₀) ∈ [0,T] × ℝ³`. `‖E_t(x) - E_{t₀}(x₀)‖ ≤ ‖kconv(ρ_t - ρ_{t₀})(x)‖ + ‖E_{t₀}(x) - E_{t₀}(x₀)‖ ≤ C (‖ρ_t - ρ_{t₀}‖_{L¹∩L^p}) + o(1)` where the first term is uniform in `x` (`kconv_bound` applied to the difference, `rho_bounds` and `BSolution.cont`) and the second tends to `0` as `x → x₀` by `kconv_continuous` for the fixed `ρ_{t₀}`. Boundedness: `kconv_bound`. Dependencies: N2, N3, N1.
Integrability of `K(x-·)` against `ρ_t`: `kconv_bound` (first conclusion).

### Group F. Assembly of `LimitEquationPart` (~300 lines)
```lean
/-- The conclusion for the frozen statement: with `T = T0(I, B0(α,Mα,Λ))` from `nonlinear_exists`, `LimitEquationPart I T fIn`. -/
theorem limit_equation_part (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ T0 : ℝ≥0, 0 < T0 ∧ T0 ≤ 1 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 →
      ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn → LimitEquationPart I T fIn := by
  sorry
```
Proof. `B0 = B0(α,Mα,Λ)` from `data_normB_le`; `T0, Bd` from `nonlinear_exists`, with `T0 ≤ 1`; for `T ≤ T0` restrict.
Let `fper = perExt G fIn`, `h` the `B`-solution of D4 (restricted to `[0,T]`), `E = fieldOf I h`.
(1) *Existence.* `field_continuous`, `lip_bound` (with `translation_bound`) give `OneField T E ℓ`, `ℓ(t) = C t^{-9/512}`, bounded, continuous. By `onePath_marginals_weak` the wrapped marginals `f^P_t` form a narrowly continuous family of probability measures solving the weak form with `E` and `f^P_0 = f_in dz`. By `linear_exists_unique` (`E` is bounded Borel) and `h` solving the linear equation with `E`,
and `prob_solution_is_B` applied to `(f^P, E)` (`0 ≤ f_in` from `IsInitialDensity`) — it is stated for `IsLinSol` (the weak-form fields of `IsProbSolution`, `IsProbSolution.toLin`), because `fieldIdentified` is not yet known for `f^P` — we get `f^P_t = h_t dz` with `h_t ≥ 0`. `IsProbSolution I T fIn (f^P) E`: `carried` (`wrap` lands in the cell), `fieldBounded`, `fieldBorel` (continuity), `fieldIdentified` (`E t x = ∫K(x-y)ρ_t(dy)` for *every* `t, x`, `canonicalField_eq`, `integral_withDensity_eq_integral_toReal_smul`).
(2) *Uniqueness* (the second conjunct): two probability solutions `(f,E)`, `(f',E')`; `prob_solution_is_B` gives `B`-solutions `g, g'` with `f_t = g_t dz`, `f'_t = g'_t dz`, each solving the *linear* Duhamel equation with its own field. On `fIn`-a.e. identification `E_s h_s = (K∗ρ_{g_s}) g_s` (as the `x`-marginal of `g_s dz` is `ρ_{g_s}dx` and `fieldIdentified`, a.e. `s`): the `E_s g_s` in the Duhamel formula may be replaced by `fieldOf I g` since the formula only integrates `E_s` against `g_s dz`.
So `g, g'` are `B`-solutions of the nonlinear Duhamel equation and `nonlinear_unique_B` gives `g_t = g'_t`.
(3) *Properties of an arbitrary solution:* by (2) `f = f^P`-solution, in particular `f_t = h_t dz`: `canonicalField I f = fieldOf I h` on `[0,T]` (`canonicalField_eq`): continuity, integrability and boundedness are `field_continuous`.
(4) *One particle:* `onePath_exists_unique` (writer C1, `Infra/ODE/OnePath.lean`), whose hypotheses are `OneField T (canonicalField I f) ℓ` (from `lip_bound`, `field_continuous`) and `w 0 = 0`.
Dependencies: everything.

## 3. Dependency graph and sizes

`K → N2 → N3 → R3`; `G0 → G4 → G5 → G6, R1`; `G1 → G2 → G5`; `G3 → G4`; `G7` needs `G1, G2, G5`; `N1` needs only `jb` (Hölder); `D1` needs `G0, G4, G5, N1`; `D2` needs `G6, D1`; `D3` needs `D1, D2`; `D4` needs `D3, N2`; `D5` needs `D3`; `M1` needs `G7`; `M2` needs `M1, D3`;
`P1` needs DYNKIN D9, ODE; `R1` needs `D3, D4, G5, R2`; `R2` needs `K, N2`; `F` needs all. Sizes (lines): K 450, G0 100, G1 120, G2 150, G3 120, G4 200, G5 250, G6 250, G7 250, N 600, D1 250, D2 200, D3 250, D4 200, D5 120, M1 350, M2 300, P1 350, R1 350, R2 200, R3 100, F 300: about 5700 lines.
Parallel assignment: (writer A) K + N + R2 + R3; (writer B) G0-G5; (writer C) G6, G7, M1; later D (after G, N), M2, R1, P1, F.

## 4. Differences from the paper, degenerate cases, real gaps

* Different order (item 3 of section 0) and translation seminorms instead of `A_{j,n}` (item 4); no smoothness, no Remark (item 5). The paper's statement that "the second estimate holds also in total variation for finite measures" is used in `M2` through the dual form `Pfree_gradv_bound` (no TV norm on signed measures is needed).
* Paper's "Girsanov applied to the free process gives existence and uniqueness in law": not used (P1); replaced by pathwise `onePathLaw` + DYNKIN.
* Torus: the paper says "periodised in `x`"; here the norm is over `Ω`, data replaced by `perExt`.
* Degenerate-case check: `τ = 0` (`Sfree`, `Pfree` are the identity there, `SdivV`/`gamD` junk only on the null set `s = t`), `T = 0` excluded by `T ∈ (0,1]`, `normB = ⊤` allowed in every upper bound (all are in `ℝ≥0∞`; the statements with `normB G fIn < ⊤` as hypothesis are where finiteness is needed),
  non-integrable kernels excluded by `hκi`, non-measurable `h` excluded by `Measurable h`, `Sfree_semigroup` only a.e., `M < 0` impossible in `duhamel_estimate` when `E` exists (`M ≥ 0` can be added; if `M < 0` the hypothesis `∀ t x, ‖E t x‖ ≤ M` is false and the statement vacuous), `kconv_bound` for `ρ` with infinite norm excluded by hypotheses.
* No real paper gap found. One point to watch: the contraction constant is `C B √T` with `B` bounding the *solution*, and the paper's `B = 2 sup_t‖S_tf_in‖_B` makes `Φ` map the ball to itself only if also `C B² √T ≤ B/2`, i.e. the same smallness condition `C B √T ≤ 1/2`: consistent with the paper's "for `T ≤ 1` small"; done explicitly in D4 with `Bd = 2C₁B0+1`.

## 5. Corrections made while proving (orchestrator)

* `canonicalField_eq`: hypothesis `Integrable (h t) (volume.restrict I.geom.domain)` added. Without it the Bochner integral on the left is `0` by default when the velocity integral diverges. Holds in the application (`f t` is a probability measure).
* `kconv_near_bound`: hypothesis `eLpNorm ρ 256 (volume.restrict I.geom.cell) < ⊤` added. The right-hand side uses `toReal`, which is `0` for an infinite norm.

## 6. Simplification: no norm continuity in time (orchestrator; replaces D2, `Sfree_strongly_continuous`, `BSolution.cont`, R3)

Norm continuity of `t ↦ h_t` in `B` was used only for the joint continuity of the field (R3). It is not needed: solutions are taken bounded in `B`, jointly measurable (`L^∞(0,T;B)`, so uniqueness is proved in a larger class than in the paper),
and **weak** continuity in time follows from the dual form of the Duhamel formula. The frozen statement `LimitEquationPart` does not change. Dropped: strong continuity of `S_τ`, density of continuous functions in `B`, D2, the composition law for `S_a S_b∇_v·`.
`Sfree_semigroup` (proved) is no longer used. In D3, D4, D5, M2, R1, F delete every use of `cont`.

Statements, checked with Lean (only `sorry`):

```lean
/-- The Duhamel map for a bounded Borel field `E` (paper L240): `S_t f_in - ∫_0^t S_{t-s} ∇_v·(E_s h_s) ds`. -/
noncomputable def duhamel (σ : ℝ) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos) (h : ℝ → Phase → ℝ)
    (t : ℝ) (z : Phase) : ℝ :=
  Sfree σ t fIn z - ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h s w • E s w.1) z

/-- A family bounded in `B`: jointly measurable, periodic, bounded in `B` on `[0,T]`. No continuity in time is required. -/
structure BSolution (G : Geometry) (T : ℝ) (h : ℝ → Phase → ℝ) (Bd : ℝ) : Prop where
  meas : Measurable fun p : ℝ × Phase => h p.1 p.2
  periodic : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z
  bound : ∀ t ∈ Icc (0 : ℝ) T, normB G (h t) ≤ ENNReal.ofReal Bd

theorem duhamel_measurable (σ : ℝ) {fIn : Phase → ℝ} (hf : Measurable fIn) {E : ℝ → Pos → Pos}
    (hE : Measurable fun p : ℝ × Pos => E p.1 p.2) {h : ℝ → Phase → ℝ} (hh : Measurable fun p : ℝ × Phase => h p.1 p.2) :
    Measurable fun p : ℝ × Phase => duhamel σ fIn E h p.1 p.2 := by sorry

theorem duhamel_estimate (G : Geometry) (σ : ℝ) (hσ : 0 < σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ), T ∈ Ioc (0 : ℝ) 1 →
    ∀ (F : ℝ → Phase → Pos), Measurable (fun p : ℝ × Phase => F p.1 p.2) →
      (∀ t, ∀ y ∈ G.periods, ∀ z : Phase, F t (z.1 + y, z.2) = F t z) →
      (∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (F t) ≤ K) →
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ᵐ z ∂(volume.restrict G.domain), IntervalIntegrable (fun s => SdivV σ (t - s) (F s) z) volume 0 t) ∧
        normB G (fun z => ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (F s) z)
          ≤ ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * normB G (F s) := by sorry

/-- Pairing of `S_τ` with a bounded function. -/
theorem Sfree_pairing (G : Geometry) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {h : Phase → ℝ} (hh : Measurable h)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) (hfin : ∫⁻ z in G.domain, ‖h z‖ₑ < ⊤)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ∫ z in G.domain, Sfree σ τ h z * g z = ∫ z in G.domain, h z * Pfree σ τ g z := by sorry

/-- Pairing of `S_τ ∇_v·` with a bounded function. -/
theorem SdivV_pairing (G : Geometry) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {F : Phase → Pos} (hF : Measurable F)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, F (z.1 + y, z.2) = F z) (hfin : ∫⁻ z in G.domain, ‖F z‖ₑ < ⊤)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ∫ z in G.domain, SdivV σ τ F z * g z
      = -∫ z in G.domain, inner ℝ (F z) (gradient (fun v => Pfree σ τ g (z.1, v)) z.2) := by sorry

/-- Continuity in time of the backward operators on a bounded continuous function. -/
theorem Pfree_time_continuous {σ : ℝ} (hσ : 0 < σ) {g : Phase → ℝ} (hg : Continuous g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (z : Phase) : ContinuousOn (fun τ => Pfree σ τ g z) (Ici 0) ∧
      ContinuousOn (fun τ => gradient (fun v => Pfree σ τ g (z.1, v)) z.2) (Ioi 0) := by sorry

/-- **Weak continuity in time** of a solution of the linear Duhamel equation. -/
theorem duhamel_weak_continuous (G : Geometry) {σ : ℝ} (hσ : 0 < σ) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    {E : ℝ → Pos → Pos} (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ M) {fIn : Phase → ℝ} (hf : Measurable fIn)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) (hfin : normB G fIn < ⊤)
    {h : ℝ → Phase → ℝ} {Bd : ℝ} (hh : BSolution G T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict G.domain), h t z = duhamel σ fIn E h t z)
    {g : Phase → ℝ} (hg : Continuous g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ContinuousOn (fun t => ∫ z in G.domain, h t z * g z) (Icc (0 : ℝ) T) := by sorry

/-- **Joint continuity of the field**, from weak continuity in time and the uniform bound in `B`. -/
theorem field_continuous (I : Interaction) {T : ℝ} {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    (hw : ∀ g : Phase → ℝ, Continuous g → (∃ C0, ∀ z, |g z| ≤ C0) →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      ContinuousOn (fun t => ∫ z in I.geom.domain, h t z * g z) (Icc (0 : ℝ) T)) :
    ContinuousOn (fun p : ℝ × Pos => fieldOf I h p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
    (∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖fieldOf I h t x‖ ≤ M) := by sorry
```

**File `Limit/Duhamel.lean`**: `duhamel`, `BSolution`, `duhamel_measurable`, `duhamel_estimate` (D1, now for a general vector field `F`; apply it with `F_s = h_s E_s`, `‖h_sE_s‖_B ≤ M‖h_s‖_B`), `linear_exists_unique` (D3).
* `duhamel_estimate`: `‖∫_0^t f_s ds‖_B ≤ ∫_0^t ‖f_s‖_B ds` with `minkowski_integral` (G0) for the weighted `L^{256}` part and Tonelli for the `L¹` part, then `SdivV_normB_le`. The pointwise a.e. integrability in `s` follows from the finiteness of `∫_0^t‖f_s‖_{L¹}ds`.
* D3: Picard iterates in the norm `sup_t e^{-λt}‖g_t‖_B`; the a.e. limit is made jointly measurable and periodic as in the text of D3; uniqueness: `weighted_gronwall` with `A = 0`, `u(t) = ‖h_t - h'_t‖_B` (measurable in `t` by Tonelli), extended by `0` outside `[0,T]`.

**File `Limit/Dual.lean`**: `Pfree_gradv_bound`, `Pfree_backward` (G7), `Sfree_pairing`, `SdivV_pairing`, `Pfree_time_continuous`.
* Pairings: Fubini and the change of variables `z' = (x + τv + a, v + b)` for fixed `(a,b)` (`shearPt_measurePreserving`; on the cell: `lintegral_shear_domain` and its version for real integrals of periodic functions).
  Signs: `gamD = (τ∇_a + ∇_b)Γ_τ`, `∇_v P_τ g(z) = -∫ gamD(q) g(x + τv + a, v + b) dq`. The pairings are also Step 1 of M2.
* Time continuity: `P_τ g(z) = ∫ γ(u,w) g(x + τv + a, v + b)` with `b = τ^{1/2}w`, `a = τ^{3/2}u + τb/2` (fixed Gaussian `γ`), dominated by `C0 γ`; or directly: the kernel is continuous in `τ > 0` and locally in `τ` dominated by a Gaussian.

**File `Limit/WeakCont.lean`**: `duhamel_weak_continuous`, `field_continuous`.
* `∫ h_t g = ∫ f_in P_t g + ∫_0^t ∫ ⟨h_sE_s, ∇_vP_{t-s}g⟩ dz ds`. First term: dominated convergence. Second: write it as `∫_0^T 1_{s<t} (…) ds`; for each `s ≠ t_0` the integrand converges as `t → t_0`, and it is bounded by `C M Bd C0 (t-s)^{-1/2}1_{s<t}`. The bound depends on `t`: split off
  `s ∈ (t_0-η, t_0+η)`, which contributes `≤ C η^{1/2}` for all `t`, and use dominated convergence on `s < t_0-η`; or substitute `s = t - r` in the kernel only after bounding.
* `field_continuous`: for `r > 0`, `E_t(x) = ∫ h_t(y,v) K_c(x-y) dz + O(r^{1-3/256} Bd)` uniformly in `(t,x)` (`Kc`, `kconv_near_bound`). `K_c` is bounded and uniformly continuous (periodic on the torus, `→ 0` at infinity on `ℝ³`), so the first term is continuous in `t` for each `x` (weak continuity, `g(z) = ⟨K_c(x - z.1), e⟩`)
  and equicontinuous in `x` uniformly in `t` (`‖h_t‖_{L¹} ≤ Bd`); hence jointly continuous. A uniform limit of continuous functions is continuous.

## 7. `Pfree_backward` in the form used by M1 (orchestrator; statement `Pfree_backward_full` in `harness/blueprint/lean/LimitM.lean`; implies `Pfree_backward`)

**File `Limit/Backward.lean`.** With the fixed Gaussian `γ(u,w)` (`gam_smul_scale`, `Pfree_time_continuous` in `Limit/Dual.lean`): `P_τφ(z) = ∫ γ(u,w) φ(x + τv + a, v + b)`, `b = τ^{1/2} w`, `a = τ^{3/2}u + τ b/2`, also at `τ = 0`.
(a) If `φ` is smooth with bounded derivatives, `∂_{x}P_τφ·e = P_τ(∂_xφ·e)`, `∂_vP_τφ·e = P_τ(∂_vφ·e + τ ∂_xφ·e)`. Hence, by induction on the order over the class of smooth functions with all derivatives bounded (closed under directional derivatives), `P_τφ` is smooth, for all `τ ≥ 0`.
(b) Decay: `φ` and its derivatives vanish for `|v| > R`, so `|P_τ g| ≤ ‖g‖_∞ γ{|v + τ^{1/2}w| ≤ R} ≤ C e^{-c|v|²}` for `τ ≤ 1`. (c) Continuity in `(τ, z)` of `P_τ g` for `g` bounded continuous: dominated convergence, dominated by `‖g‖_∞ γ`; apply to the derivatives through (a);
`Δ_vP_τφ = P_τ(Δ_vφ + 2τ ∇_v·∇_xφ + τ² Δ_xφ)`. (d) The equation for `τ > 0`: `P_τφ(z) = ∫ φ(z'')Γ_τ(x''-x-τv, v''-v)dz''`, derivative in `τ` under the integral, and the pointwise identity `∂_τΓ = σ(τ∇_a+∇_b)·(τ∇_a+∇_b)Γ` (explicit Gaussian: `field_simp; ring` after
writing `Γ = Cτ^{-6}e^{-q}`), which gives `σΔ_v` of the kernel, while `-v·∇_aΓ` is `v·∇_x` of it. Alternative for (d) without differentiating the kernel in `τ`: the Taylor expansion of `P_δψ` at `δ = 0` for `ψ = P_τφ`, and the semigroup law; use it only if the first way fails.

**File `Limit/DualDuhamel.lean`.** `IsLinSol`, `IsProbSolution.toLin`, `narrow_kernel` (M0), `dual_duhamel` (M1). Riemann sums as in M1 with the test functions `χ_R(z) P_{t-s_k}φ(z)`, `χ_R(z) = χ(v/R)` on the torus, `χ(x/R)χ(v/R)` on `ℝ³`; then `n → ∞` for fixed `R`, then `R → ∞`.
Model for the first limit: `weak_timedep` in `Forward/WeakTime.lean` (dot W1), which proves the time-dependent weak form for the particle equation by differentiating `s ↦ ∫ w_s dν_s`.
