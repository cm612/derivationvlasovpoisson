# FORWARD: `forward_dominate` (`eq:dominate`, paper L1000-1065) without differentiating the flow

Scope: the inequality `ν_t|_𝒪 ≥ ℙ_μ(wrap Z(t) ∈ ·, t < ξ_N)` for every `IsForwardSol` `ν` (statement `forward_dominate` of ENDGAME E7), via the route prescribed by the orchestrator:
regularised drift, Lipschitz killed semigroup, Liouville duality, Dynkin for the dual process, mollification in `z`, convex cut-off, `weak_timedep`.
Scratch file: `scratch/blueprint/Forward.lean` (namespace `VPFPChaos.Blueprint.Forward`; imports the scratch file `Endgame` (olean written), the library `Infra/ODE/Measurability` (`regSol`, `forceReg`, `lt_lifetime_of_sep`, `solOf_eq_regSol`), `Infra/Wiener/MaxBound`, and Part A `Infra/Flow/Liouville`; compiles with `LEAN_PATH=$LEAN_PATH:$PWD/scratch/blueprint`; `sorry` only). Every statement below is copied from it (`weak_timedep` from `Endgame.lean`).
Conventions: `c = √(2σ)`; `Φ^w_r(z) = regSol c (forceReg I N ρ) w z r` (library `Infra/ODE/RegFlow`: noise increments `w_i(t) - w_i(0)`, defined for all `z` and times, `regSol_dist_le`: Lipschitz in `z` and `w`); `R(x,v) = (x,-v)`; `𝒟 = domainConfig` (`univ` for `whole`, `cell^N × ℝ^{3N}` for the torus); `K(δ,R)`, `Kop` the closed/open sets of pairwise separation `δ` and velocities `≤ R`.

## 0. The route, step by step, with the checks requested

**(a) Regularised drift.** On `V ⊂ K(1/(4n), n+2)` pair distances are `≥ 1/(4n)`; `ρ := 1/(8n)`; `forceReg I N ρ` (library: `regKernel`, bounded, Lipschitz `L_f` (`forceReg_lipschitz`), periodic, depends on positions only (`forceReg_congr_pos`), `= force` where pair distances `> ρ` (`forceReg_eq_force`)). The process `Φ^w` is defined for all times; `regSol_isParticleSol`, `lt_lifetime_of_sep`, `solOf_eq_regSol` identify it with the true solution while it stays separated (`Phi_eq_solAt`, both directions). Checked: `w_i(0) = 0` is only needed for this identification (`W`-a.s.).

**(b) The killed semigroup.** `Pk` (`P_r ψ(z) = E[ψ(Φ_r z)e^{-j∫η}]`): bounded by `sup ψ`, `≥ 0`, Lipschitz in `z` uniformly in `r ≤ t` (the noise cancels in `Φ_r z - Φ_r z'`: `regSol_dist_le` with `D = 0`), jointly continuous (`Pk_props`). Checked: `η` must be globally Lipschitz (smooth, constant outside a set compact modulo the lattice: true).

**(c) Duality.** For fixed `w`, with `Y = X - ∫c w`, `U = V - c(w - w(0))`: `Y' = U`, `U' = F̃(Y + C(t))`, i.e. `hamField G` of Part A, `G(t,y) = F̃(y + C(t))` jointly continuous, uniformly Lipschitz in `y`. Part A's `hamFlow_measurePreserving` (Lie-Trotter shears, `A.I2.4`; **no differentiation**) gives `Φ^w_r` Lebesgue preserving (`Phi_measurePreserving`).
The inverse is `R Φ^{w̃}_r R` with `w̃_i(s) = w_i(r) - w_i(r-s)` for `s ≤ r` (continued by `w_i(s) - w_i(0)` after `r`: the version constant after `r` is not Brownian on `[0,∞)`) (`Phi_reverse`; verified: `X̃(s) = X(r-s)`, `Ṽ(s) = -V(r-s)` satisfy the same integral equations, the force depends on positions only), `w̃` is again Brownian (`wiener_rev`: covariance `min(s,s')`, a *new small lemma*, not in the library). Hence `duality`: `∫(P_rψ)χ = ∫ψ(y)P^{η∘R}_r(χ∘R)(Ry)dy`, the killing along the reversed trajectory being `η∘R` (`Phi_reverse`, `b = r - a`). Checked: `η` is not required to be `R`-invariant; `η∘R` appears consistently in `Pk_weak` and disappears after the second application of `duality` (`(η∘R)(Ry) = η(y)`).
*Torus.* `Φ^w` commutes with lattice translations of each position (periodic force, uniqueness), and `Phi_cell_invariant` (unfolding: `∑_n θ(Φ^{-1}y - n) = 1`) transfers the volume preservation of `ℝ^{6N}` to `𝒟 = cell^N × ℝ^{3N}` for periodic bounded `g` with velocity support in a ball. For `whole`, `ψ` must also be integrable (position support): `hint`, `hψint`.

**(d) Dynkin for the dual process.** `Pk_weak`: `∫(P_rψ)χ - ∫ψχ = ∫_0^r∫(P_aψ)(𝓛̃*χ - jηχ)`, with `𝓛̃*χ = ∑[-v·∇_xχ - F̃·∇_vχ + σΔ_vχ]` (`genAdj`; `F̃` independent of `v`: no divergence term; `[𝓛̃(χ∘R)]∘R = 𝓛̃*χ`). Proof by `dynkin_killed` (DYNKIN D8, finite initial measure `(ψ∘R)dy|_𝒟`, linear in `ν`; `StoppedSys` from `stoppedSys_of_regProcess`; velocities unbounded: stop at the hitting time of `{|V| ≥ M}`, let `M → ∞`, dominated convergence because `χ`, `𝓛̃χ` are bounded and the killing factor `≤ 1`; same device as LIMIT `onePath_marginals_weak`) and `duality` twice. Checked: only `χ ∈ IsSmoothTest` (smooth, periodic, velocity support) is needed, because the *regularised* process is global (no collision-avoidance).

**(e) Mollification.** `mollify_backward`: `u^ε = U * m` is smooth in `z`, `C¹` in `r`, with `∂_r u^ε = 𝓛̃u^ε - j(ηU)*m + e`, `|e| ≤ C_cε`. The commutators `∫U(y)(y_v - z_v)·(∇_xm)(z-y)dy` and `∫U(y)(F̃(y_x) - F̃(z_x))·(∇_vm)(z-y)dy` are bounded by *difference quotients* of `U` (`y_v - z_v` does not depend on `y_x`; `F̃(y_x)` does not depend on `y_v`) by `L_u ε`, `L_fL_uε`: **no weak derivatives of the Lipschitz function `U` are used** (this is where the structure `X' = V`, `V' = F̃(X)` matters; with a velocity dependent drift the commutator would not be small). `σΔ_v` falls on `m`. Checked: the integrand in `a` is continuous (dominated convergence), so `u^ε` is `C¹` in `r` and the identity holds pointwise; torus: periodised mollifier, `ε < 1/2`.

**(f) Convex cut-off and the limits.** `w = φ_δ(u^ε)`; `(∂_s + 𝓛̃)u^ε = j(ηU)*m - e ≥ -C_cε` (`s = t - r`); `(∂_s + 𝓛̃)w = φ'(∂_s + 𝓛̃)u^ε + σφ''|∇_vu^ε|² ≥ -C_cε`. Support: `w ≠ 0 ⟹ u^ε > δ ⟹ ∃ y ∈ B_ε(z): U(y) > δ ⟹ y ∈ V` (`Pk_small_off`, `j ≥ j_0(δ)`) `⟹ z ∈ V + B_ε`, uniformly in `s`; there `𝓛̃ = 𝓛` and the pair distances are `≥ 1/(8n)`, velocities `≤ n+3`: the uniform `δ, R` of `weak_timedep`. `forward_test_inequality`: `ν_t(ψ) ≥ ν_t(w_t) ≥ μ(w_0) - C_cεt` and the limits `ε → 0`, `δ → 0`, `n → ∞` (exhaustion).

**Uniform smallness off `V` with unbounded velocities (`Pk_small_off`).** The worry: `z ∉ V` may have `|v|` arbitrarily large. Checked and true: to reach `supp ψ ∪ {η < 1} ⊂ U` (velocities `≤ n+1`) within time `τ` a path from `z ∉ V` must travel sup-distance `≥ d_0 = 1/(16n)`: either the velocity changes by `≥ d_0/2` (drift `≤ τB_F`, so the Brownian oscillation `≥ d_0/(4c)`, probability `≤ NCe^{-c'/τ}` uniformly in `z`, `wiener_osc_tail_uniform`), or the velocity stays within `d_0/2` of its initial value, in which case entering `U` forces `|v(0)| ≤ n + 2` and the position moves by `≤ τ(n+2) < d_0/2`. Fast particles cannot slow down. Then `P_rψ ≤ B(W(osc) + e^{-jτ})`, `τ` small first, `j` large second: `j_0` depends on `(n, t, δ, B, N, σ, B_F)` only.

**Real problems found: none.** Two things the orchestrator's sketch leaves implicit and that need a statement: (1) `wiener_rev` (time reversal of the Wiener measure), (2) the unfolding lemma on the torus (`Phi_cell_invariant`). Neither changes the route. One place where the route *would* fail with a velocity dependent drift: the mollification commutator (e); with the actual structure it is `O(ε)`. If `Pk_weak` were not available for non-`C_c^∞` reasons, the repair is to prove it for `χ ∈ C_c^∞` only (that is what is stated).

### Torus audit

Every integral over configurations is over `𝒟 = domainConfig` (`univ`, resp. `cell^N × ℝ^{3N}`), with periodic functions. `Phi_cell_invariant` is the only place where a lift is used (unfolding); `Pk`, `Pk_weak`, `duality`, `mollify_backward` use periodic `ψ, η, χ, U`. The sets `Kcl`, `Kop` are periodic (quantified over `y ∈ periods`); `d_0` is computed in the sup metric on `Config N`, which is the lifted metric. `ν_s`, `μ` are carried by `𝒟` (`IsForwardSol.carried`).

### Default values

`regSol` is a total function (uses `solODE` via `Classical.epsilon`, specified by `solODE_spec` since the force is Lipschitz); `solAt` junk value only at `t ≥ lifetime` and `Phi_eq_solAt` uses it only with `t < lifetime`; Bochner integrals are over bounded integrable functions (hypotheses `hint`, `hψint`, bounds); `Pk` is `0`-valued if non-integrable, excluded by boundedness and measurability of `(w,z) ↦ ψ(Φ^w_r z)` (`regSol_continuous`, `regPath_continuous`); `∫_a` over `0..r` with `toNNReal`.

## 1. Definitions

```lean
/-- The regularised flow for the noise path `w`: `r ↦ regSol (√(2σ)) (forceReg ρ) w z r` (library: `Infra/ODE/RegFlow`; defined for all `z`, all times, globally Lipschitz in `z`). -/
noncomputable def Phi (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0) (z : Config N) : Config N :=
  VPFPChaos.regSol (Real.sqrt (2 * I.σ)) (VPFPChaos.forceReg I N ρ) w z r

```

```lean
/-- The velocity flip `R(x,v) = (x,-v)`. -/
def flipV {N : ℕ} (z : Config N) : Config N := fun i => ((z i).1, -(z i).2)

```

```lean
/-- The time reversed noise on `[0,r]`, continued by the original increments after `r`: `w̃_i(s) = w_i(max r s) - w_i(r - s)` (truncated subtraction), i.e. `w_i(r) - w_i(r-s)` for `s ≤ r` and `w_i(s) - w_i(0)` for `s ≥ r`. A Brownian motion again (`wiener_rev`); the version constant after `r` is not. -/
noncomputable def revNoise (r : ℝ≥0) (w : Fin N → C(ℝ≥0, Pos)) : Fin N → C(ℝ≥0, Pos) :=
  fun i => ⟨fun s => w i (max r s) - w i (r - s),
    ((w i).continuous.comp (continuous_const.max continuous_id)).sub
      ((w i).continuous.comp (continuous_const.sub continuous_id))⟩

```

```lean
/-- The killed semigroup of the regularised process: `P_r ψ (z) = E[ψ(Z_r(z)) exp(-j ∫_0^r η(Z_a(z)) da)]` (noise `W^{⊗N}`). -/
noncomputable def Pk (W : Measure C(ℝ≥0, Pos)) (j : ℝ) (η ψ : Config N → ℝ) (r : ℝ≥0) (z : Config N) : ℝ :=
  ∫ w, ψ (Phi I N ρ w r z) * Real.exp (-(j * ∫ a in (0 : ℝ)..(r : ℝ), η (Phi I N ρ w a.toNNReal z)))
    ∂(Measure.pi fun _ : Fin N => W)

```

```lean
/-- The generator of the regularised process, `𝓛̃ψ = ∑_i [v_i·∇_{x_i}ψ + F̃_i(x)·∇_{v_i}ψ + σΔ_{v_i}ψ]` (`genK` of DYNKIN with the drift `forceReg`). It equals `configGen` where all pair distances exceed `ρ` (`forceReg_eq_force`). -/
noncomputable def genReg (ψ : Config N → ℝ) (z : Config N) : ℝ :=
  VPFPChaos.Blueprint.genK I.σ ψ z (VPFPChaos.forceReg I N ρ z)

```

```lean
/-- The formal adjoint `𝓛̃*χ = ∑_i [-v_i·∇_{x_i}χ - F̃_i(x)·∇_{v_i}χ + σΔ_{v_i}χ]` (`F̃` does not depend on `v`: no divergence term). -/
noncomputable def genAdj (χ : Config N → ℝ) (z : Config N) : ℝ :=
  ∑ i : Fin N, (-inner ℝ (z i).2 (gradient (fun x => χ (Function.update z i (x, (z i).2))) (z i).1)
    - inner ℝ (VPFPChaos.forceReg I N ρ z i) (gradient (fun v => χ (Function.update z i ((z i).1, v))) (z i).2)
    + I.σ * Laplacian.laplacian (fun v => χ (Function.update z i ((z i).1, v))) (z i).2)

```

```lean
/-- The set `K(δ, R)`: pairwise distances `≥ δ` (modulo the lattice), velocities `≤ R`, and positions `≤ R` for `geom = whole`. Closed; periodic. The exhaustion of `𝒪` is `K(1/n, n)`. -/
def Kcl (δ R : ℝ) : Set (Config N) :=
  {z | (∀ i j, i ≠ j → ∀ y ∈ I.geom.periods, δ ≤ ‖(z i).1 - (z j).1 - y‖) ∧ (∀ i, ‖(z i).2‖ ≤ R) ∧
    (I.geom = Geometry.whole → ∀ i, ‖(z i).1‖ ≤ R)}

```

```lean
/-- The open version (strict inequalities). -/
def Kop (δ R : ℝ) : Set (Config N) :=
  {z | (∀ i j, i ≠ j → ∀ y ∈ I.geom.periods, δ < ‖(z i).1 - (z j).1 - y‖) ∧ (∀ i, ‖(z i).2‖ < R) ∧
    (I.geom = Geometry.whole → ∀ i, ‖(z i).1‖ < R)}

```

## 2. F1-F3: the killed semigroup (regularity, Liouville, duality)

```lean
/-- **F1. Regularity of the killed semigroup** (step (b)). For `ψ`, `η` bounded Lipschitz, `0 ≤ η ≤ 1`, `j ≥ 0`, `t ≥ 0`: `P_r ψ` is bounded by `sup|ψ|` (and `≥ 0` if `ψ ≥ 0`), `P_0 ψ = ψ`, Lipschitz in `z` uniformly in `r ≤ t`, and `(r,z) ↦ P_r ψ(z)` is jointly continuous on `[0,t] × Config N`.
Proof. `regSol_dist_le` (library: for the same noise `w`, `dist(Φ_a z, Φ_a z') ≤ e^{(1+L)a}dist(z,z')` since the noise cancels in the difference, `D = 0`; `L` the Lipschitz constant of `forceReg`, `forceReg_lipschitz`), so for each `w`:
`|ψ(Φ_r z)e^{-jI_r(z)} - ψ(Φ_r z')e^{-jI_r(z')}| ≤ [Lψ + ‖ψ‖_∞ j t Lη] e^{(1+L)t}dist(z,z')` (`|e^{-a} - e^{-b}| ≤ |a - b|` for `a,b ≥ 0`); integrate in `w`. Continuity in `r`: `regSol_continuous` and dominated convergence (everything bounded by `‖ψ‖_∞`); joint continuity from Lipschitz in `z` uniformly and continuity in `r` for fixed `z`.
Torus: `ψ`, `η` periodic gives `P_r ψ` periodic (`Phi_periodic`). Size 60-90 lines. -/
theorem Pk_props (hρ : 0 < ρ) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (j : ℝ) (hj : 0 ≤ j) (η ψ : Config N → ℝ)
    (hη : ∃ L : ℝ≥0, LipschitzWith L η) (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) (hψ : ∃ L : ℝ≥0, LipschitzWith L ψ) (B : ℝ)
    (hψB : ∀ z, |ψ z| ≤ B) (t : ℝ≥0) :
    (∀ z, Pk I N ρ W j η ψ 0 z = ψ z) ∧ (∀ r z, |Pk I N ρ W j η ψ r z| ≤ B) ∧
    (∀ r z, (∀ z', 0 ≤ ψ z') → 0 ≤ Pk I N ρ W j η ψ r z) ∧
    (∃ Lu : ℝ≥0, ∀ r : ℝ≥0, r ≤ t → LipschitzWith Lu (Pk I N ρ W j η ψ r)) ∧
    ContinuousOn (fun q : ℝ × Config N => Pk I N ρ W j η ψ q.1.toNNReal q.2) (Icc (0 : ℝ) t ×ˢ univ) := by sorry
```

```lean
/-- **F2a. The flow preserves Lebesgue measure** (step (c); Liouville without differentiating the flow). For every noise path `w` and `r ≥ 0`, `Φ^w_r` is a measure preserving map of `Config N` (`volume`), a bijection, and equivariant under the lattice translations of each position (the force is periodic).
Proof. With `C(t) = √(2σ)∫_0^t w` and `Y = X - C(t)`, `U = V - √(2σ)(w(t) - w(0))`, the shifted system is `Y' = U`, `U' = F̃(Y + C(t)) =: G(t,Y)`, i.e. `hamField G` of Part A with `G` jointly continuous and uniformly Lipschitz in `Y` (`forceReg_lipschitz`); `hamFlow_measurePreserving` (Part A, `Infra/Flow/Liouville`, via Lie-Trotter shears, `A.I2.4`) gives that the flow `φ_{r,0}` preserves `volume` on `Pos^N × Pos^N`;
`Φ^w_r = (translation by `(C(r), √(2σ)(w(r)-w(0)))`) ∘ φ_{r,0}` after the identification `Config N ≃ Pos^N × Pos^N` (`measurePreserving_arrowProdEquivProdArrow`, as in `particleFlow_measurePreserving`). Bijectivity from `Phi_inverse`. Size 60-100 lines (the conjugation is the 40 lines of `particleFlow_measurePreserving`, with a time-dependent `G`). -/
theorem Phi_measurePreserving (hρ : 0 < ρ) (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0) :
    MeasurePreserving (Phi I N ρ w r) (volume : Measure (Config N)) volume := by sorry
```

```lean
/-- **F2b. The inverse is the reversed flow** (step (c)): `Φ^w_r{}^{-1} = R ∘ Φ^{w̃}_r ∘ R`, `w̃ = revNoise r w`, and more precisely the whole trajectory is reversed: `Φ^w_a(z) = R Φ^{w̃}_{r-a}(R Φ^w_r(z))`, `a ≤ r`.
Proof. `Z̃(s) := R Φ^w_{r-s}(z)` satisfies, for `s ∈ [0,r]`, `X̃(s) = X(r-s) = X̃(0) + ∫_0^s Ṽ`, `Ṽ(s) = -V(r-s) = Ṽ(0) + ∫_0^s F̃(X̃) + √(2σ)(w̃(s) - w̃(0))` (substitute `u = r - a` in the integral equations of `regSol_position`, `regSol_velocity`; `F̃` depends on positions only, `regSol_velocity` needs `hpos`, `forceReg_congr_pos`);
uniqueness on `[0,r]` of the regularised system (Gronwall: `shifted_eq_solODE`, library) gives `Z̃ = Φ^{w̃}(R Φ^w_r z)`. Size 40-70 lines. -/
theorem Phi_reverse (hρ : 0 < ρ) (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0) (z : Config N) (a : ℝ≥0) (ha : a ≤ r) :
    Phi I N ρ w a z = flipV (Phi I N ρ (revNoise N r w) (r - a) (flipV (Phi I N ρ w r z))) := by sorry
```

```lean
/-- **F2c. Periodic equivariance and the unfolding lemma (torus)** (gap-free; not in the paper). On the torus `Φ^w_r(z + (n,0)) = Φ^w_r(z) + (n,0)` for `n` in the lattice (uniqueness: `forceReg` is periodic, `RegKernel.periodic`), and for a bounded measurable `g` periodic in each position with velocity support in a ball,
`∫_{domainConfig} g(Φ^w_r z) dz = ∫_{domainConfig} g(z) dz`.
Proof (unfolding). `domainConfig = cell^N × ℝ^{3N}`; let `θ = 1_{cell^N}`. `∫_{ℝ^{6N}} (gθ)∘Φ` is `∫ g(y)θ(Φ^{-1}y)dy` (Phi_measurePreserving + bijectivity); the periodised `∑_n θ(Φ^{-1}(y) - n) = 1` and equivariance `Φ^{-1}(y - n) = Φ^{-1}(y) - n` give, after folding the `y`-integral onto the cell using the periodicity of `g`, `∫_{cell^N × ℝ^{3N}} g`. (The lattice sum is finite on the support of `g` in velocity since `Φ` is Lipschitz.) Size 60-100 lines.
For `geom = whole` it is `Phi_measurePreserving` itself (`domainConfig = univ`). -/
theorem Phi_cell_invariant (hρ : 0 < ρ) (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0) (g : Config N → ℝ) (hg : Measurable g)
    (hper : IsPeriodicConfig I.geom N g) (hb : ∃ B, ∀ z, |g z| ≤ B) (hR : ∃ R : ℝ, ∀ z, (∃ i, R < ‖(z i).2‖) → g z = 0)
    (hint : Integrable g (volume.restrict (domainConfig I.geom N))) :
    ∫ z in domainConfig I.geom N, g (Phi I N ρ w r z) = ∫ z in domainConfig I.geom N, g z := by sorry
```

```lean
/-- **F2d. Time reversal preserves the Wiener measure** (new, small; not in the library). `(W^{⊗N}).map (revNoise r) = W^{⊗N}`: for `s ≤ r` the process `w(r) - w(r - s)` has the same finite dimensional laws as `w` (centred Gaussian with covariance `min(s,s')`: `Cov = r - (r-s) - (r-s') + min(r-s,r-s') = min(s,s')`), for `s ≥ r` it is `w(s) - w(0)`, whose increments after `r` are independent of `w|_{[0,r]}` (covariance for `s ≤ r ≤ s'`: `s`), and a probability on `C(ℝ≥0, Pos)` is determined by its finite dimensional laws (`Measure.ext_of_generateFrom_of_iUnion`-type; or via `IsWienerMeasure`: coordinates are independent Brownian motions; characterise by independent stationary Gaussian increments).
Size 50-90 lines. -/
theorem wiener_rev (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (r : ℝ≥0) :
    (Measure.pi fun _ : Fin N => W).map (revNoise N r) = Measure.pi fun _ : Fin N => W := by sorry
```

```lean
/-- **F3. Duality** (step (c)). For `ψ` bounded measurable with velocity support in a ball and `χ` bounded measurable, both periodic (torus), `ψ` integrable on `domainConfig` (automatic on the torus; for `whole` it asks a position support too), `η` bounded measurable,
`∫_𝒟 (P_r ψ) χ dz = ∫_𝒟 ψ(y) · P^{ηR}_r(χ∘R)(Ry) dy`, `𝒟 = domainConfig`, where `P^{ηR}` is the killed semigroup with killing function `η∘R`.
Proof. Fubini (`|ψ(Φ z)χ(z)| ≤ ‖χ‖_∞|ψ(Φ z)|`, `∫|ψ∘Φ| = ∫|ψ|` by `Phi_cell_invariant`); for each `w` change variables `y = Φ^w_r z` (`Phi_cell_invariant` with the bijection `Phi_reverse`: `z = RΦ^{w̃}_rR y`); the killing integral along the trajectory is `∫_0^r η(Φ^w_a z)da = ∫_0^r (η∘R)(Φ^{w̃}_{b}(Ry))db` (`Phi_reverse`, `b = r - a`); the law of `w̃` is `W^{⊗N}` (`wiener_rev`). 10-20 lines on top of F2. -/
theorem duality (hρ : 0 < ρ) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (j : ℝ) (η ψ χ : Config N → ℝ)
    (hηm : Measurable η) (hηb : ∃ B, ∀ z, |η z| ≤ B) (hψm : Measurable ψ) (hψb : ∃ B, ∀ z, |ψ z| ≤ B)
    (hψR : ∃ R : ℝ, ∀ z, (∃ i, R < ‖(z i).2‖) → ψ z = 0) (hψp : IsPeriodicConfig I.geom N ψ)
    (hψint : Integrable ψ (volume.restrict (domainConfig I.geom N)))
    (hχm : Measurable χ) (hχb : ∃ B, ∀ z, |χ z| ≤ B) (hχp : IsPeriodicConfig I.geom N χ) (r : ℝ≥0) :
    ∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ r z * χ z
      = ∫ y in domainConfig I.geom N, ψ y * Pk I N ρ W j (fun z => η (flipV z)) (fun z => χ (flipV z)) r (flipV y) := by sorry
```

## 3. F4-F6: weak backward equation, mollification, cut-off

```lean
/-- Smooth test functions for the dual equation: smooth, periodic (torus), velocities in a ball (and positions in a ball for `whole`); **no** condition at collisions (the regularised process is global). -/
def IsSmoothTest (G : Geometry) (N : ℕ) (χ : Config N → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ IsPeriodicConfig G N χ ∧ (∃ R : ℝ, ∀ z : Config N, (∃ i : Fin N, R < ‖(z i).2‖) → χ z = 0) ∧
    (G = Geometry.whole → ∃ R : ℝ, ∀ z : Config N, (∃ i : Fin N, R < ‖(z i).1‖) → χ z = 0)

```

```lean
/-- **F4. The weak backward equation of the killed semigroup** (step (d); the *only* PDE input; no differentiation of the flow). For `ψ ≥ 0` bounded measurable (velocity support in a ball, periodic), `η` bounded measurable periodic, `j ≥ 0`, `χ` smooth test, `r ≥ 0`:
`∫_𝒟 (P_rψ) χ - ∫_𝒟 ψχ = ∫_0^r ∫_𝒟 (P_aψ)(𝓛̃*χ - jηχ) da`.
Proof. By `duality`, `∫(P_aψ)g = ∫ψ(y)P^{ηR}_a(g∘R)(Ry)dy` for each bounded `g`; so with `ν_0 := (ψ∘R)dy|_𝒟` (a finite measure on the sample space of the dual process, normalised, DYNKIN D8 is linear in `ν`), `Z̃_a(y') = Φ^{w̃}_a(y')`, the regularised process started at `y' = Ry` with noise `w̃` (law `W^{⊗N}`, `wiener_rev`): `dynkin_killed` (DYNKIN D8/D9; `StoppedSys` from `stoppedSys_of_regProcess`, `ζ_M` the hitting time of `{|V| ≥ M}`, then `M → ∞` by dominated convergence since `χ`, `𝓛̃χ` are bounded and the killing factor is `≤ 1`) applied to `χ∘R` with rate `c = j η∘R` gives
`E[e^{-A_r}(χ∘R)(Z̃_r)] - (χ∘R)(Ry) = E ∫_0^r e^{-A_a}[𝓛̃(χ∘R) - j(η∘R)(χ∘R)](Z̃_a) da` pointwise in the initial law; integrate against `ψ(y)dy`, use `duality` once more for each `a` with `g = [𝓛̃(χ∘R) - j(η∘R)(χ∘R)]∘R`, and the identity `[𝓛̃(χ∘R)]∘R = 𝓛̃*χ` (`genAdj_eq`: `∇_x(χ∘R) = (∇_xχ)∘R`, `∇_v(χ∘R) = -(∇_vχ)∘R`, `Δ_v` unchanged; and `F̃` independent of `v`). Fubini in `(a, w, y)`: bounded integrands, finite measure. Size 100-160 lines. -/
theorem Pk_weak (hρ : 0 < ρ) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (j : ℝ) (hj : 0 ≤ j) (η ψ χ : Config N → ℝ)
    (hηm : Measurable η) (hηb : ∃ B, ∀ z, |η z| ≤ B) (hηp : IsPeriodicConfig I.geom N η) (hψm : Measurable ψ) (hψb : ∃ B, ∀ z, |ψ z| ≤ B)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψR : ∃ R : ℝ, ∀ z, (∃ i, R < ‖(z i).2‖) → ψ z = 0) (hψp : IsPeriodicConfig I.geom N ψ)
    (hψint : Integrable ψ (volume.restrict (domainConfig I.geom N)))
    (hχ : IsSmoothTest I.geom N χ) (r : ℝ≥0) :
    (∫ z in domainConfig I.geom N, Pk I N ρ W j η ψ r z * χ z) - ∫ z in domainConfig I.geom N, ψ z * χ z
      = ∫ a in (0 : ℝ)..(r : ℝ), ∫ z in domainConfig I.geom N,
          Pk I N ρ W j η ψ a.toNNReal z * (genAdj I N ρ χ z - j * η z * χ z) := by sorry
```

```lean
/-- A mollifier on `Config N` (`ε`-supported, smooth, nonnegative, integral one). -/
def IsMollifier (ε : ℝ) (m : Config N → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) m ∧ (∀ z, 0 ≤ m z) ∧ (∀ z, ε ≤ ‖z‖ → m z = 0) ∧ ∫ z, m z = 1

```

```lean
/-- The convolution `(V * m)(z) = ∫ V(z - y) m(y) dy` (of a bounded periodic function: a function of `z`). -/
noncomputable def conv (m : Config N → ℝ) (V : Config N → ℝ) (z : Config N) : ℝ := ∫ y, V (z - y) * m y

```

```lean
/-- **F5. Mollification of the weak backward equation** (step (e)). Let `U : ℝ → Config N → ℝ` be bounded, periodic, jointly continuous on `[0,t] × Config N`, `L_u`-Lipschitz in `z` for each `r ∈ [0,t]`, and satisfy the weak backward equation of F4 (all smooth tests `χ`, `r ≤ t`) with initial value `ψ` (`Pk` does, by `Pk_props`, `Pk_weak`), rate `jη`, drift `F̃ = forceReg ρ` which is `L_f`-Lipschitz.
Then for a mollifier `m` supported in `B_ε`, `u^ε := U * m` is smooth in `z`, `C¹` in `r` on `[0,t]` with a jointly continuous derivative `du`, `𝓛̃u^ε` is jointly continuous, and
`du^ε(r,z) = 𝓛̃ u^ε(r,z) - j (ηU * m)(z) + e(r,z)`, `|e(r,z)| ≤ C_c ε`, `C_c` depending only on `N, L_f, L_u` (not on `ε, j, t`).
Proof. Apply the weak equation with the test function `χ_z(y) = m(z - y)` (on the torus the periodised mollifier; `ε < 1/2`, unfolding as in `Phi_cell_invariant`): `u^ε(r,z) - ψ*m(z) = ∫_0^r ∫U(a,y)[𝓛̃*_y m(z-y) - jη(y)m(z-y)]dy da`. The `σΔ_v` part is `σ Δ_v u^ε(a,z)` (derivatives fall on `m`); the `-v·∇_x` and `-F̃·∇_v` parts differ from `z_v·∇_xu^ε` and `F̃(z)·∇_vu^ε` by the commutators
`E_1 = ∫U(a,y)(y_v - z_v)·(∇_xm)(z-y)dy`, `E_2 = ∫U(a,y)(F̃(y_x) - F̃(z_x))·(∇_vm)(z-y)dy` (signs aside), which are `O(ε L_u)`, `O(ε L_f L_u)`: *difference quotients*: since `y_v - z_v` does not depend on `y_x`, `∫U(y)g(y)(∂_{x_k}m)(z-y)dy = lim_{h→0}∫m(z-y')g(y')(U(y'+he_k)-U(y'))/h dy'`, bounded by `L_u ∫m|g| ≤ L_u ε` (no weak derivatives of `U`); same for `E_2` with `∂_{v_k}` (`F̃` independent of `y_v`). The integrand in `a` is continuous (dominated convergence), so `u^ε` is `C¹` in `r` and the identity holds pointwise. Size 100-160 lines. -/
theorem mollify_backward (hρ : 0 < ρ) (W : Measure C(ℝ≥0, Pos)) (j : ℝ) (hj : 0 ≤ j) (η ψ : Config N → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hηc : Continuous η) (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) (hηp : IsPeriodicConfig I.geom N η)
    (U : ℝ → Config N → ℝ) (Lf Lu : ℝ≥0) (hLf : LipschitzWith Lf (VPFPChaos.forceReg I N ρ))
    (hUb : ∃ B, ∀ r z, |U r z| ≤ B) (hUp : ∀ r, IsPeriodicConfig I.geom N (U r))
    (hUc : ContinuousOn (fun q : ℝ × Config N => U q.1 q.2) (Icc 0 t ×ˢ univ)) (hUL : ∀ r ∈ Icc (0 : ℝ) t, LipschitzWith Lu (U r))
    (hU0 : ∀ z, U 0 z = ψ z)
    (hweak : ∀ χ : Config N → ℝ, IsSmoothTest I.geom N χ → ∀ r ∈ Icc (0 : ℝ) t,
      (∫ z in domainConfig I.geom N, U r z * χ z) - ∫ z in domainConfig I.geom N, ψ z * χ z
        = ∫ a in (0 : ℝ)..r, ∫ z in domainConfig I.geom N, U a z * (genAdj I N ρ χ z - j * η z * χ z)) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (ε : ℝ) (m : Config N → ℝ), 0 < ε → ε < 1 / 2 → IsMollifier ε m →
      ∃ du e : ℝ → Config N → ℝ,
        (∀ r ∈ Icc (0 : ℝ) t, ContDiff ℝ (⊤ : ℕ∞) (conv m (U r))) ∧
        (∀ z, ∀ r ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun r' => conv m (U r') z) (du r z) (Icc (0 : ℝ) t) r) ∧
        ContinuousOn (fun q : ℝ × Config N => du q.1 q.2) (Icc 0 t ×ˢ univ) ∧
        ContinuousOn (fun q : ℝ × Config N => genReg I N ρ (conv m (U q.1)) q.2) (Icc 0 t ×ˢ univ) ∧
        (∀ r ∈ Icc (0 : ℝ) t, ∀ z, du r z = genReg I N ρ (conv m (U r)) z - j * conv m (fun y => η y * U r y) z + e r z) ∧
        (∀ r z, |e r z| ≤ Cc * ε) := by sorry
```

```lean
/-- **F6. The convex cut-off** (step (f)): for `δ > 0` a smooth `φ` with `φ = 0` on `(-∞,δ]`, `0 ≤ φ' ≤ 1`, `φ'' ≥ 0`, and `y - 3δ ≤ φ(y) ≤ y` for `y ≥ 0`. (Mollify `(y - 2δ)_+` at scale `δ/2`: convex, `φ(y) ≥ (y-2δ)_+`, `φ(y) ≤ (y - 3δ/2)_+`.) 15 lines. -/
theorem exists_cutoff (δ : ℝ) (hδ : 0 < δ) : ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ y, y ≤ δ → φ y = 0) ∧
    (∀ y, 0 ≤ deriv φ y ∧ deriv φ y ≤ 1) ∧ (∀ y, 0 ≤ deriv (deriv φ) y) ∧ (∀ y, 0 ≤ y → y - 3 * δ ≤ φ y ∧ φ y ≤ y) := by sorry
```

## 4. F7-F8: smallness off `V`, identification with the true solution

```lean
/-- **F7. Uniform smallness off `V`** (step (f); velocities are unbounded, so this needs care). Let `n ≥ 1`, `ρ > 0`, `ψ ≥ 0` bounded by `B`, supported in `D = K(1/n, n)`, `η ∈ [0,1]` with `η = 1` off `U = Kop(1/(2n), n+1)`, `V = Kop(1/(4n), n+2)`. For every `δ > 0`, `t ≥ 0` there is `j_0` such that for all `j ≥ j_0`,
`r ≤ t`, `z ∉ V`: `P_rψ(z) ≤ δ`. The constant depends on `(n, t, δ, B, N, σ, sup|F̃|)` only; uniform in `z`: **fast particles cannot slow down in time `j^{-1/2}`**.
Proof. `d_0 := 1/(16 n) ≤ dist(Ū, V^c)` (a displacement `d` of every `(x_i,v_i)` changes a pairwise distance by `2d` and a velocity by `d`; the sup-metric on `Config N`; on the torus the sets are periodic). Let `τ := (d_0/(4(B_F + 1)... ))` small and `E := {osc_{[0,τ]} w̃_i < d_0/(4c)}`, `c = √(2σ)`: `W^{⊗N}(E^c) ≤ N·C e^{-d_0²/(32σ C τ)}` for the Brownian oscillation (`wiener_osc_tail_uniform`, uniform in the starting time and the path, three coordinates). On `E`, for `s ≤ τ`: `|V_i(s) - V_i(0)| ≤ τ B_F + d_0/4 < d_0/2` (velocity equation), so if `Φ_s(z)` enters `Ū` at some `s ≤ τ` (`|V_i(s)| ≤ n+1`) then `|V_i(0)| ≤ n + 1 + d_0/2`, hence `|X_i(s) - X_i(0)| ≤ s(n + 2) < d_0/2`
for `τ ≤ d_0/(2(n+2))`; so the sup distance `dist(Φ_s z, z) < d_0` and `Φ_s z ∈ Ū` forces `z ∈ V`, a contradiction. Hence on `E`, `Φ_s z ∉ Ū ⊇ supp ψ ∪ {η < 1}` for `s ≤ τ`: if `r ≤ τ` then `ψ(Φ_r z) = 0`; if `r > τ` the killing factor is `≤ e^{-jτ}`. So `P_rψ(z) ≤ B(W(E^c) + e^{-jτ})`; `τ` is fixed, `j → ∞` makes `e^{-jτ}` small, and `W(E^c)` is made `≤ δ/(2B)` by taking `τ` smaller (`τ` is a free parameter, `W(E^c) ≤ N C e^{-c'/τ} → 0`).
Size 80-120 lines. -/
theorem Pk_small_off (ρ : ℝ) (hρ : 0 < ρ) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (n : ℕ) (hn : 1 ≤ n) (η ψ : Config N → ℝ) (B : ℝ)
    (hηc : Continuous η) (hψc : Continuous ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψB : ∀ z, ψ z ≤ B) (hψD : ∀ z, ψ z ≠ 0 → z ∈ Kcl I N (1 / (n : ℝ)) n)
    (hη : ∀ z, 0 ≤ η z ∧ η z ≤ 1) (hηU : ∀ z, z ∉ Kop I N (1 / (2 * (n : ℝ))) ((n : ℝ) + 1) → η z = 1) (t : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ j0 : ℝ, ∀ j : ℝ, j0 ≤ j → ∀ r : ℝ≥0, r ≤ t → ∀ z : Config N, z ∉ Kop I N (1 / (4 * (n : ℝ))) ((n : ℝ) + 2) →
      Pk I N ρ W j η ψ r z ≤ δ := by sorry
```

```lean
/-- **F8. The regularised flow is the true solution while it stays in `K(1/n, n)`** (deterministic; library `lt_lifetime_of_sep`, `solOf_eq_regSol`). For `0 < ρ ≤ 1/(2n)` hmm `ρ < 1/n`, a path `w` with `w_i(0) = 0`, `z ∈ Config N`, `t ≥ 0`:
`(∀ s ≤ t, Φ^w_s z ∈ K(1/n, n)) → t < lifetime ∧ ∀ s ≤ t, solAt s = Φ^w_s z`, and conversely
`(t < lifetime ∧ ∀ s ≤ t, solAt s ∈ K(1/n, n)) → ∀ s ≤ t, Φ^w_s z = solAt s`. (`K(1/n,n)` has pair distances `≥ 1/n > ρ`, so `forceReg = force` there: `forceReg_eq_force`.) -/
theorem Phi_eq_solAt (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (hn : 1 ≤ n) (hρn : ρ < 1 / (n : ℝ)) (w : Fin N → C(ℝ≥0, Pos)) (hw0 : ∀ i, w i 0 = 0)
    (z : Config N) (t : ℝ≥0) :
    ((∀ s : ℝ≥0, s ≤ t → Phi I N ρ w s z ∈ Kcl I N (1 / (n : ℝ)) n) →
        (t : ℝ≥0∞) < lifetime I w z ∧ ∀ s : ℝ≥0, s ≤ t → VPFPChaos.Blueprint.Stops.solAt I w z s = Phi I N ρ w s z) ∧
    (((t : ℝ≥0∞) < lifetime I w z ∧ ∀ s : ℝ≥0, s ≤ t → VPFPChaos.Blueprint.Stops.solAt I w z s ∈ Kcl I N (1 / (n : ℝ)) n) →
        ∀ s : ℝ≥0, s ≤ t → Phi I N ρ w s z = VPFPChaos.Blueprint.Stops.solAt I w z s) := by sorry
```

## 5. The time-dependent weak form (ENDGAME, corrected)

```lean
/-- **Weak formulation with time dependent test functions** (gap G-E4; the paper uses it silently: "testing gives"). Let `ν` be a probability solution (`IsForwardSol`) and `w : ℝ → Config N → ℝ` with
* `w s ∈ IsForwardTest` for every `s ∈ [0,T]`, **with `δ` and `R` uniform in `s`** (`hunif`: supports at distance `≥ δ` from the collisions, velocities `≤ R`, positions `≤ R` if `geom = whole`; without uniformity `K·∇_v w` can be unbounded as the supports approach the collisions and the statement is false),
* `s ↦ w s z` differentiable on `[0,T]` (within `Icc`) with derivative `dw s z`, for each `z`;
* `dw` and `(s,z) ↦ configGen I N (w s) z` jointly continuous on `[0,T] × Config N` (**no joint smoothness**).
Then for `t ∈ [0,T]`: `ν_t(w_t) = μ(w_0) + ∫_0^t ν_s(dw_s + 𝓛 w_s) ds`.
Proof (time mesh, no density of tensor products). For `0 ≤ s ≤ t' ≤ T` apply `weakForm` to the fixed test function `w_{t'}` at times `s` and `t'`: `ν_{t'}(w_{t'}) - ν_s(w_{t'}) = ∫_s^{t'} ν_a(𝓛 w_{t'}) da`. Also `w_{t'} - w_s = ∫_s^{t'} dw_a da` pointwise (FTC with `HasDerivWithinAt` and continuity of `dw`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`-type lemma on `Icc`), so `ν_s(w_{t'} - w_s) = ∫_s^{t'} ν_s(dw_a) da`.
Hence `ν_{t'}(w_{t'}) - ν_s(w_s) = ∫_s^{t'} ν_a(𝓛 w_{t'}) da + ∫_s^{t'} ν_s(dw_a) da`. Sum over a mesh `0 = s_0 < … < s_n = t`, `t' = s_{k+1}`, `s = s_k`: the sum equals `∑_k ∫_{s_k}^{s_{k+1}} [ν_a(𝓛 w_{s_{k+1}}) + ν_{s_k}(dw_a)] da`. The integrands converge to `ν_a(𝓛 w_a + dw_a)` uniformly in `a` as the mesh `→ 0`:
all functions `dw_a`, `𝓛w_a`, `w_a` vanish off the set `{|v_i| ≤ R, rd ≥ δ, |x_i| ≤ R (whole)}` which is compact modulo the periods, on which `dw` and `𝓛 w` are uniformly continuous (jointly continuous on a compact set; periodic in `z` on the torus); `ν_·` are probabilities. The `ν_s(dw_a)` term needs `s ↦ ν_s(dw_a)`-continuity, which comes from narrow continuity (`dw_a` is bounded continuous and periodic, `IsConfigBCF`). Size 60-100 lines. -/
theorem weak_timedep (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N)) (ν : ℝ → Measure (Config N)) (hν : IsForwardSol I T μ ν)
    (w dw : ℝ → Config N → ℝ) (hw : ∀ s ∈ Icc (0 : ℝ) T, IsForwardTest I.geom N (w s))
    (hunif : ∃ δ R : ℝ, 0 < δ ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ z : Config N, w s z ≠ 0 →
      (∀ i j : Fin N, i ≠ j → ∀ y ∈ I.geom.periods, δ ≤ ‖(z i).1 - (z j).1 - y‖) ∧ (∀ i, ‖(z i).2‖ ≤ R) ∧
        (I.geom = Geometry.whole → ∀ i, ‖(z i).1‖ ≤ R))
    (hder : ∀ z : Config N, ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s' => w s' z) (dw s z) (Icc (0 : ℝ) T) s)
    (hdw : ContinuousOn (fun q : ℝ × Config N => dw q.1 q.2) (Icc (0 : ℝ) T ×ˢ univ))
    (hL : ContinuousOn (fun q : ℝ × Config N => configGen I N (w q.1) q.2) (Icc (0 : ℝ) T ×ˢ univ))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ z, w t z ∂(ν t) = ∫ z, w 0 z ∂μ + ∫ s in (0 : ℝ)..t, ∫ z, (dw s z + configGen I N (w s) z) ∂(ν s) := by sorry
```

## 6. F9-F11: assembly

```lean
/-- **F9. The inequality for a test function** (steps (a)-(f), the limits). Let `ν` be a forward solution with initial law `μ`, `t ∈ [0,T]`, `ψ ∈ C_c^∞(𝒪)` (`IsForwardTest`), `ψ ≥ 0`. Then `E_μ[ψ(wrap Z_t) 1_{t<ξ_N}] ≤ ν_t(ψ)`.
**Order of the choices.** (1) `n` with `supp ψ ⊂ K(1/n, n)` (from the `δ, R` of `IsForwardTest`; `n ≥ 1`); `ρ := 1/(8n)` (`RegKernel`/`forceReg ρ`, `L_f`, `B_F` its Lipschitz constant and bound); `U = Kop(1/(2n), n+1)`, `V = Kop(1/(4n), n+2)`, `V' = Kop(1/(8n)+..)`: for `z ∈ V + B_{ε_0}`, `ε_0 := 1/(16 n)`, all pair distances are `≥ 1/(4n) - 2ε_0 = 1/(8n) = ρ`, so `forceReg = force` (`forceReg_eq_force`) and `genReg = configGen` there; `η` smooth, `0 ≤ η ≤ 1`, `η = 0` on `K(1/n, n)`, `η = 1` off `U` (periodic; globally Lipschitz: bounded gradient on the compact-modulo-lattice transition region).
(2) `δ > 0`, `φ_δ` (`exists_cutoff`); `j ≥ j_0(δ)` of `Pk_small_off` (`ψ ≤ B := sup ψ`).
(3) `U_j(r,z) := P_rψ(z)` (`Pk_props`: bounded, Lipschitz `L_u`, jointly continuous; `Pk_weak`: the weak backward equation); `ε ≤ ε_0`, `m` an `ε`-mollifier; `u^ε(s,z) := (U_j(t-s,·) * m)(z)` (`mollify_backward` with `r = t - s`).
(4) `w(s,z) := φ_δ(u^ε(s,z))`: smooth in `z`; `C¹` in `s` (`dw = φ_δ'(u^ε)·(-du)`); `w(s,·)` vanishes unless `u^ε(s,z) > δ`, then some `y ∈ B_ε(z)` has `U_j(t-s,y) > δ`, so `y ∈ V` (`Pk_small_off`), `z ∈ V + B_ε ⊂ K(1/(8n), n+3)` (pair distances `≥ ρ`): `δ_{test} = 1/(8n)`, `R = n+3`, **uniform in `s`**; periodic; so `hunif` and `IsForwardTest` of `weak_timedep` hold; on this set `genReg = configGen`, and `configGen(w_s)` is jointly continuous (vanishes near collisions).
(5) `(∂_s + 𝓛)w = φ_δ'(u^ε)(∂_s + 𝓛̃)u^ε + σ φ_δ''(u^ε)|∇_v u^ε|²` (chain rule, `∂_s u^ε = -du`) `≥ φ_δ'(u^ε)[j (ηU * m) - e] ≥ -C_c ε` (`mollify_backward`, `η, U ≥ 0`, `φ_δ' ∈ [0,1]`, `φ_δ'' ≥ 0`).
(6) `weak_timedep` with `w, dw`: `ν_t(w_t) ≥ μ(w_0) - C_c ε t`. Now `w_t = φ_δ(ψ * m) ≤ ψ * m` and `ν_t(ψ*m) → ν_t(ψ)` as `ε → 0` (uniform convergence, `ψ` continuous with compact support); `w_0 = φ_δ(U_j(t,·)*m) → φ_δ(U_j(t,·))` uniformly, and `φ_δ(y) ≥ y - 3δ`: `ν_t(ψ) ≥ μ(U_j(t,·)) - 3δ`, where `U_j(t, z) = P_tψ(z) ≥ E_w[ψ(Φ_t z) 1{Φ_s z ∈ K(1/n,n) ∀ s ≤ t}]` (`η = 0` on `K(1/n,n)`, `ψ ≥ 0`) `= E_w[ψ(solAt_t z) 1{t < ξ, solAt_s z ∈ K(1/n,n) ∀ s ≤ t}]` (`Phi_eq_solAt`; `w_i(0) = 0` `W`-a.s.).
(7) `δ → 0`: `ν_t(ψ) ≥ E_μ[ψ(Z_t)1{t<ξ, Z_{[0,t]} ⊂ K(1/n,n)}]`; now vary `n' ≥ n` (the same `ψ`): `K(1/n', n')↑ 𝒪^{(lifted)}` and a compact path in `𝒪` lies in some `K(1/n', n')` (monotone convergence), whence `ν_t(ψ) ≥ E_μ[ψ(Z_t)1_{t<ξ}]`; `wrapConfig` is invisible for periodic `ψ`.
Torus: `U_j, u^ε, w` are periodic; the integrals in `duality`, `Pk_weak`, `mollify_backward` are over `domainConfig = cell^N × ℝ^{3N}` (unfolding, `Phi_cell_invariant`); `μ`, `ν_s` are carried by it. Size 40-70 lines on top of F1-F8, `weak_timedep`. -/
theorem forward_test_inequality (T : ℝ≥0) (μ : Measure (Config N)) [IsProbabilityMeasure μ] (ν : ℝ → Measure (Config N))
    (hν : IsForwardSol I T μ ν) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) (ht : t ≤ T)
    (ψ : Config N → ℝ) (hψ : IsForwardTest I.geom N ψ) (hψ0 : ∀ z, 0 ≤ ψ z) :
    ∫ z, ψ z ∂(survLaw I μ W t) ≤ ∫ z, ψ z ∂(ν t) := by sorry
```

```lean
/-- **F10. From test functions to measures** (the passage in the last line of the proof of `eq:dominate`). Let `m, n` be finite measures on `Config N`, both carried by `domainConfig` (on the torus periodic tests do not see the lift: without this the statement is false), `m` carried by the open set `𝒪 = collisionFree` and `∫ψ dm ≤ ∫ψ dn` for all `ψ ≥ 0` in `IsForwardTest` (`C_c^∞(𝒪)`, periodic). Then `m ≤ n|_𝒪`.
Proof. Both are finite Borel measures on a Polish space, `𝒪` open. For a compact `K ⊂ 𝒪` (modulo the lattice) a smooth bump `ψ_k ↓ 1_K` in `IsForwardTest` (periodise on the torus: finite sum of translates of a compactly supported bump, `exists_contDiff_tsupport_subset`) gives `m(K) ≤ n(K)` by monotone/dominated convergence; inner regularity of `m|_𝒪` (finite measure on the open `𝒪`) gives `m(A) ≤ n(A ∩ 𝒪)` for every Borel `A`. (For the torus `K` is a compact subset of the periodic set `𝒪`'s quotient; the bump is the periodisation of a bump supported in a small neighbourhood of each lift.) Size 40-70 lines. -/
theorem measure_le_of_forall_test (m n : Measure (Config N)) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (hmD : m (domainConfig I.geom N)ᶜ = 0) (hnD : n (domainConfig I.geom N)ᶜ = 0)
    (hm : m (collisionFree I.geom N)ᶜ = 0)
    (h : ∀ ψ : Config N → ℝ, IsForwardTest I.geom N ψ → (∀ z, 0 ≤ ψ z) → ∫ z, ψ z ∂m ≤ ∫ z, ψ z ∂n) :
    m ≤ n.restrict (collisionFree I.geom N) := by sorry
```

```lean
/-- **`forward_dominate`** (`eq:dominate`), the statement of ENDGAME E7, now proved from F1-F10: `survLaw I μ W t` is a finite measure carried by `𝒪` (a solution at a time `< lifetime` is collision free, and `wrapConfig` preserves `𝒪`), `forward_test_inequality` and `measure_le_of_forall_test`. -/
theorem forward_dominate_from_parts (T : ℝ≥0) (μ : Measure (Config N)) [IsProbabilityMeasure μ] (ν : ℝ → Measure (Config N))
    (hν : IsForwardSol I T μ ν) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) (ht : t ≤ T) :
    survLaw I μ W t ≤ (ν t).restrict (collisionFree I.geom N) := by sorry
```

## 7. Independent groups and sizes

| group | contents | lines | depends on |
|---|---|---|---|
| F-A | `Pk_props`, `exists_cutoff` | 60-90 + 15 | library `regSol_dist_le`, `regSol_continuous` |
| F-B | `Phi_measurePreserving`, `Phi_reverse` | 100-170 | Part A `hamFlow_measurePreserving`, library uniqueness |
| F-C | `wiener_rev` | 50-90 | `IsWienerMeasure` (independent of everything else) |
| F-D | `Phi_cell_invariant` (torus unfolding) | 60-100 | F-B |
| F-E | `duality` | 40-70 | F-B, F-C, F-D |
| F-F | `Pk_weak` | 100-160 | F-E, DYNKIN D8 (`dynkin_killed`, `stoppedSys_of_regProcess`), `genAdj` calculus (`genAdj_eq`, 20-30 lines) |
| F-G | `mollify_backward` | 100-160 | none (pure analysis; independent of the probability) |
| F-H | `Pk_small_off`, `Phi_eq_solAt` | 80-120 + 40-60 | `wiener_osc_tail_uniform`, library `lt_lifetime_of_sep`, `solOf_eq_regSol` |
| F-I | `weak_timedep` (ENDGAME E-K) | 60-100 | none |
| F-J | `forward_test_inequality`, `measure_le_of_forall_test`, `forward_dominate_from_parts` | 40-70 + 40-70 + 30 | F-A..F-I |

Total about 800-1200 lines. Independent: F-A, F-B, F-C, F-G, F-H, F-I; then F-D, F-E, F-F, F-J.

## 8. Differences with the paper

The paper (L1000-1029) uses a Feynman-Kac function `u_j` that is smooth ("by regularity of the flow") and applies the weak equation with `φ_δ(u_j)`. Here `u_j` is only Lipschitz (no flow differentiation), its regularity comes from mollification in `z` after establishing the weak backward equation by duality, and the error `O(ε)` of the commutator is absorbed in the limit `ε → 0`. The conclusions are the same; the order of limits `ε → 0`, `δ → 0`, `n → ∞` (with `j = j(δ)`) is explicit. The paper's `D_1 ⋐ U ⋐ V ⋐ 𝒪` are the explicit sets `K(1/n,n)`, `Kop(1/(2n), n+1)`, `Kop(1/(4n), n+2)`; `V` is open (orchestrator's correction 8).

## 9. Names

Library (confirmed by `#check`): `VPFPChaos.regSol`, `VPFPChaos.forceReg`, `VPFPChaos.forceReg_lipschitz`, `regSol_isParticleSol`, `lt_lifetime_of_sep`, `solOf_eq_regSol`, `CoulombCutoff.hamFlow_measurePreserving`, `IsPeriodicConfig`, `domainConfig`, `IsForwardTest`, `IsForwardSol`, `configGen`, `wiener_osc_tail_uniform`, `oscSup`.
Scratch: `Blueprint.genK`, `Blueprint.Stops.solAt`, `Blueprint.Endgame.survLaw`, `weak_timedep`.
To confirm when proving: `Measure.map` for `revNoise`, Mathlib `convolution` API for `conv` (`ContDiff.convolution...` hypotheses for smoothness of `U * m` with `m` compactly supported smooth), `MeasurePreserving` composition lemmas, `measurePreserving_arrowProdEquivProdArrow`.

## Correction (found by dot W1)

`duality` needs `(hηp : IsPeriodicConfig I.geom N η)`; without it the statement is false on the torus (counterexample in `harness/orders/REPORT-W1.md`).
