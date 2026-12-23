# BLUEPRINT GIRSANOV: entropy of the comparison paths (paper L750-790)

CORRECTED (coordinator review of this file): (1) `onePath_lipschitz` now has the hypotheses `w 0 = 0`, `w' 0 = 0` (off this set `onePath` is the constant default path; `measurable_onePath` stays true for all `w`: continuous on the closed set `{w 0 = 0}` and equal to the constant path `z0` off it, glue by `Measurable.piecewise`). In G8 all noises have value `0` at `0` (`w` a.e. by `IsBrownianReal.eval_zero_ae_eq_zero`, `interp` starts at `0`, `driftPath` adds `∫_0^0 = 0`). (2) In `compPaths_eq_of_sol` the drift carries the indicator `u ≤ T ∧ u < τ_j`, so that `δ` vanishes after `T` (where `OneField` says nothing on `E`) and `driftPath` never uses its fallback; joint measurability of `δ` then follows from `ContinuousOn` of `E` on the closed strip `[0,T] × ℝ³` (`OneField.cont`) together with progressive measurability of `Z`; the same indicator must be used in HIERARCHY.

Status: statements elaborated in `scratch/blueprint/Girsanov.lean` (compiles with `sorry`; it imports the scratch file
`Dynkin.lean`, compiled to `scratch/blueprint/Dynkin.olean`, via `LEAN_PATH=$LEAN_PATH:$PWD/scratch/blueprint`). Statements below are copied
verbatim from that file. Binding decisions: P2 (explicit discrete density, induction on the mesh, data processing `klDiv_map_withDensity_exp_neg_le`),
P3 (limit by lower semicontinuity), P4 (after the limit any bounded MEASURABLE `V` is allowed in `gibbs_le`).
Modules: `Infra/Girsanov/{Gauss,Prog,Mesh,Interp,Freeze,Limit,Main}.lean`; the pair lower semicontinuity goes to `Infra/Entropy/LowerSemicontinuity.lean`
(extension, no change of existing statements).

## 0. Design decisions (where this differs from "freeze the drift on the mesh" of the coordinator's summary and of PLAN 4.4)

1. **No time continuity of `E` is used, no Brownian bridge.** The drift `δ` is only bounded, progressive, jointly measurable. It is frozen on the mesh by the
   AVERAGE over the PREVIOUS mesh interval, `δ̄_m := (1/h) ∫_{t_{m-1}}^{t_m} δ`, `δ̄_0 = 0` (`winAvg`): it is `ℱ_{t_m}`-measurable (progressive measurability + Fubini) and
   `δ̄ → δ` a.e. by the Lebesgue differentiation theorem along one-sided windows (`IsUnifLocDoublingMeasure.ae_tendsto_average`, confirmed). The left-endpoint value `δ_{t_m}`
   would need `s ↦ δ_s(p)` continuous except at finitely many points, i.e. `t ↦ E_t(x)` continuous; the paper does not give this, so it is avoided.
2. **Only the mesh values of the shifted noise are used.** Under `Q^h = e^{-Λ^h} P` the vector `(u, (Δw_m + hδ̄_m)_m)` has law `ν ⊗ γ_h^{⊗n}` (induction with the Gaussian shift). The path
   built from these values is the piecewise linear interpolation `interp`; its law is NOT the Wiener measure, so the reference measure moves with `h`:
   `R_h = law(Ψ(z, interp(y)))` under `μ ⊗ γ_h^{⊗n}`. We therefore need the PAIR lower semicontinuity (both laws converge in probability on a common probability space), a one-page
   variant of the existing `klDiv_law_le_of_tendstoInMeasure` (G6). This replaces the bridge factorisation of the path (which would need `IsGaussianProcess.indepFun_of_covariance_eq_zero` and ~400 lines).
3. **Comparison paths are `Z̃_i = Ψ(z_i(0), w_i + ∫δ_i)`** with `Ψ = onePath I T E` (the chosen solution of the one-particle equation, `Setting/Limit.lean`), defined for EVERY sample point
   (no cemetery: the one-particle equation with bounded Lipschitz `E` has global solutions). That `Z̃_i` equals the true particle up to `τ_i` is lemma G12 (uniqueness), not part of the entropy bound.
4. **Hypotheses on the field**: `OneField T E ℓ` of `Infra/ODE/OnePath.lean` (writer C1): `E` jointly continuous on `[0,T] × ℝ³`, `‖E_t x - E_t y‖ ≤ ℓ(t) ‖x - y‖`, `ℓ ≥ 0` integrable. LIMIT.md item (4) supplies it.
   Facts about `Ψ` taken from writer C1: `onePath_lipschitz` (G4) and `measurable_onePath` (consequence); names to be matched with `oneEq_global_lipschitz` when it lands.
5. **Initial law.** `girsanov_klDiv`: `ν.map z0 = f_in^{⊗N}` and reference `P^{⊗N} = Measure.pi (onePathLaw …)`; `girsanov_klDiv_entropy`: arbitrary `μ` with `H(μ | f_in^{⊗N}) < ∞` and the extra summand
   `H(μ | f_in^{⊗N})` (EntropyCasePart). The marks and any stopping rule are carried by `U`; they only enter through `δ`.
6. Constants: the paper's `δ_i = 1_{t<τ_i}(F_i - E_t(X_i))/√(2σ)` and `𝒜(T) = 2σ E∫∑|δ_i|²`; hence `H ≤ ½ E∫∑|δ_i|² = 𝒜(T)/(4σ)` (eq:likelihood-eq:entropy), no stochastic integral.

## 1. Lemmas in proof order

Independent groups (can be given to different writers): **A** = G1 (Gaussian shift, pure analysis); **B** = G2-G4 plus G9-G10 (progressive measurability and window averages, no probability beyond `Pr`);
**C** = G6 (entropy, pair lsc, independent of everything); **D** = G5 interpolation and the ODE interface; **E** = G7-G8 (discrete Girsanov, needs DYNKIN D2-D3 and group A);
**F** = G11-G13 (assembly, needs all of the above).

### G1 (group A). The Gaussian shift (`Gauss.lean`, ~100 lines)
```lean
/-- **Gaussian shift** (Cameron-Martin for one step): for `δ` and bounded measurable `H`,
`∫ exp(-⟨δ,x⟩ - h|δ|²/2) H(x + hδ) dγ_h(x) = ∫ H dγ_h`, `γ_h = N(0, h I)` on `(ℝ³)^N`. -/
theorem gauss_shift (h : ℝ≥0) (hh : h ≠ 0) (δ : Fin N → Pos) {H : (Fin N → Pos) → ℝ}
    (hH : Measurable H) {B : ℝ} (hB : ∀ x, |H x| ≤ B) :
    ∫ x, Real.exp (-(∑ i, inner ℝ (δ i) (x i)) - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2)
        * H (fun i => x i + (h : ℝ) • δ i) ∂(Measure.pi fun _ : Fin N => gaussPos h)
      = ∫ x, H x ∂(Measure.pi fun _ : Fin N => gaussPos h) := by sorry
```
Proof. `gaussPos h = (stdGaussian Pos).map (√h • ·)` is, by `map_pi_eq_stdGaussian` and `gaussianReal_map_const_mul`, the image under `toLp` of `Measure.pi (fun _ : Fin 3 => gaussianReal 0 h)`; hence
the left and right measures are images of `Measure.pi (fun _ : Fin N × Fin 3 => gaussianReal 0 h)` (`Measure.pi_map_pi`, confirmed; `MeasurableEquiv.piCurry`/`measurePreserving_piCurry`). On `ι = Fin N × Fin 3` induct on `|ι|`
(`MeasureTheory.measurePreserving_piFinSuccAbove`, `integral_prod`): the exponent splits as `∑_a (-δ_a x_a - hδ_a²/2)` and `H` is integrated in the last variable. The one-dimensional case:
`gaussianPDFReal 0 h (x) = (2πh)^{-1/2} e^{-x²/(2h)}` (`gaussianPDFReal`, def in `Gaussian/Real.lean`; `integral_gaussianReal_eq_integral_smul`) and
`e^{-δx - hδ²/2} gaussianPDFReal 0 h x = gaussianPDFReal 0 h (x + hδ)`, then translation invariance `integral_add_right_eq_self`. Dependencies: `gaussPos` (DYNKIN D3).

### G2 (group B). Progressive measurability (`Prog.lean`, 3 lemmas of 60-100 lines)
```lean
/-- Progressive measurability for the filtration `filt`. -/
def IsProg (f : ℝ≥0 → Samp U N → E) : Prop :=
  ∀ t : ℝ≥0, Measurable[(inferInstance : MeasurableSpace (Set.Iic t)).prod (filt t)]
    (fun q : Set.Iic t × Samp U N => f q.1 q.2)

```
```lean
theorem isProg_of_continuous_adapted (f : ℝ≥0 → Samp U N → E) (hc : ∀ p, Continuous fun t => f t p)
    (ha : ∀ t, Measurable[filt t] (f t)) : IsProg f := by sorry
```
```lean
theorem isProg_indicator_lt (ζ : Samp U N → ℝ≥0∞) (hζ : IsStopTime ζ) (f : ℝ≥0 → Samp U N → E)
    (hf : IsProg f) : IsProg (fun u p => if (u : ℝ≥0∞) < ζ p then f u p else 0) := by sorry
```
```lean
theorem isProg_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] {f : ℝ≥0 → Samp U N → E} (hf : IsProg f) {g : ℝ≥0 → E → F}
    (hg : Measurable fun q : ℝ≥0 × E => g q.1 q.2) : IsProg (fun u p => g u (f u p)) := by sorry
```
Proofs. (i) `f` continuous in `t`, adapted: `f_n(s,p) := f(⌈n s/t⌉ t/n ∧ t, p)` is `Borel(Iic t) ⊗ filt t`-measurable (finitely many pieces, `filt_mono`), and `f_n → f` pointwise by continuity;
`measurable_of_tendsto_metrizable`. (ii) `1_{u<ζ}`: for `s ≤ t`, `{(s,p) | s < ζ p} = ⋃_{q ∈ ℚ≥0, q ≤ t} ({s < q} × {q < ζ}) ∪ ({s ≤ t} × {t < ζ})` (strict inequality `s < ζ(p)` with `ζ(p) ≤ t` is witnessed by a rational between them); each `{q < ζ} = {ζ ≤ q}ᶜ ∈ filt q ≤ filt t` (`IsStopTime`, `filt_mono`); then `Measurable.ite`.
(iii) composition with a jointly Borel function: `Measurable.comp` with `(s,p) ↦ (s, f s p)`.
In the application `δ_i(u) = 1_{u<τ_i}(b_i(u) - E_u(X_i(u)))/√(2σ)` with `b, Z` continuous adapted (DYNKIN D7) and `τ_i` a stopping time (DYNKIN D6; the sets `{min_{j≠i} r_ij ≤ b}` are closed).
Dependencies: DYNKIN D0, D6. These are the only places where progressive measurability is used.

### G3 (group B). Window averages (`Freeze.lean`, ~120 lines)
```lean
/-- Window average of `f` over the previous mesh interval `[t_{m-1}, t_m)`, `t_m = ⌊s/h⌋ h`;
zero on the first interval. -/
noncomputable def winAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ≥0) (n : ℕ)
    (f : ℝ → E) (m : ℕ) : E :=
  if m = 0 then 0 else (((T / n : ℝ≥0) : ℝ))⁻¹ • ∫ u in (mesh 0 T n (m - 1) : ℝ)..(mesh 0 T n m : ℝ), f u

```
```lean
/-- **Lebesgue differentiation along the left window**: for bounded measurable `f` and almost
every `s`, the previous-window average at the mesh interval containing `s` tends to `f s`. -/
theorem winAvg_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : LocallyIntegrable f volume) (T : ℝ≥0) :
    ∀ᵐ s : ℝ, 0 < s → s < T →
      Tendsto (fun n : ℕ => winAvg T n f (⌊s / ((T / n : ℝ≥0) : ℝ)⌋₊)) atTop (𝓝 (f s)) := by
  sorry
```
Proof of `winAvg_tendsto`. Fix `s ∈ (0,T)` a Lebesgue point; for `n` large let `h = T/n`, `m = ⌊s/h⌋₊ ≥ 1`, so `t_m ≤ s < t_{m+1}`. The window `[t_{m-1}, t_m)` is, up to a null set, the closed ball with centre `w_n = (t_{m-1}+t_m)/2` and radius `h/2`; and `s - w_n ∈ [h/2, 3h/2)`, so `s ∈ closedBall(w_n, 3 h/2) = closedBall(w_n, K δ_n)` with `K = 3`, `δ_n = h/2`; apply `IsUnifLocDoublingMeasure.ae_tendsto_average`
(confirmed; `volume` on `ℝ` is `IsUnifLocDoublingMeasure`) (`δ_n → 0⁺` as `n → ∞`); the average over the closed ball equals `winAvg` (the ball differs from the window by one point).
Also needed (in `Freeze.lean`, easy): `winAvg` bounded by the bound of `f`; measurability of `p ↦ winAvg T n (u ↦ δ u p i) m` with respect to `filt (mesh 0 T n m)` for a progressive `δ`:
`StronglyMeasurable.integral_prod_right` (confirmed) applied to `(u,p) ↦ δ u p i` on `Iic t_m × Samp`.
Dependencies: G2 for the measurability part.

### G4 (group D). Interpolation and the one-particle solution map (`Interp.lean` 150 lines + ODE interface)
```lean
/-- Piecewise linear path through the partial sums of the steps `y_m`. -/
noncomputable def interp (T : ℝ≥0) (n : ℕ) (y : Fin n → Fin N → Pos) : Fin N → C(ℝ≥0, Pos) :=
  fun i => ⟨fun s => ∑ m : Fin n,
      (max 0 (min 1 ((s - mesh 0 T n m) / ((T / n : ℝ≥0) : ℝ)))) • y m i, by sorry⟩
```
```lean
theorem interp_mesh (T : ℝ≥0) (n : ℕ) (hn : 0 < n) (y : Fin n → Fin N → Pos) (k : ℕ)
    (hk : k ≤ n) (i : Fin N) :
    interp T n y i (mesh 0 T n k) = ∑ m : Fin n, if m.val < k then y m i else 0 := by sorry
```
```lean
theorem continuous_interp (T : ℝ≥0) (n : ℕ) : Continuous (interp (N := N) T n) := by sorry
```
```lean
/-- Sup distance of two noise paths on `[0,T]`. -/
noncomputable def supDist (T : ℝ≥0) (w w' : C(ℝ≥0, Pos)) : ℝ :=
  ⨆ s : Set.Icc (0 : ℝ≥0) T, ‖w s - w' s‖

```
```lean
theorem supDist_interp_le (T : ℝ≥0) (n : ℕ) (hn : 0 < n) (w : C(ℝ≥0, Pos)) (η : ℝ)
    (hη : ∀ s s' : ℝ≥0, s ≤ T → s' ≤ T → |(s : ℝ) - s'| ≤ ((T / n : ℝ≥0) : ℝ) →
      ‖w s - w s'‖ ≤ η) (i : Fin N) :
    supDist T (interp T n (fun m _ => w (mesh 0 T n (m + 1)) - w (mesh 0 T n m)) i) w ≤ η := by
  sorry
```
```lean
/-- Interface (writer C1, `Infra/ODE/OnePath`): Lipschitz dependence of the one-particle solution
on the start and on the noise path in the sup norm on `[0,T]` (Gronwall with the integrable
`ℓ`); `onePath` is the chosen solution of `Setting/Limit.lean`. -/
theorem onePath_lipschitz (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (z z' : Phase) (w w' : C(ℝ≥0, Pos)),
      w 0 = 0 → w' 0 = 0 →
      dist (onePath I T E z w) (onePath I T E z' w') ≤ Cg * (‖z - z'‖ + supDist T w w') := by
  sorry
```
```lean
theorem measurable_onePath (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) :
    Measurable fun q : Phase × C(ℝ≥0, Pos) => onePath I T E q.1 q.2 := by sorry
```
```lean
/-- Solution map of the `N` comparison particles from initial data and noise. -/
noncomputable def compMap (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos)
    (q : Config N × (Fin N → C(ℝ≥0, Pos))) : Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  fun i => onePath I T E (q.1 i) (q.2 i)

```
Proofs. `interp`: continuity of each path (finite sum of continuous clamps; the `by sorry` of the scratch file is `continuity`/`fun_prop`); `interp_mesh`: for `m < k` the clamp is `1`, for `m ≥ k` it is `0` (`mesh` is increasing, `mesh_step` of DYNKIN D7).
`continuous_interp`: finite sum of continuous maps in `y`; topology of `C(ℝ≥0, Pos)` is compact-open, use `ContinuousMap.continuous_of_continuous_uncurry`. `supDist_interp_le`: for `s ∈ [t_k, t_{k+1}]`, `interp(s) = w(t_k) + θ (w(t_{k+1}) - w(t_k))` with `θ ∈ [0,1]`, hence `interp(s) - w(s) = (1-θ)(w(t_k) - w(s)) + θ (w(t_{k+1}) - w(s))` is a convex combination of two vectors of norm `≤ η` (both `|t_k - s|, |t_{k+1} - s| ≤ h`), so `‖interp(s) - w(s)‖ ≤ η` (`norm_add_le`, `θ + (1-θ) = 1`).
`onePath_lipschitz` (for `w 0 = w' 0 = 0`) is the difference estimate `oneEq_difference`/Gronwall of `Infra/ODE/OnePath.lean` (`‖ΔZ‖_∞ ≤ C(‖Δz‖ + √(2σ) ‖Δw‖_∞)` by the finite partition on which `∫(1+ℓ) ≤ 1/2`, constants multiply over the pieces). It is stated here because it is used twice (G9, G11).
`measurable_onePath`: on the closed set `{w 0 = 0}` (closed in `C(ℝ≥0,Pos)`: evaluation is continuous) `onePath` is continuous by `onePath_lipschitz`, off it equal to the constant path `z0`; `Measurable.piecewise`. Dependencies: writer C1.

### G5 (group C). Pair lower semicontinuity (`Infra/Entropy/LowerSemicontinuity.lean`, 80 lines)
```lean
/-- **Pair lower semicontinuity of the relative entropy** (new tool, next to
`klDiv_law_le_of_tendstoInMeasure`): both laws move. -/
theorem klDiv_law_le_of_tendstoInMeasure_pair {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {X : ℕ → Ω₁ → E} {Y : Ω₁ → E} {X' : ℕ → Ω₂ → E} {Y' : Ω₂ → E}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y) (hX' : ∀ n, Measurable (X' n))
    (hY' : Measurable Y') (hconv : TendstoInMeasure P₁ X atTop Y)
    (hconv' : TendstoInMeasure P₂ X' atTop Y') {c : ℕ → ℝ} {c0 : ℝ}
    (hc : Tendsto c atTop (𝓝 c0))
    (hK : ∀ n, klDiv (P₁.map (X n)) (P₂.map (X' n)) ≤ ENNReal.ofReal (c n)) :
    klDiv (P₁.map Y) (P₂.map Y') ≤ ENNReal.ofReal c0 := by sorry
```
Proof. Exactly the proof of `klDiv_law_le_of_tendstoInMeasure` (read it first): (a) for `f` bounded continuous, `∫ f d(P₁.map X_n) → ∫ f d(P₁.map Y)` and likewise on `Ω₂` (subsequence criterion + `tendsto_integral_of_dominated_convergence`);
(b) the Donsker-Varadhan inequality for each `n`: `∫ f d(P₁.map X_n) ≤ KL_n + log ∫ e^f d(P₂.map X'_n)` (`klDiv_le_of_bcf`'s converse direction, `gibbs_le`, applies as `f` bounded) passes to the limit in both
sides; (c) conclude with `klDiv_le_of_bcf` (statement: if for all bcf `f`, `∫ f dμ ≤ c + log ∫ e^f dν` then `klDiv μ ν ≤ ofReal c`; check its exact form in `Infra/Entropy/DonskerVaradhan.lean`). Dependencies: none.

### G6 (group E). Discrete Girsanov (`Mesh.lean`, 150 + 80 + 60 lines)
```lean
/-- Log-likelihood of a drift frozen on the mesh: `Λ = ∑_m ∑_i (δ_m^i · Δw_m^i + h |δ_m^i|²/2)`. -/
noncomputable def Lam (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) (p : Samp U N) : ℝ :=
  ∑ m ∈ Finset.range n, ∑ i, (inner ℝ (δf m p i) (incr (mesh 0 T n m) (T / n) p i)
    + ((T / n : ℝ≥0) : ℝ) / 2 * ‖δf m p i‖ ^ 2)

```
```lean
/-- Data of the shifted Gaussian steps: the initial data and `Δw_m + h δ_m`. -/
noncomputable def meshVec (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) (p : Samp U N) :
    U × (Fin n → Fin N → Pos) :=
  (p.1, fun m i => incr (mesh 0 T n m) (T / n) p i + ((T / n : ℝ≥0) : ℝ) • δf m p i)

```
```lean
/-- **Discrete Girsanov** (decision P2). `Q = e^{-Λ} P` is a probability measure and under `Q` the
pair (initial data, shifted steps) has the product law `ν ⊗ γ_h^{⊗n}`. Induction on the number
of steps, using `indep_incr`, `law_incr` and `gauss_shift`. -/
theorem law_meshVec_density (hW : IsWienerMeasure W) {T : ℝ≥0} (hT : T ≠ 0) {n : ℕ} (hn : 0 < n)
    (δf : ℕ → Samp U N → Fin N → Pos) (hm : ∀ m, Measurable[filt (mesh 0 T n m)] (δf m))
    {Cδ : ℝ} (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) :
    IsProbabilityMeasure ((Pr ν W).withDensity fun p => ENNReal.ofReal (Real.exp (-Lam T n δf p)))
      ∧ ((Pr ν W).withDensity fun p => ENNReal.ofReal (Real.exp (-Lam T n δf p))).map
          (meshVec T n δf)
        = ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n)) := by
  sorry
```
```lean
/-- `E Λ = (h/2) ∑_m E |δ_m|²` (the martingale part has mean zero). -/
theorem integral_Lam (hW : IsWienerMeasure W) {T : ℝ≥0} {n : ℕ} (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable[filt (mesh 0 T n m)] (δf m)) {Cδ : ℝ} (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) :
    ∫ p, Lam T n δf p ∂(Pr ν W)
      = ((T / n : ℝ≥0) : ℝ) / 2 * ∑ m ∈ Finset.range n, ∫ p, ∑ i, ‖δf m p i‖ ^ 2 ∂(Pr ν W) := by
  sorry
```
```lean
/-- Entropy of the shifted steps: `KL(P∘meshVec | ν⊗γ^n) ≤ ∫ Λ dP`. -/
theorem klDiv_meshVec_le (hW : IsWienerMeasure W) {T : ℝ≥0} (hT : T ≠ 0) {n : ℕ} (hn : 0 < n)
    (δf : ℕ → Samp U N → Fin N → Pos) (hm : ∀ m, Measurable[filt (mesh 0 T n m)] (δf m))
    {Cδ : ℝ} (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) :
    klDiv ((Pr ν W).map (meshVec T n δf))
        (ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n)))
      ≤ ENNReal.ofReal (((T / n : ℝ≥0) : ℝ) / 2 *
          ∑ m ∈ Finset.range n, ∫ p, ∑ i, ‖δf m p i‖ ^ 2 ∂(Pr ν W)) := by sorry
```
Proof of `law_meshVec_density` (this is the heart of P2). Write `h = T/n`, `t_m = mesh 0 T n m`, `a_m := Δw_m = incr t_m h`, `Λ_M := ∑_{m<M} ∑_i (δ_m^i·a_m^i + h|δ_m^i|²/2)` and `ỹ_m := a_m + hδ_m`.
Claim `(C_M)`: for all bounded measurable `H : U × (Fin M → Fin N → Pos) → ℝ`, `∫ e^{-Λ_M} H(u,(ỹ_m)_{m<M}) dP = ∫ H d(ν ⊗ γ_h^{⊗M})`. `M = 0`: `Λ_0 = 0`, law of `u` under `P` is `ν`.
Step `M → M+1`: `e^{-Λ_{M+1}} H(u, ỹ_{≤M}) = [e^{-Λ_M} · e^{-(⟨δ_M,a_M⟩ + h|δ_M|²/2)} H(u, ỹ_{<M}, a_M + hδ_M)]`. Put `X := past t_M` (a random element of `Samp`), `a_M ⟂ X` under `P` by `indep_incr`, and
`δ_M, Λ_M, ỹ_{<M}, u` are measurable functions of `X` (`Measurable.exists_eq_measurable_comp`, the Doob-Dynkin lemma of Mathlib, confirmed, `Measurable[filt t_M] g` ⇒ `g = g' ∘ past t_M`; `ỹ_m, m < M`, are `filt t_M`-measurable by `measurable_filt_noise`, `filt_mono`).
By `indepFun_iff_map_prod_eq_prod_map_map` the joint law of `(X, a_M)` is `law X ⊗ γ_h^{⊗N}` (`law_incr`), so Fubini (`integral_prod`) gives `∫ e^{-Λ_M} ( ∫ e^{-(⟨δ,y⟩ + h|δ|²/2)} H(…, y + hδ) dγ(y) ) dP`, and `gauss_shift` (G1) replaces the inner integral by `∫ H(u, ỹ_{<M}, y) dγ(y)`: apply `(C_M)` to the function `(u, ỹ) ↦ ∫ H(u, ỹ, y) dγ(y)` (measurable by `Measurable.integral_prod_right'`).
`(C_n)` with `H ≡ 1` gives mass `1` (so `Q` is a probability measure; `ENNReal.ofReal` of the density is a measurable function, the mass is `∫ e^{-Λ} dP`), and for general `H` the identification of `Q.map meshVec` by `Measure.ext_of_...`/ integrals of bounded measurable functions (`Measure.ext_of_integral_eq`-type, e.g. `MeasureTheory.Measure.ext_of_forall_integral_eq_of_IsFiniteMeasure`; check name).
`integral_Lam`: by `integral_mul_incr_inner` (DYNKIN D3) with `G = 1` and `c = δ_m^i(p)` replaced coordinatewise (use the version of the lemma for `ℱ_{t_m}`-measurable vector coefficients: expand `δ_m^i = ∑_a δ_{m,a}^i e_a`), the martingale terms have mean zero; the quadratic terms are `h/2 ‖δ‖²`.
`klDiv_meshVec_le`: apply `klDiv_map_withDensity_exp_neg_le` (Infra, confirmed: `P.map Y`, `Q.map Y`, bound `ofReal (∫ Λ dP)`) with `P = Pr ν W`, `Λ = Lam`, `Y = meshVec` and rewrite `Q.map Y` by `law_meshVec_density`, `∫ Λ` by `integral_Lam`; integrability: `Lam` bounded (`|⟨δ,a⟩|` is integrable by `integral_norm_incr_rpow`, `‖δ‖ ≤ Cδ`).
Dependencies: DYNKIN D0-D3, G1. Total ~300 lines; this lemma is the only place where the induction on the mesh occurs.

### G7 (group F). The entropy of the interpolated comparison paths (`Limit.lean`, ~120 lines)
Let `δf m := winAvg … (u ↦ δ u p i) m` (G3), `h = T/n`. Define `Z^h := compMap I T E ∘ (z0 × interp T n ∘ (meshVec)_2)`, i.e. `Z^h(p) = Ψ(z0(u)_i, interp(ỹ)_i)`. By `klDiv_map_le` (confirmed) and `klDiv_meshVec_le`:
`klDiv (P.map Z^h) (R_n) ≤ ofReal ((h/2) ∑_m E ∑_i |δf m|²) = ofReal (½ E ∫ ∑_i |δ̄^h_u|² du)`, where `R_n = (ν.map z0 ⊗ γ_h^{⊗n}).map (compMap ∘ (id × interp))`. (Measurability of the composition: `measurable_onePath`, `continuous_interp`.)

### G8 (group F). Convergence in probability (`Limit.lean`, ~150 lines)
(a) `Z^h → Z̃` in probability under `P` (sup distance on `C(Icc 0 T, Phase)`): by `onePath_lipschitz`, `dist(Z^h_i, Z̃_i) ≤ Cg · supDist T (interp ỹ_i) (w_i + ∫δ_i)` and
`supDist ≤ supDist(interp(Δw), w) + ∫_0^T |δ̄^h - δ| + h Cδ`: the interpolation of `w̃^h`'s mesh values is `interp(Δw) + ` the piecewise linear interpolation of `(∑_{j<m} hδ̄_j)`, which differs from `∫_0^· δ̄^h` by at most `hCδ`;
`supDist_interp_le` with `η = modulus of continuity of w` (→ 0 pointwise by uniform continuity on `[0,T]`), and `∫_0^T |δ̄^h - δ| du → 0` a.e. `p` by `winAvg_tendsto` + dominated convergence (`Cδ`). Pointwise a.e. convergence implies convergence in probability (`tendstoInMeasure_of_tendsto_ae`).
(b) `R_n → P^{⊗N}` in the sense of the pair lemma: on `Ω₂ = Config N × (Fin N → C(ℝ≥0,Pos))` with `P₂ = f^N ⊗ W^N`, `X'_n = compMap(z, interp(Δw'))` and `Y' = compMap(z, w')`; `R_n = P₂.map X'_n` (the vector of increments of `w'` under `W^N` has law `γ_h^{⊗n}`, `law_incr`
for `U = Unit`; the interpolation of the mesh values `Δw'` is the interpolation of `w'`) and `P^{⊗N} = P₂.map Y'` (the law of `(onePath (z_i) (w'_i))_i` under the product is `Measure.pi (onePathLaw …)`: `Measure.pi_map_pi`, product of `initialMeasure fIn ⊗ W`). Convergence `X'_n → Y'` a.s.: `onePath_lipschitz` + `supDist_interp_le`.
(c) Energies: `½ E ∫ ∑ |δ̄^h_u|² du → ½ driftEnergy` (bounded convergence, G3).

### G9 (group F). The main theorem (`Main.lean`, ~60 lines)
```lean
/-- **Entropy of the comparison paths** (paper `eq:likelihood`-`eq:entropy`, i.i.d. start).
`δ` is adapted (progressive), bounded, `ν.map z0` is the product law `f_in^{⊗N}`. Then
`H(Law_P(Z̃_{[0,T]}) | P^{⊗N}) ≤ (1/2) E ∫_0^T ∑_i |δ_i|² du`. For the paper's `δ`,
`(1/2) E ∫ ∑ |δ_i|² = 𝒜(T)/(4σ)`. -/
theorem girsanov_klDiv (hW : IsWienerMeasure W) (I : Interaction) {fIn : Phase → ℝ}
    [IsProbabilityMeasure (initialMeasure fIn)] {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) (z0 : U → Config N) (hz0 : Measurable z0)
    (hz0law : ν.map z0 = Measure.pi fun _ : Fin N => initialMeasure fIn)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (hδ : IsProg δ)
    (hmeas : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    klDiv ((Pr ν W).map (compPaths I T E z0 δ))
        (Measure.pi fun _ : Fin N => onePathLaw I T fIn E W)
      ≤ ENNReal.ofReal (driftEnergy ν W T δ / 2) := by sorry
```
Proof. `Z^h` and `Z̃ = compPaths` are measurable (G4); apply the pair lemma G5 with `c_n = ½ E ∫ ∑ |δ̄^{h_n}|²`, `c_0 = ½ driftEnergy`. The hypothesis `hz0law` is used to identify `ν.map z0` in `R_n`/`P₂`.
Also: `driftPath` is continuous (the bounded integral `∫_0^s δ` is Lipschitz in `s`), see
```lean
open Classical in
/-- The drifted noise `w_i + ∫_0^· δ_i` (a continuous path; the fallback `w_i` is never used
for bounded measurable `δ`, see `continuous_driftPath`). -/
noncomputable def driftPath (δ : ℝ≥0 → Samp U N → Fin N → Pos) (p : Samp U N) (i : Fin N) :
    C(ℝ≥0, Pos) :=
  if h : Continuous fun s : ℝ≥0 => p.2 i s + ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i
  then ⟨_, h⟩ else p.2 i

```
```lean
theorem driftPath_apply {δ : ℝ≥0 → Samp U N → Fin N → Pos} {Cδ : ℝ}
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ)
    (p : Samp U N) (i : Fin N) :
    ∀ s, driftPath δ p i s = p.2 i s + ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i := by sorry
```
```lean
/-- The comparison paths of paper L752-790: `Z̃_i = Ψ(z_i(0), w_i + ∫ δ_i)`. -/
noncomputable def compPaths (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (z0 : U → Config N)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (p : Samp U N) :
    Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  fun i => onePath I T E (z0 p.1 i) (driftPath δ p i)

```
```lean
/-- `E ∫_0^T ∑_i |δ_i|² du`. -/
noncomputable def driftEnergy (ν : Measure U) (W : Measure C(ℝ≥0, Pos)) (T : ℝ≥0)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) : ℝ :=
  ∫ p, (∫ u in (0 : ℝ)..(T : ℝ), ∑ i, ‖δ u.toNNReal p i‖ ^ 2) ∂(Pr ν W)

```

### G10 (group F). Entropy case (`Main.lean`, ~120 lines)
```lean
/-- **Entropy case** (general initial law `μ` with finite entropy): additive initial term. -/
theorem girsanov_klDiv_entropy (hW : IsWienerMeasure W) (I : Interaction) {fIn : Phase → ℝ}
    [IsProbabilityMeasure (initialMeasure fIn)] {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) (z0 : U → Config N) (hz0 : Measurable z0) (μ : Measure (Config N))
    [IsProbabilityMeasure μ] (hz0law : ν.map z0 = μ)
    (hent : klDiv μ (Measure.pi fun _ : Fin N => initialMeasure fIn) ≠ ⊤)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (hδ : IsProg δ)
    (hmeas : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    klDiv ((Pr ν W).map (compPaths I T E z0 δ))
        (Measure.pi fun _ : Fin N => onePathLaw I T fIn E W)
      ≤ ENNReal.ofReal ((klDiv μ (Measure.pi fun _ : Fin N => initialMeasure fIn)).toReal
          + driftEnergy ν W T δ / 2) := by sorry
```
Proof. Repeat G6-G9 with the pair `(z0(u), ỹ)`: under `P` its first marginal is `μ`, under `Q^h` the law is `μ ⊗ γ^{⊗n}` (`law_meshVec_density` with `ν` replaced by the law of `z0`; take `U' = Config N` for the mesh law).
Chain rule for `P_Y ≪ μ ⊗ γ ≪ f^N ⊗ γ`: `llr(P_Y, f^N ⊗ γ) = llr(P_Y, μ⊗γ) + llr(μ⊗γ, f^N⊗γ)` `P_Y`-a.e. (`Measure.rnDeriv_mul_rnDeriv`, confirmed; `llr` of `Measure.prod` with a common second factor is `llr μ f^N ∘ fst`; `Measure.rnDeriv_prod`-type fact:
`(μ.prod γ).rnDeriv (f.prod γ) = (μ.rnDeriv f) ∘ fst`; if no such lemma, prove through `withDensity_rnDeriv_eq` and `Measure.prod_withDensity_left`), and `∫ llr(μ,f^N)(z) dP_Y = KL(μ|f^N)` since the `z`-marginal of `P_Y` is `μ`: so
`KL(P_Y | f^N⊗γ) = KL(P_Y|μ⊗γ) + KL(μ|f^N)` (`klDiv_of_ac_of_integrable` (confirmed), integrability from `hent`). Then data processing and the limit as before.

**Simpler route (adopted).** (i) G9 with a general initial law `μ`: `KL(P̃ | R_μ) ≤ ½ driftEnergy`, `R_ρ` = law of the driftless comparison paths started from `ρ` (`(Pr ρ W).map (compPathsM I T E id 0)`), same proof as G9.
(ii) With `e(X) = (X_i(0))_i`, `R_μ = R_{f^N}.withDensity ((dμ/df^N) ∘ e)` since `e ∘ compPathsM = fst` and `(μ.prod W^N) = (f^N.prod W^N).withDensity ((dμ/df^N) ∘ fst)`.
(iii) Abstract lemma: if `P ≪ R_μ = R.withDensity (ρ ∘ e)`, `P.map e = μ = f.withDensity ρ`, then `KL(P|R) = KL(P|R_μ) + KL(μ|f)` (only `≤` needed). `T = 0` excluded as in G9.

### G11. Identification with the true particles (`Main.lean`, ~100 lines; group F)
```lean
open Classical in
/-- **The comparison paths agree with the true particles up to `τ_i`.** If `Z_i` solves the
particle equation with drift `b_i` on `[0, τ_i]`, then with
`δ_i(u) = 1_{u<τ_i} (b_i(u) - E_u(X_i(u)))/√(2σ)` the comparison path `Z̃_i = Ψ(z_i(0), w_i + ∫δ_i)`
equals `Z_i` on `[0, τ_i ∧ T]`; the indicator `u ≤ T` keeps `δ` supported in `[0,T]`, where `OneField` controls `E` (uniqueness for the one-particle equation, `oneEq_global_unique`). -/
theorem compPaths_eq_of_sol (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) (z0 : U → Config N) (τ : Fin N → Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Config N) (b : ℝ≥0 → Samp U N → Fin N → Pos) {Cδ : ℝ}
    (hZc : ∀ p, Continuous fun t => Z t p) (hZ0 : ∀ p, Z 0 p = z0 p.1)
    (hbm : Measurable fun q : ℝ≥0 × Samp U N => b q.1 q.2) (hbb : ∀ u p i, ‖b u p i‖ ≤ Cδ)
    (p : Samp U N) (hw0 : ∀ i, p.2 i 0 = 0)
    (hpos : ∀ (i : Fin N) (t : ℝ≥0), (t : ℝ≥0∞) ≤ τ i p →
      (Z t p i).1 = (Z 0 p i).1 + ∫ u in (0 : ℝ)..(t : ℝ), (Z u.toNNReal p i).2)
    (hvel : ∀ (i : Fin N) (t : ℝ≥0), (t : ℝ≥0∞) ≤ τ i p →
      (Z t p i).2 = (Z 0 p i).2 + (∫ u in (0 : ℝ)..(t : ℝ), b u.toNNReal p i)
        + Real.sqrt (2 * I.σ) • p.2 i t)
    (i : Fin N) (t : Set.Icc (0 : ℝ) (T : ℝ)) (ht : ((t : ℝ).toNNReal : ℝ≥0∞) ≤ τ i p) :
    compPaths I T E z0
      (fun u q j => if u ≤ T ∧ (u : ℝ≥0∞) < τ j q then
        (Real.sqrt (2 * I.σ))⁻¹ • (b u q j - E u (Z u q j).1) else 0) p i t = Z t.1.toNNReal p i := by
  sorry
```
Proof. Fix `p` with `w_i(0) = 0` (a.e., `IsBrownianReal.eval_zero_ae_eq_zero`, confirmed), and `t ≤ T` with `t ≤ τ_i(p)`. On `[0,t]` the true `Z_i` is continuous (`hZc`) and satisfies, using `δ_i(u) = (b_i - E_u(X_i))/√(2σ)` for `u < τ_i` (and a.e. `u ≤ t`):
`V_i(s) = V_i(0) + ∫_0^s b_i + √(2σ) w_i(s) = V_i(0) + ∫_0^s E_u(X_i(u)) du + √(2σ) (w_i(s) + ∫_0^s δ_i)`, which is `OneEq` with noise `driftPath δ p i` on `[0,s]` (uniqueness of the one-particle solution on `[0,t]`, `oneEq_global_unique` of `Infra/ODE/OnePath`
applied to the restriction of the solution of `onePath` and `Z_i` to `[0,t]`). Dependencies: writer C1 (`oneEq_global_unique`), G2.
Application in HIERARCHY H9: `τ_i = ζ ∧ inf{t : min_{j≠i} r_ij(t) ≤ b}` (stopping time by DYNKIN D6), `b_i(u) = F_i(Z(u))` on `u < ζ`, `b = 0` after (bounded by the force bound at `r_* ≤ r_ij`), `δ_i` is progressive (G2) and bounded by `(C + sup|E|)/√(2σ)`.

## 2. Dependency graph, sizes

`G1 → G6`; `DYNKIN D2,D3 → G6`; `G2 → G3`; `G3, G4, G5, G6 → G7 → G8 → G9 → G10, G11`. Sizes (lines): G1 100, G2 220, G3 120, G4 150 (+ODE), G5 80, G6 300, G7 120, G8 150, G9 60, G10 120, G11 100: about 1500 lines.

## 3. What differs from the paper; degenerate cases checked

* Paper: Girsanov's theorem for the stochastic exponential on the full filtration (`eq:likelihood`) and `E Λ_t = 𝒜(t)/(4σ)`. Here: the same bound, obtained at mesh level and by lower semicontinuity (`≤` instead of an identity); the identity `E_P Λ_t = 𝒜(t)/(4σ)` of `eq:likelihood` is not available in this form and is not needed: `eq:entropy` and the likelihood transfer (paper L906-915) only use `E_P Λ_t ≤ 𝒜(t)/(4σ)`, which
  is `integral_Lam`'s limit for the frozen drifts; for the transfer `E_P e^{V - Λ_t} ≤ e^{C/D}` use instead `gibbs_le`/`transfer` (P4): `E_P V ≤ H + log E e^V` with `H ≤ 𝒜(t)/(4σ)` at time `t` (GIR with `T = t`).
  The paper's use of `Λ_t` in `E sup_t |Λ_t| ≲ N^{17/25}` (L923) is not covered by this construction: it needs `Λ` as an actual process. Check whether it is used later (L923 only states it; the claim `(claim)` of the theorem uses `A(T)` only).
* Degenerate cases: `T = 0` (both sides `0`), `N = 0`, `n = 0` excluded by `0 < n`, `h = 0` excluded by `T ≠ 0`, `δ` measurable and bounded so every integral is genuine, `Cδ < 0` impossible when `N > 0` (`‖δ‖ ≤ Cδ`), constants nonnegative in `onePath_lipschitz`.
