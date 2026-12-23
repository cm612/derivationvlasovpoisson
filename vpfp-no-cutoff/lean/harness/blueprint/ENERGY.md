# Energy inequality for the mollified density (HIERARCHY E2, files `EnergyMollId.lean`, `EnergyMoll.lean`)

Statements by the orchestrator, checked with Lean (only `sorry`). `φ = mollifier δ hδ`, `G_u = mollConv φ (g u)`, `𝒥_{u,i} = mollConv φ (J u i)`, `R_u = commK δ hδ (Tfield b) (g u)`.
Header: `open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin`, imports `EnergyStatic, MollifyLim, PowIncrement, Infra.Dynkin.Taylor`.
Correction to EN3/EN4: `energy_static` holds for `p ≥ 3` (for `p = 2` the flux term has no compact support); used with `p = 256`.

```lean
/-- The transport field `T(z) = (v_i, b_i(z))_i`. -/
noncomputable def Tfield (b : (Fin k → Phase) → Fin k → Pos) (z : Fin k → Phase) : Fin k → Phase :=
  fun i => ((z i).2, b z i)

/-- The right-hand side of the weak inequality tested with `y ↦ φ_δ(z - y)`. -/
noncomputable def Fdel (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos) (Wf : (Fin k → Phase) → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (f : (Fin k → Phase) → ℝ) (J : Fin k → (Fin k → Phase) → Pos) (z : Fin k → Phase) : ℝ :=
  (∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y) - Wf y * mollifier δ hδ (z - y)) * f y)
    + ∑ i : Fin k, ∫ y, inner ℝ (J i y)
        (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)

/-- **The identity for `F_δ`**. -/
theorem Fdel_eq (σ : ℝ) {Lb : ℝ≥0} (b : (Fin k → Phase) → Fin k → Pos) (hb : LipschitzWith Lb b)
    (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf) {CW : ℝ} (hW0 : ∀ z, 0 ≤ Wf z) (hWb : ∀ z, Wf z ≤ CW)
    (δ : ℝ) (hδ : 0 < δ) {f : (Fin k → Phase) → ℝ} (hfm : Measurable f) {Cg : ℝ} (hfb : ∀ z, |f z| ≤ Cg)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (hfs : ∀ z, z ∉ 𝒦 → f z = 0)
    {J : Fin k → (Fin k → Phase) → Pos} (hJ : ∀ i, LocallyIntegrable (J i)) (z : Fin k → Phase) :
    Fdel σ b Wf δ hδ f J z =
      (σ * (∑ i, Laplacian.laplacian (fun v => mollConv (mollifier δ hδ) f (update z i ((z i).1, v))) (z i).2)
          - (∑ i, (inner ℝ (z i).2 (gradient (fun x => mollConv (mollifier δ hδ) f (update z i (x, (z i).2))) (z i).1)
              + inner ℝ (b z i) (gradient (fun v => mollConv (mollifier δ hδ) f (update z i ((z i).1, v))) (z i).2)))
          - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier δ hδ) (J i) y)
              (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))
        - commK δ hδ (Tfield b) f z - mollConv (mollifier δ hδ) (fun y => Wf y * f y) z := by sorry

/-- **The energy inequality for the mollified density** (`δ` fixed). -/
theorem energy_moll (σ : ℝ) (hσ : 0 < σ) (b : (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0}
    (hb : LipschitzWith Lb b) (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z')
    (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z) {CW : ℝ} (hWb : ∀ z, Wf z ≤ CW)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos) (hJ : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2)
    (g : ℝ → (Fin k → Phase) → ℝ) (hg : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2)
    (hg0 : ∀ t z, 0 ≤ g t z) {T : ℝ} (hT : 0 ≤ T) {Cg : ℝ} (𝒦 : Set (Fin k → Phase)) (h𝒦 : IsCompact 𝒦)
    (hgb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, g t z ≤ Cg) (hgs : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, z ∉ 𝒦 → g t z = 0)
    (w : ℝ → (Fin k → Phase) → ℝ) (hw : ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) => w q.1 q.2) (hw0 : ∀ t z, 0 < w t z)
    (hJp : ∀ i, ∃ CJ : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∫⁻ z, (‖J t i z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ)
    (HI : ∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ∫ z, ψ z * g t z ≤ (∫ z, ψ z * g s z)
          + ∫ u in s..t, ((∫ z, (genK σ ψ z (b z) - Wf z * ψ z) * g u z)
            + ∑ i : Fin k, ∫ z, inner ℝ (J u i z)
                (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)))
    (δ : ℝ) (hδ : 0 < δ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
      ∫ z, mollConv (mollifier δ hδ) (g t) z ^ (256 : ℕ) * w t z
        ≤ (∫ z, mollConv (mollifier δ hδ) (g s) z ^ (256 : ℕ) * w s z)
        + ∫ u in s..t, ((∫ z, mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
          + (256 * 255 / (2 * σ) + 256 / 2) * ∑ i : Fin k,
              (∫ z, mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
          - ∫ z, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z)) := by sorry
```

## Proof of `Fdel_eq`, `EnergyMollId.lean` (one fixed time)

1. *Derivatives of `G`.* `mollConv φ f = f ⋆ φ` (`mollConv_eq_convolution`), `f` integrable: `G` is `C^∞`, `fderiv G z c = ∫ f(y) Dφ(z-y) c dy`, and the second derivative in the direction `c` is `∫ f(y) D²φ(z-y)(c,c) dy`
   (`HasCompactSupport.contDiff_convolution_right`, `HasCompactSupport.hasFDerivAt_convolution_right`: confirm the names). Prove one general lemma: for `ψ ∈ C^∞_c` real, `f` locally integrable, `D(mollConv ψ f)(z) c = mollConv (Dψ(·) c) f (z)`; apply it twice.
   The slice gradients and Laplacians are converted into `fderiv` in the directions `Pi.single i (0, e_j)` by the slice lemmas of `EnergyStatic.lean` (`inner_gradient_slice_v/x`, `laplacian_slice_eq`, `sum_grad_eq_fderiv_field`).
2. *Derivatives of the test function* `ψ_z(y) = φ(z-y)`: `Dψ_z(y) c = -Dφ(z-y) c`, `D²ψ_z(y)(c,c) = D²φ(z-y)(c,c)` (`fderiv_shift_mollifier`).
3. *Transport.* `genK σ ψ_z y (b y) = -Dφ(z-y)(T y) + σ Δ_vφ(z-y)`; `∫ f(y) Dφ(z-y)(T y) dy = DG(z)(T z) + R(z)` by linearity (`commK` is `∫ f(y) Dφ(z-y)(T y - T z)`).
4. *Flux.* `⟨J_i(y), ∇_{v_i}ψ_z(y)⟩ = -∑_j ⟨J_i(y), e_j⟩ Dφ(z-y)(Pi.single i (0,e_j))`; and `⟨mollConv φ J_i, e_j⟩ = mollConv φ ⟨J_i, e_j⟩`.
Also prove in this file, for later use:
* `G ≥ 0`, `G ≤ Cg`, `tsupport G ⊆ cthickening δ 𝒦` (compact), `G` is `C²`; `𝒥_i` is `C¹`;
* `|Fdel … z| ≤ C_F` for all `z`, with `C_F` depending on `σ, b` on a compact set, `CW, δ, Cg, 𝒦, CJ` only (integrand of the first term vanishes off `𝒦`; second term: `‖∇φ‖_∞ ∑_i ∫_{closedBall z δ} ‖J_i‖`, `‖J‖ ≤ 1 + ‖J‖^{256}`);
* joint measurability in `(u,z)` of `Fdel σ b Wf δ hδ (g u) (J u) z`, `mollConv φ (g u) z`, `mollConv φ (J u i) z`, `commK δ hδ T (g u) z` (`StronglyMeasurable.integral_prod_right'` or `Measurable.…`; the kernels are continuous in `(z,y)`).

## Proof of `energy_moll`, `EnergyMoll.lean`

1. For fixed `z` apply `HI` with `ψ_z`: `G_t(z) - G_s(z) ≤ ∫_s^t Fdel … (g u) (J u) z du` for `0 ≤ s ≤ t ≤ T`.
2. `pow_increment_le` (`p = 256`, `Real.rpow_natCast`) for `a(u) = G_{π(u)}(z)`, `π(u) = max 0 (min u T)`, `F(u) = 1_{[0,T]}(u) Fdel(u,z)`, `ϖ(u) = w u z`: `a` is constant outside `[0,T]` and `F = 0` there, so `hinc` holds for all `s ≤ t`. Result:
   `G_t^{256} w_t - G_s^{256} w_s ≤ ∫_s^t (256 G_u^{255} Fdel_u w_u + G_u^{256} ∂_u w_u) du` for each `z`.
3. Integrate in `z`. For `u ∈ [s,t]` everything vanishes off the compact set `cthickening δ 𝒦` and is bounded there (`w`, `∂_u w` are continuous on `[0,T] × compact`), so Fubini (`intervalIntegral_integral_swap` or `integral_integral_swap` on `restrict`) applies.
4. For each `u` insert `Fdel_eq` and `energy_static` with `p = 256`, `G = G_u`, `w = w u`: the bracket `256 G^{255} w (σΔG - T∇G - ∑∇·𝒥)` is at most `∫ G^{256}(T∇w + σΔw) + 128 ∫ G^{256} w |∇_v log w|² + (256·255/(2σ)+128) ∑∫G^{254}|𝒥|²w`.
   Add `∫ G^{256} ∂_u w` and collect. The monotonicity of `∫ du` needs interval integrability of both sides: bounded and measurable in `u` (from the joint measurability above and joint continuity of the derivatives of `w`).

## `Energy.lean` (δ → 0)

`energy_inequality` follows with `δ_n = 1/(n+1)`: for each `u`, `G_u → g_u` in `L¹` and bounded by `Cg`, so `∫|G^m - g^m| → 0` for `m ≥ 1`; `R_u → 0` in `L¹` (`exists_integral_norm_commK_le`); `φ⋆(Wg) → Wg` in `L¹`; `𝒥 → J` in `L²` on a compact set and `G^{254} → g^{254}` boundedly
(use `tendsto_integral_mul_of_L1`, `tendsto_integral_mul_of_sq`). `J u i` is only in `L^{256}`, not of compact support: replace `J` by `1_{𝒦'} J`, `𝒦' = cthickening 2 𝒦`; this does not change `𝒥` on `cthickening 1 𝒦`.
Dominated convergence in `u` with constants from `Cg, CJ, CW`.
