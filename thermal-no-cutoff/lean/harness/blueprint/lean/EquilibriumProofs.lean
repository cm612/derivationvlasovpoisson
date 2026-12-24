import Mathlib
import ThermalChaos.Setting.Equilibrium
import ThermalChaos.Infra.Green

/-!
# Blueprint statements for the 7 open theorems of `Setting/Equilibrium.lean` (Gate E2a)

Statements only (`sorry`).  Routes, sizes and truth checks: `harness/blueprint/E-PROOFS.md`, section 4.
Part A (`CoulombCutoff`) is imported (`kernelConv`, `kernelConv_logLipschitz`, `norm_kernelConv_le`, `holder_fderiv_kernelConv`,
`norm_iteratedFDeriv_two_kernelConv_le`, `exists_flow_of_lipschitz`, `continuous_flow`, `flow_unique`, `vlasovFlow_measurePreserving`,
`map_withDensity_of_measurePreserving`, `integral_rpow_norm_ball`).  Parts C and D are copied with provenance.
Dependencies on the Green and Flow blueprints (`gc_row_power`, `gb_per_unfold`, `gc_cell_translate`, `fe_potential_sup`, `fd_*`) are quoted by name only.
`[R]` = risky / at the 150-line limit.
-/

namespace ThermalChaos.EquilibriumProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-! ## EA. `mu_probability`, `thermalNorm_facts` -/

/-- Extension of a density on `Position g` to `Pos` (trap: identity; torus: periodic extension through `wrap`).  Used to apply Part A (`ℝ³`). -/
noncomputable def extend (g : Geometry) (ρ : Position g → ℝ) (x : Pos) : ℝ := ρ (wrap g x)

/-- EA1. `mu_probability` itself: `mu g ρ univ = ∫⁻ ofReal (ρ x) ∂positionMeasure = ofReal (∫ ρ) = 1`
(`ofReal_integral_eq_lintegral_ofReal`, needs `0 ≤ ρ` a.e. and integrable, both in `probabilityDensity`).  10 lines.  Hidden point: `ρ` may be negative
on a null set (then `ofReal ρ = 0` there, `∫ ρ` unaffected). -/
theorem ea_mu_univ (g : Geometry) (C : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g C ρ) : mu g ρ univ = 1 := by
  sorry

/-- EA2. The potential is measurable on all of `Pos` (`StronglyMeasurable.integral_prod_right'`, `green` measurable) and bounded (`fe_potential_sup`).  30 lines. -/
theorem ea_potential_measurable (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) : Measurable (potential g ρ) := by
  sorry

/-- EA3. Gaussian facts: for `c > 0`, `x ↦ exp(−c‖x‖²)` is integrable on `Pos` with integral `(π/c)^{3/2}` (Mathlib `GaussianFourier`,
`integral_cexp_neg_mul_sq_norm` / `integrable_cexp_neg_mul_sq_norm`; real version through `Complex.ofReal`), and `∫ maxwell β = 1`
(`(β/2π)^{3/2}·(2π/β)^{3/2}`, needs `β > 0`).  30 lines. -/
theorem ea_gaussian (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : Pos => Real.exp (-c * ‖x‖ ^ 2)) ∧ ∫ x : Pos, Real.exp (-c * ‖x‖ ^ 2) = (Real.pi / c) ^ (3 / 2 : ℝ) := by
  sorry

theorem ea_maxwell (β : ℝ) (hβ : 0 < β) : Integrable (maxwell β) volume ∧ ∫ v, maxwell β v = 1 := by
  sorry

/-- EA4. Shape bounds (`thermalNorm_facts`): `|potential| ≤ U₀` (`fe_potential_sup`, `U₀` depends on `(g,C)` only), so
`e^{−βU₀ − βW} ≤ shape ≤ e^{βU₀ − βW}`; torus `W = 0` and `positionMeasure univ = 1`; trap `e^{−βω²‖x‖²/2}` integrable (EA3).  Positivity of the norm:
`shape > 0` pointwise and the lower bound `e^{−βU₀}∫e^{−βW} > 0`.  `β > 0` is needed for integrability in the trap (for `β < 0` the shape is not integrable); `s` of either sign.
Measurability of the shape: EA2.  50 lines. -/
theorem ea_shape_bounds (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ → ∀ x : Pos,
      Real.exp (-β * U₀ - β * W g x) ≤ thermalShape g s β ρ x ∧ thermalShape g s β ρ x ≤ Real.exp (β * U₀ - β * W g x) := by
  sorry

/-! ## EB. `potential_bounds` [R] (about 300 lines) -/

/-- EB1 [R]. Continuity of the force: for a probability density `ρ ≤ C` the map `w ↦ ∫ gradient (green g) (w − y) dμ(y)` is continuous on `Pos` (genuine integrals:
`|∇G(z)| ≤ C₁(1 + d(z)^{-2})`, `gc_row_power` with `s = 2`).  Route: split `∇G = k₁ + k₂`, `k₁ = ∇G · χ(d/ε)` supported where `d < ε`
(`∫|k₁(w − y)| dμ ≤ C C₁ 4π ε` uniformly in `w`: Part A `integral_rpow_norm_ball`, `s = 2`; torus via `gc_cell_translate`), `k₂ = ∇G(1−χ(d/ε))` bounded and continuous on `Pos`;
`w ↦ ∫ k₂(w−y)dμ(y)` is continuous by dominated convergence (`continuous_of_dominated`, probability measure); uniform limit of continuous functions as `ε → 0`
(`TendstoUniformly.continuous`).  Part A `kernelConv_logLipschitz` is the trap special case.  Hidden: `ρ` bounded, otherwise `∫|∇G|ρ` can be infinite.  120 lines [R]. -/
theorem eb_force_continuous (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) :
    Continuous (fun w : Pos => ∫ y, gradient (green g) (w - y.val) ∂mu g ρ) := by
  sorry

/-- EB2 [R]. Fundamental theorem along segments.  For `x, h : Pos`: `U(x+h) − U(x) = ∫_0^1 ⟪F(x + t h), h⟫ dt` with `F` the force of EB1.  For `y` off the finite union of
segments `x + [0,1]h − k` (null), `t ↦ green g (x + t h − y)` is `C^1`, `G(x+h−y) − G(x−y) = ∫_0^1 ⟪∇G(x+th−y), h⟫ dt` (`intervalIntegral.integral_eq_sub_of_hasDerivAt`); integrate in `μ`;
Fubini justified by `∫_0^1 ∫ |∇G(x+th−y)| dμ dt ≤ B₂` (`gc_row_power`, `s = 2`, uniform in the shift).  Hidden: the exceptional `y` set depends on `(x,h)` and is `μ`-null since
`μ ≪ volume` (density `ρ` bounded) and a finite union of segments is a null set in `ℝ³`.  100 lines [R]. -/
theorem eb_segment (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) (x h : Pos) :
    potential g ρ (x + h) - potential g ρ x =
      ∫ t in (0 : ℝ)..1, inner ℝ (∫ y, gradient (green g) (x + t • h - y.val) ∂mu g ρ) h := by
  sorry

/-- EB3. `C¹` and the gradient formula, assembly of `potential_bounds`: `(1/‖h‖)|U(x+h) − U(x) − ⟪F(x),h⟫| ≤ sup_{t∈[0,1]}‖F(x+th) − F(x)‖ → 0` (EB1, EB2) so `fderiv U = ⟪F,·⟫`,
continuous: `ContDiff ℝ 1`.  Bounds: `|U| ≤ U₀` (`fe_potential_sup`) and `‖F(x)‖ ≤ ∫‖∇G(x−y)‖dμ ≤ B₂` (`gc_row_power`).  `B` depends on `(g, C)` only.  40 lines. -/
theorem eb_potential_c1 (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ → ContDiff ℝ 1 (potential g ρ) ∧
      (∀ x, gradient (potential g ρ) x = ∫ y, gradient (green g) (x - y.val) ∂mu g ρ) ∧
      ∀ x, |potential g ρ x| + ‖gradient (potential g ρ) x‖ ≤ B := by
  sorry

/-! ## EC. `equilibrium_regular` [R] (about 450 lines) -/

/-- EC1. Reduction to the canonical representative: `mu g ρ = mu g ρ̃` for `ρ =ᵐ ρ̃ := canonicalRho` (`withDensity_congr_ae`), hence `potential g ρ = potential g ρ̃`.
Hidden: `canonicalRho` depends on `ρ` only through `potential g ρ`, i.e. through `mu g ρ`.  30 lines. -/
theorem ec_canonical_rep (g : Geometry) (s : Sign) (β C : ℝ) (ρ : Position g → ℝ) (heq : Equilibrium g s β C ρ) :
    mu g ρ = mu g (fun x => canonicalRho g s β ρ x.val) ∧
      potential g ρ = potential g (fun x => canonicalRho g s β ρ x.val) := by
  sorry

/-- EC2. `canonicalRho` is `C¹` and positive when `potential` is `C¹`; `gradient canonicalRho = β · canonicalRho · E` (chain rule: `∇(−β(W − sU)) = β(−∇W + s∇U) = βE`).  Positivity needs `thermalNorm > 0`
(`thermalNorm_facts`).  30 lines. -/
theorem ec_canonical_c1 (g : Geometry) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) (ρ : Position g → ℝ)
    (hU : ContDiff ℝ 1 (potential g ρ)) (hN : 0 < thermalNorm g s β ρ) :
    ContDiff ℝ 1 (canonicalRho g s β ρ) ∧ (∀ x, 0 < canonicalRho g s β ρ x) ∧
      ∀ x, gradient (canonicalRho g s β ρ) x = (β * canonicalRho g s β ρ x) • E g s ρ x := by
  sorry

/-- EC3. Uniform bounds of the canonical density and of `‖x‖ ρ̃` (for the Lipschitz constant and `∫‖∇ρ̃‖`): with `U₀` from EA4, trap:
`ρ̃(x) ≤ e^{2βU₀} (βω²/2π)^{3/2} e^{−βω²‖x‖²/2}` (numerator `≤ e^{βU₀ − βW}`, denominator `thermalNorm ≥ e^{−βU₀}(2π/(βω²))^{3/2}`); torus `ρ̃ ≤ e^{2βU₀}` (cell has volume `1`).
Statement: `ρ̃ ≤ K₀`, `‖x‖ρ̃(x) ≤ K₁`, constants depend on `(g, s, β, C)` only, before `ρ`.  40 lines.
Correction (chief, 2026-12-24): the second bound is for the trap only; on the torus `ρ̃` is periodic and `‖x‖ρ̃` is unbounded (found by haikuC62).  EC6
needs it only for the trap force `-ω² x`. -/
theorem ec_canonical_bounds (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) :
    ∃ K₀ K₁ : ℝ, 0 < K₀ ∧ 0 < K₁ ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ → ∀ x : Pos,
      canonicalRho g s β ρ x ≤ K₀ ∧ (∀ ω : ℝ, g = .trap ω → ‖x‖ * canonicalRho g s β ρ x ≤ K₁) := by
  sorry

/-- EC4 [R]. Local Coulomb decomposition: `green g = Gs + P(N_χ)` with `N_χ(x) = χ(‖x‖)/‖x‖` (smooth cutoff, `χ = 1` on `[0,r₀]`, `0` from `2r₀`, `2r₀ < 1/8`),
`P = id` (trap) or the lattice periodisation (torus, at most one term nonzero), and `Gs` `C^∞` on all of `Pos` with all derivatives bounded.  Trap: `Gs = (1−χ)/‖x‖`.  Torus:
`Gs = green − P(N_χ)`, smooth across the lattice by the singular clause of the spec (`G = 1/r + h` on `B(0,R)`, take `2r₀ ≤ R`) and off the lattice by `torusGreen_facts`; derivative bounds
by periodicity.  Source: Part C `Infra/Torus/Cutoff.lean` (`newtonCut`, `localNewton`), `Periodize.lean` (`periodize`, `periodize_near_zero`), `Coulomb.lean` (`potential_singular`).
Statement written with an arbitrary cutoff function `χ`.  100 lines [R]. -/
theorem ec_local_split (g : Geometry) (hg : ValidGeometry g) :
    ∃ (χ : ℝ → ℝ) (Gs : Pos → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r, r ≤ 1 / 32 → χ r = 1) ∧ (∀ r, 1 / 16 ≤ r → χ r = 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) Gs ∧ (∀ n : ℕ, ∃ K : ℝ, ∀ x, ‖iteratedFDeriv ℝ n Gs x‖ ≤ K) ∧
      ∀ x, x ∉ singularSet g → green g x = Gs x + (match g with
        | .torus => ∑' k : Fin 3 → ℤ, (fun z : Pos => χ ‖z‖ * ‖z‖⁻¹) (x - WithLp.toLp 2 (fun i => (k i : ℝ)))
        | .trap _ => χ ‖x‖ * ‖x‖⁻¹) := by
  sorry

/-- EC5 [R]. `C²` regularity of the potential from a Lipschitz density.  If `extend g ρ` is `C¹`, bounded by `R` and `L`-Lipschitz on `Pos` and `ρ` is a probability density, then
`potential g ρ ∈ C²` and `‖iteratedFDeriv ℝ 2 (potential g ρ) x‖ ≤ K (R + L + 1)`, `K` depending on `g` only.  Route: EC4 gives `U = Gs ∗ μ + N ∗ ρ̃_loc` (torus: unfold the periodisation,
`∫_cell ρ(y) Σ_k N(x − y − k) dy = ∫_{ℝ³} ρ̃(y) N(x−y) dy`, `gb_per_unfold`).  Smooth part: differentiate under the integral (bounded derivatives of `Gs`, finite `μ`).  Singular part: with a smooth
compactly supported `Θ = 1` on `B(0, R_x + 3)`, for `x ∈ B(0,R_x)`: `N ∗ ρ̃ = N ∗ (Θρ̃)` and `1/r = N + (1−χ)/r` give `∇(N ∗ (Θρ̃)) = −kernelConv 1 (Θρ̃) − ∇((1−χ)/r) ∗ (Θρ̃)`;
the first is `C¹` with Hölder gradient by Part A `holder_fderiv_kernelConv` (`Θρ̃` bounded, integrable, `α`-Hölder since Lipschitz and bounded: `|Δρ| ≤ min(2R, L|Δx|) ≤ (2R+L)|Δx|^α`), Hessian bound
Part A `norm_iteratedFDeriv_two_kernelConv_le` (needs `Θρ̃ ∈ C¹`), the second is smooth.  Hidden: Part A is for `ℝ³` only, and `kernelConv ω ρ = ∫ ρ(y) ω (x−y)/|x−y|³ dy` has the sign opposite to `∇(1/r ∗ ρ)`.
150 lines [R] (split: smooth part; localisation and `Θ`; assembly).
Better route (chief, 2026-12-24; no integration by parts, no Hölder theory, nothing from Part A).  `eb_potential_c1` gives `∇U(x) = ∫ ∇green(x−y) dμ(y)`.  For a fixed vector `e` put
`M_e(z) = fderiv N z e`, `|M_e| ≤ K‖e‖ ‖z‖⁻²` on `‖z‖ ≤ 1/16`, `0` outside, so `M_e ∈ L¹`.  Off the singular set `fderiv green · e = fderiv Gs · e + P(M_e)` (locally finite sum), hence
`fderiv U x e = ∫ fderiv Gs (x−y) e dμ(y) + ∫_{ℝ³} M_e(z) ρ̃(x−z) dz` (torus: `gb_per_unfold` with `f = M_e`, `φ(z) = ρ̃(x−z)`).  Both terms are differentiated under the integral, the
derivative falling on `∇Gs` and on `ρ̃ ∈ C¹`: bounds `K₂‖e‖` and `L ‖M_e‖₁`.  -/
theorem ec_potential_c2 (g : Geometry) (hg : ValidGeometry g) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R L : ℝ) (ρ : Position g → ℝ), probabilityDensity g C ρ →
      ContDiff ℝ 1 (extend g ρ) → (∀ x, |extend g ρ x| ≤ R) → (∀ x y, |extend g ρ x - extend g ρ y| ≤ L * ‖x - y‖) →
      ContDiff ℝ 2 (potential g ρ) ∧ ∀ x, ‖iteratedFDeriv ℝ 2 (potential g ρ) x‖ ≤ K * (R + L + 1) := by
  sorry

/-- EC6. Assembly of `equilibrium_regular` clauses 1-4: from EC1, EB3 (`C¹`), EC2, EC3: `ρ̃` is `C¹` with `‖∇ρ̃‖ = βρ̃‖E‖ ≤ β(K₀B + ω²K₁)` bounded, hence Lipschitz; EC5 gives `U ∈ C²`;
then `canonicalRho = exp(−β(W − sU))/Z ∈ C²`; `fderiv E = −ω²·id + s·Hess U` (`W = ω²‖x‖²/2` or `0`), norm `≤ ω² + K(R+L+1)` uniformly in `ρ`.  `B` before `ρ`.  50 lines. -/
theorem ec_regular_assembly (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β C ρ →
      ContDiff ℝ 2 (canonicalRho g s β ρ) ∧ (∀ x, 0 < canonicalRho g s β ρ x) ∧ ContDiff ℝ 2 (potential g ρ) ∧
      ∀ x, ‖fderiv ℝ (E g s ρ) x‖ ≤ B := by
  sorry

/-- EC7. Stationarity and normalisations (last four clauses): the derivative of `ρ̃(x) m(w)` along the tangent `(w, E(x))` is `β ρ̃ m (⟪E,w⟫ − ⟪w,E⟫) = 0` (`∇ρ̃ = βρ̃E`, `∇m = −βwm`).
`maxwell` clauses: EA3.  `IsProbabilityMeasure (phaseLaw g β ρ)`: `phaseMeasure = positionMeasure.prod volume`, `∫ρ · ∫maxwell = 1` (`lintegral_prod`, `lintegral_withDensity_eq_lintegral_mul`).  40 lines. -/
theorem ec_stationary (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β C ρ) (hreg : ContDiff ℝ 1 (canonicalRho g s β ρ)) :
    Integrable (maxwell β) volume ∧ (∫ v, maxwell β v) = 1 ∧ IsProbabilityMeasure (phaseLaw g β ρ) ∧
      (∀ z : LiftPhase, fderiv ℝ (fun w : LiftPhase => canonicalRho g s β ρ w.1 * maxwell β w.2) z (z.2, E g s ρ z.1) = 0) := by
  sorry

/-! ## ED. `referenceFlow_facts` (about 330 lines) -/

/-- ED1. `E` is globally Lipschitz: `‖fderiv E‖ ≤ B` (`equilibrium_regular`) on the convex `Pos` (`Convex.lipschitzWith_of_nnnorm_fderiv_le`; `E` differentiable since `potential ∈ C²`, `W` polynomial).  15 lines. -/
theorem ed_E_lipschitz (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β C ρ) : ∃ L : NNReal, LipschitzWith L (E g s ρ) := by
  sorry

/-- ED2. Global existence, uniqueness, continuity (Part A): the field `(v, E x)` is the autonomous `vlasovField` of Part A with `G = E`; `exists_flow_of_lipschitz` (`IsFlow`), `flow_unique`
(uniqueness among `HasDerivAt` solutions on all of `ℝ`), `continuous_flow` (joint continuity); `referenceLift` is the flow because `Classical.choose` selects a solution and solutions are unique.
Clauses 1 and 2 of `referenceFlow_facts`.  40 lines. -/
theorem ed_reference_exists_unique (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β C ρ) :
    (∀ z, ∃! γ, IsReferenceTrajectory g s ρ z γ) ∧
      Continuous (fun p : ℝ × LiftPhase => referenceLift g s ρ p.1 p.2) := by
  sorry

/-- ED3. Liouville on the lift and exact invariance of the density: Part A `vlasovFlow_measurePreserving` with `G = E` (autonomous, continuous, Lipschitz) gives `Φ_t` volume preserving on
`LiftPhase`; `f(z) = ρ̃(z.1) maxwell(z.2)` has derivative `0` along the flow (EC7) so `f ∘ Φ_t = f`; hence `(volume.withDensity (ofReal f)).map Φ_t = volume.withDensity (ofReal f)`
(Part A `map_withDensity_of_measurePreserving` with `S = Φ_{-t}`, `hemb` from the homeomorphism).  60 lines. -/
theorem ed_lift_invariance (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β C ρ) (t : ℝ) :
    (volume.withDensity (fun z : LiftPhase => ENNReal.ofReal (canonicalRho g s β ρ z.1 * maxwell β z.2))).map
        (fun z => referenceLift g s ρ t z) =
      volume.withDensity (fun z : LiftPhase => ENNReal.ofReal (canonicalRho g s β ρ z.1 * maxwell β z.2)) := by
  sorry

/-- ED4 [R]. Descent to the cell.  Trap: `lift`/`project` are the identification `Position (.trap ω) = univ ≃ Pos` (measurable equivalence preserving `volume`, `MeasurableEquiv.subtypeUnivEquiv`), so ED3 gives the claim.
Torus: `E` is periodic (`potential` periodic, `W = 0`), so `Φ_t (z + (k,0)) = Φ_t z + (k,0)` (uniqueness) and `T_t = project ∘ Φ_t ∘ lift`.  For measurable `A ⊆ Phase`,
`λ(T_t⁻¹ A) = Σ_{k∈ℤ³} λ(D ∩ Φ_t⁻¹(A + k))` with `D = cell × ℝ³` and `λ` the invariant measure of ED3; by invariance `λ(D ∩ Φ_t⁻¹(A+k)) = λ(Φ_t(D) ∩ (A + k)) = λ((Φ_t(D) − k) ∩ A)` (`λ` periodic as `f` is);
the sets `Φ_t(D) − k = Φ_t(D − k)` tile `ℝ³ × ℝ³` (`Φ_t` bijective, `D − k` tile), so the sum is `λ(A)`.  Uses `IsAddFundamentalDomain` for the lattice acting on positions (Part C `box_isAddFundamentalDomain`).
Hidden: the density in `phaseLaw` is the input `ρ`, equal to `canonicalRho` only `positionMeasure`-a.e. (`withDensity_congr_ae`).  Measurability of `referenceFlow t`: continuity of `referenceLift` + measurable `wrap`
(GA5).  150 lines [R]. -/
theorem ed_descent (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β C ρ) (t : ℝ) :
    Measurable (referenceFlow g s ρ t) ∧ MeasurePreserving (referenceFlow g s ρ t) (phaseLaw g β ρ) (phaseLaw g β ρ) := by
  sorry

/-! ## EE. `torus_equilibrium` -/

/-- EE1. Cell mean: for every `x : Pos`, `∫ y, torusGreen (x − y.val) ∂positionMeasure .torus = 0`: `y ↦ G(x−y)` is periodic, integrable on the cell, `gc_cell_translate` gives `∫_cell G(x−y) dy = ∫_cell G = 0` (`zero_mean`).
20 lines. -/
theorem ee_cell_mean (x : Pos) : ∫ y, torusGreen (x - y.val) ∂(positionMeasure .torus) = 0 := by
  sorry

/-- EE2. `torus_equilibrium` assembly: `ρ ≡ 1`, `C = 1`: `positionMeasure univ = volume cell = 1`; `mu .torus 1 = positionMeasure`; `potential ≡ 0` (EE1), `thermalShape = exp(−β(0 − s·0)) = 1`, `thermalNorm = ∫ 1 = 1`, so
`canonicalRho ≡ 1`.  Both signs, any `β` (`β > 0` is not even used).  30 lines. -/
theorem ee_canonical_one (s : Sign) (β : ℝ) : canonicalRho .torus s β (fun _ => 1) = fun _ => 1 := by
  sorry

/-! ## EF. `trap_equilibrium_example` [R] (about 350 lines) -/

/-- EF1 [R]. `ω`-UNIFORM bound of the trap potential.  Quantifier hazard: the frozen `potential_bounds` constant depends on `g = .trap ω`, while `β₀` is chosen BEFORE `ω = β^{-1/2}`; hence the frozen
statement cannot be quoted here (not a STATEMENT_ISSUE).  `green (.trap ω) = invRadius` for every `ω`, so for `0 ≤ ρ ≤ C₀`, mass `1`: `∫ ρ(y)/‖x−y‖ dy ≤ C₀ ∫_{B(x,1)} ‖x−y‖⁻¹ + ∫ρ = 2π C₀ + 1` (Part A
`integral_rpow_norm_ball`, `s = 1`, `r = 1`: `4π·1²/2 = 2π`).  25 lines. -/
theorem ef_trap_potential_sup (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (ω : ℝ) (ρ : Position (.trap ω) → ℝ), probabilityDensity (.trap ω) C₀ ρ → ∀ x : Pos,
      |potential (.trap ω) ρ x| ≤ B₀ := by
  sorry

/-- EF2. The closed set `K = {ρ continuous, 0 ≤ ρ ≤ 2 maxwell 1, ∫ρ = 1}` (with `βω² = 1`): each member is a probability density with bound `2` (`maxwell 1 ≤ (2π)^{-3/2} < 1`), so EF1 with `C₀ = 2` applies.
`K` is non-empty (`ρ = maxwell 1`) and complete for the weighted sup norm `‖f‖_w = sup |f|/maxwell 1` (`BoundedContinuousFunction` after division by the continuous positive `maxwell 1`).  40 lines. -/
theorem ef_set_facts (ω : ℝ) (hω : 0 < ω) (ρ : Position (.trap ω) → ℝ) (hc : Continuous ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hb : ∀ x, ρ x ≤ 2 * maxwell 1 x.val) (h1 : ∫ x, ρ x ∂positionMeasure (.trap ω) = 1) :
    probabilityDensity (.trap ω) 2 ρ := by
  sorry

/-- EF3 [R]. The map `T ρ = canonicalRho (.trap ω) s β ρ` preserves `K` for `βω² = 1`, `β ≤ β₁`: `shape = exp(−‖x‖²/2) e^{sβU}` and `maxwell 1 x = (2π)^{-3/2} e^{−‖x‖²/2}`, so
`T ρ x = maxwell 1 x · e^{sβ U_ρ(x)} / ∫ maxwell 1 · e^{sβ U_ρ}`; with `|U_ρ| ≤ B₀` (EF1, `C₀ = 2`, absolute): `T ρ ≤ e^{2βB₀} maxwell 1 ≤ 2 maxwell 1` for `β ≤ β₁ := ln 2/(2B₀)`;
`∫ T ρ = 1` by definition of `thermalNorm` (positive: `thermalNorm_facts`); continuity of `T ρ` from continuity of `U_ρ` (EB1/EB3 for `ρ ∈ K`).  60 lines. -/
theorem ef_map_maps (s : Sign) : ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β : ℝ, 0 < β → β ≤ β₁ → ∀ ω : ℝ, 0 < ω → β * ω ^ 2 = 1 →
    ∀ ρ : Position (.trap ω) → ℝ, Continuous ρ → (∀ x, 0 ≤ ρ x) → (∀ x, ρ x ≤ 2 * maxwell 1 x.val) →
      (∫ x, ρ x ∂positionMeasure (.trap ω) = 1) →
      Continuous (fun x : Position (.trap ω) => canonicalRho (.trap ω) s β ρ x.val) ∧
      (∀ x : Position (.trap ω), 0 ≤ canonicalRho (.trap ω) s β ρ x.val ∧
        canonicalRho (.trap ω) s β ρ x.val ≤ 2 * maxwell 1 x.val) ∧
      ∫ x, canonicalRho (.trap ω) s β ρ x.val ∂positionMeasure (.trap ω) = 1 := by
  sorry

/-- EF4 [R]. Contraction in the weighted norm: `|Tρ(x) − Tρ'(x)| ≤ κ β maxwell 1 (x) · sup_y |ρ − ρ'|(y)/maxwell 1(y)`, `κ` absolute.  `|U_ρ(x) − U_ρ'(x)| ≤ ‖ρ−ρ'‖_w ∫ maxwell 1(y)/‖x−y‖ dy ≤ ‖ρ−ρ'‖_w (2π(2π)^{-3/2} + 1)`
(near/far split as EF1); `|e^a − e^{a'}| ≤ e^{max}|a − a'|`; normaliser `Z_ρ = ∫ maxwell 1 e^{sβU_ρ} ∈ [e^{−βB₀}, e^{βB₀}]` (mass of `maxwell 1` is `1`), `|Z_ρ − Z_ρ'| ≤ e^{βB₀} β ‖U_ρ − U_ρ'‖_∞`.
Hence the Lipschitz constant of `T` in `‖·‖_w` is `≤ κ β ≤ 1/2` for `β ≤ β₂ := 1/(2κ)`, absolute and chosen before `ω`.  The `sup` is finite (both functions bounded by `2 maxwell 1`, so the quotient is `≤ 4`; `iSup` of a bounded real
family: no junk value).  100 lines [R]. -/
theorem ef_contraction (s : Sign) : ∃ β₂ κ : ℝ, 0 < β₂ ∧ 0 < κ ∧ ∀ β : ℝ, 0 < β → β ≤ β₂ → ∀ ω : ℝ, 0 < ω → β * ω ^ 2 = 1 →
    ∀ ρ ρ' : Position (.trap ω) → ℝ, Continuous ρ → Continuous ρ' → (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 2 * maxwell 1 x.val) →
      (∀ x, 0 ≤ ρ' x ∧ ρ' x ≤ 2 * maxwell 1 x.val) → (∫ x, ρ x ∂positionMeasure (.trap ω) = 1) →
      (∫ x, ρ' x ∂positionMeasure (.trap ω) = 1) → ∀ x : Position (.trap ω),
        |canonicalRho (.trap ω) s β ρ x.val - canonicalRho (.trap ω) s β ρ' x.val| ≤
          κ * β * maxwell 1 x.val * ⨆ y : Position (.trap ω), |ρ y - ρ' y| / maxwell 1 y.val := by
  sorry

/-- EF5. Assembly: `β₀ := min β₁ β₂`; for `β ≤ β₀` set `ω = β^{-1/2}` (`βω² = 1`); Banach fixed point `ρ = Tρ` in `K` (Mathlib `ContractingWith.exists_fixedPoint` on the complete metric space `K`); then
`Equilibrium (.trap ω) s β 2 ρ`: density (EF2), `gibbs` since `ρ = canonicalRho ρ` pointwise, and `ρ ≤ 2 maxwell 1` by membership.  `s` of either sign.  60 lines. -/
theorem ef_assembly (s : Sign) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ →
      ∃ ω : ℝ, 0 < ω ∧ β * ω ^ 2 = 1 ∧
        ∃ ρ : Position (.trap ω) → ℝ, Equilibrium (.trap ω) s β 2 ρ ∧ ∀ x, ρ x ≤ 2 * maxwell 1 x.val := by
  sorry

end ThermalChaos.EquilibriumProofs
