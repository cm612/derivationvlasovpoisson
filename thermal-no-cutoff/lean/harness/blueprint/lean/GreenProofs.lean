import Mathlib
import ThermalChaos.Infra.Green

/-!
# Blueprint statements for the 9 open theorems of `Infra/Green.lean` (Gate E2a)

Statements only (`sorry` proofs).  The routes, sources to copy and sizes are in
`harness/blueprint/E-PROOFS.md`, section 1.  Every auxiliary statement was checked for
`C < 0`, `a` outside `(0,1/16)`, empty sets, `N` small, `x` on the singular set, `ρ` not a density.
`[R]` = near the 150-line limit.  Definitions: only `per` (periodisation) and `Mfun`, `formIntegral`,
which the plan needs; everything else is a frozen E2a name.
-/

namespace ThermalChaos.GreenProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Periodisation over `ℤ³` (Part C `Torus.periodize`, there over `latticeSub`).  Junk value: `tsum` is `0` when
not summable, so every statement using `per` assumes that `f` is supported in a ball of radius `< 1/2` (at most one
non-zero term, locally finite sum); GB4 has the explicit hypothesis, `Mfun`/`periodised` are only used with `a < 1/16`. -/
noncomputable def per (f : Pos → ℝ) (x : Pos) : ℝ := ∑' k : Fin 3 → ℤ, f (x - intVec k)

/-! ## GA. `geometry_facts` -/

/-- GA1. Wrapping.  Copy: Part C `Setting/Sanity.lean` `wrap_mem_cell_torus`, `wrap_sub_mem_lattice_torus`,
`wrap_eq_self_of_mem_cell_torus` (there with `Int.fract`; here `x - floor x`, same proof). 30 lines.
Edge: `x` on a face (`x_i = 1`) goes to `0`; `k ∈ lattice` means integer coordinates. -/
theorem ga_wrap (x : Pos) :
    wrapVec x ∈ cell ∧ x - wrapVec x ∈ lattice ∧ (x ∈ cell → wrapVec x = x) ∧
      ∀ k ∈ lattice, wrapVec (x + k) = wrapVec x := by
  sorry

/-- GA2. `cell` is measurable with volume one.  Copy verbatim (namespace change): Part C
`Infra/Torus/Periodize.lean` `unitCell_measurable`, `unitCell_volume` (+ `IsAddFundamentalDomain` for
the lattice subgroup, `unitCell_fundamental`, used in GB/GC).  30 lines. -/
theorem ga_cell : MeasurableSet cell ∧ (volume : Measure Pos) cell = 1 := by
  sorry

/-- GA3. The minimum in the periodic distance is attained at the integer shift `-floor(d+1/2)`:
`r_i = d_i - floor(d_i+1/2) ∈ [-1/2,1/2)` and `|r_i| ≤ |d_i + k_i|` for all `k_i ∈ ℤ`.  60 lines.
(`sInf` in `geometry_facts` has no junk issue: the set is non-empty, bounded below by `0`, and the minimum is attained, so
`sInf = min` by `IsLeast.csInf_eq`.) -/
theorem ga_distance_attained (x y : Pos) :
    ∃ k ∈ lattice, distance .torus x y = ‖x - y + k‖ ∧
      ∀ k' ∈ lattice, distance .torus x y ≤ ‖x - y + k'‖ := by
  sorry

/-- GA4. Lipschitz and periodicity of the periodic distance, for both geometries.  From GA3: if
`‖x-y+k‖` is the minimum then `d(x',y') ≤ ‖x'-y'+k‖ ≤ d(x,y)+‖x-x'‖+‖y-y'‖`, symmetric.  Gives continuity
(across the seam), triangle inequality (add the two minimising shifts), symmetry (`k ↦ -k`),
`d(wrap x, wrap y) = d(x,y)` (`x - wrap x ∈ lattice`).  Trap: `‖x-y‖`.  80 lines. -/
theorem ga_distance_lipschitz (g : Geometry) (x y x' y' : Pos) :
    |distance g x y - distance g x' y'| ≤ ‖x - x'‖ + ‖y - y'‖ := by
  sorry

theorem ga_distance_lattice_invariant (x y k : Pos) (hk : k ∈ lattice) :
    distance .torus (x + k) y = distance .torus x y := by
  sorry

/-- GA5. Measurability: `wrap`, `project`, `Subtype.val` embedding (`cell` measurable).  40 lines. -/
theorem ga_measurable (g : Geometry) :
    Measurable (wrap g) ∧ Measurable (project g) ∧
      MeasurableEmbedding (Subtype.val : Position g → Pos) := by
  sorry

/-! ## GB. `torusGreen_exists_unique`, `torusGreen_facts`, `torusGreen_poisson_off` -/

/-- GB1. Bridge between the coordinate Laplacian of E2a and Mathlib's (`Laplacian.laplacian`), for a
function that is `C²` at the point.  Route: `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`
with `EuclideanSpace.basisFun`; Part C `Setting/Oddness.lean` `lap_eq_sum_basis`, `lapV_eq` do this for
`(Fin 3 → ℝ)` coordinates.  Needed to quote Part C `potential_laplacian`.  60 lines. -/
theorem gb_laplacian_bridge {f : Pos → ℝ} {x : Pos} (hf : ContDiffAt ℝ 2 f x) :
    laplacian f x = Laplacian.laplacian f x := by
  sorry

/-- GB2. Periodic Green identity.  Adapt `Setting/Oddness.lean` `int_Gsq_zero` (same divergence theorem on
the cube, `integral_divergence_of_hasFDerivAt_off_countable`, `face_eq`): the flux `u ∇φ - φ ∇u` is periodic,
its divergence is `u Δφ - φ Δu`.  The cube `[-1/2,1/2]³` is replaced by `cell` through
`IsAddFundamentalDomain.setIntegral_eq`.  100 lines. -/
theorem gb_periodic_green_second {u φ : Pos → ℝ} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (pu : Periodic u) (pφ : Periodic φ) :
    ∫ x in cell, (u x * laplacian φ x - φ x * laplacian u x) = 0 := by
  sorry

/-- GB3 [R]. `Δ(1/|y|) = -4π δ` against a compactly supported `C²` test function (Newton; not in
Mathlib, not in Parts A, C, D).  Route (no spheres): `u_ε(y) = ε⁻¹ ψ(|y|/ε)` with `ψ(s) = 1/s` for `s ≥ 1`
and `ψ` smooth on `[0,1]` (use `Real.smoothTransition` (Mathlib, namespace `Real`)); (i) integration by parts twice for the
compactly supported smooth `u_ε` (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, three
coordinates); (ii) `Δu_ε = ε⁻³ k(y/ε)` with `k = Δ(ψ(|·|))` smooth, compact support in `B(0,1)`, and
`∫ k = -4π` by the radial formula `integral_fun_norm_addHaar` exactly as Part C
`Torus/Cutoff.lean` `localSource_integral`; (iii) `∫ ε⁻³ k(y/ε) φ(y) dy → -4π φ(0)` (continuity of `φ`);
(iv) `|u_ε - 1/|y|| ≤ 1/|y|` on `B(0,ε)`, `∫_{B(0,ε)} 1/|y| = 2π ε² → 0`.  Split into
(i)-(ii) 120 lines and (iii)-(iv) 100 lines. -/
theorem gb_inv_radius_distribution {φ : Pos → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ y, invRadius y * laplacian φ y = -(4 * Real.pi) * φ 0 := by
  sorry

/-- GB4. Unfolding a periodisation against a periodic factor.  Copy Part C `Torus/Periodize.lean`
`periodize_integral` (which is the case `φ = 1`; its proof is `unitCell_fundamental.setIntegral_eq` with
`centeredCell`).  `f` supported in the ball of radius `1/4`. -/
theorem gb_per_unfold {f φ : Pos → ℝ} (hf : ∀ y, 1/4 < ‖y‖ → f y = 0) (hfi : Integrable f)
    (hφ : Periodic φ) (hφc : Continuous φ) :
    ∫ x in cell, per f x * φ x = ∫ x, f x * φ x := by
  sorry

/-- GB5. Existence.  Take Part C's `Torus.potential` (copy `Infra/Torus/{Cutoff,Periodize,FourierModes,
FourierCoefficients,FourierInverse,Coulomb}.lean`, 1150 lines, with the prelude of GB-copy below) and set
it to `0` on the lattice.  Spec fields: `periodic`, `smooth`, `integrable_cell`, `zero_mean`, `singular`
(with `R = 1/8`, `h = correction - c` globally smooth) are Part C `potential_periodic`, `potential_contDiffOn`,
`potential_integrableOn`, `potential_mean`, `potential_singular`; `measurable` from continuity off the
countable closed lattice; `distribution` [R, 150 lines]: split `P = per localNewton + correction - c`;
`∫_cell correction (-Δφ) = ∫_cell (per localSource - 4π) φ` by GB2 and Part C `correction_laplacian`;
`∫_cell per localNewton (-Δφ) = -∫ localNewton Δφ = 4πφ(0) - ∫ localSource φ` by GB4 and GB3 (after
writing `localNewton = 1/r - (1-cut)/r`, the second a smooth function, integrate by parts against the
compactly supported ... see E-PROOFS); `∫_cell localSource-periodised φ` terms cancel.  Total
`4π(φ 0 - ∫_cell φ)`. -/
theorem gb_exists_spec : ∃ G, TorusGreenSpec G := by
  sorry

/-- GB6 [R]. Uniqueness.  Let `D = G₁ - G₂`.  Near each lattice point `D = h₁ - h₂` (singular clause), so
`D` agrees off the lattice with a smooth periodic `H` (value `(h₁-h₂)(0)` at the lattice).  The distribution
clause gives `∫_cell H (-Δφ) = 0` for all smooth periodic `φ`; by GB2 `∫_cell ΔH · φ = 0`; take `φ = ΔH`:
`∫ (ΔH)² = 0`, so `ΔH = 0` (`Gsq_zero_of_int` of `Oddness.lean`); `const_of_periodic_lap`
(`Oddness.lean`) gives `H = c`; zero mean gives `c = 0`; both vanish on the lattice (`diagonal`).
Hidden: the spec's `h` is only required `ContDiff` (not unique), which is why the extension `H` is built
from the difference of the two `h`'s. 100+40 lines. -/
theorem gb_spec_unique {G₁ G₂ : Pos → ℝ} (h₁ : TorusGreenSpec G₁) (h₂ : TorusGreenSpec G₂) :
    G₁ = G₂ := by
  sorry

/-- GB7. Reflection.  `G(-x)` satisfies the spec: periodic, `diagonal` (`-lattice = lattice`), smooth,
integrable and zero mean (cell and `-cell` are both fundamental domains: GB-copy `unitCell_fundamental`
and `-cell`), `distribution` (apply it to `φ ∘ neg`, `laplacian (φ ∘ neg) = laplacian φ ∘ neg`),
`singular` (`h ∘ neg`).  Then `torusGreen_facts` evenness = GB6.  80 lines. -/
theorem gb_spec_neg {G : Pos → ℝ} (h : TorusGreenSpec G) : TorusGreenSpec (fun x => G (-x)) := by
  sorry

/-! ## GC. `green_bounds` -/

/-- GC1. Torus bounds, near and far.  Near the lattice (`d < R/2`): `G = 1/|x| + h(x)` with `h` smooth,
`|∇(1/r)| = r⁻²`, `‖Hess(1/r)‖ ≤ 3 r⁻³` (Part C `Infra/ODE/RegKernel.lean` `hasFDerivAt_norm_inv`,
`gradient_div_norm`, `fderiv_K_whole_le`: `‖fderiv K‖ ≤ 4|εc| r⁻³`); far (`d ≥ R/2`): continuous function on
the compact set (periodicity reduces to `unitCube`, `exists_lattice_shift`; Part C `bound_region_torus` does
exactly this for `K` and `fderiv K`).  Lower bound `-C`: `1/r > 0`, `h` bounded.  Evenness from GB7.
Periodicity of `∇G` and `Hess G` (`fderiv_K_add_torus` there).  120 lines. -/
theorem gc_torus_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∉ lattice,
      -C ≤ torusGreen x ∧ |torusGreen x| ≤ C * (1 + (distance .torus x 0)⁻¹) ∧
      ‖gradient torusGreen x‖ ≤ C * (1 + (distance .torus x 0) ^ (-2 : ℝ)) ∧
      ‖fderiv ℝ (gradient torusGreen) x‖ ≤ C * (1 + (distance .torus x 0) ^ (-3 : ℝ)) := by
  sorry

/-- GC2. Trap: explicit.  `gradient invRadius x = -(‖x‖⁻¹^3) • x` (`gradient_div_norm` with `a = 1`),
`‖fderiv (gradient invRadius) x‖ ≤ 3‖x‖⁻¹^3` (Hessian `3 x x^T/r⁵ - I/r³`; Part C
`fderiv_K_whole_le` gives the constant `4`).  50 lines.  Note `distance (.trap ω) x 0 = ‖x‖`. -/
theorem gc_trap_bounds (x : Pos) (hx : x ≠ 0) :
    gradient invRadius x = (-(‖x‖⁻¹ ^ 3)) • x ∧
      ‖fderiv ℝ (gradient invRadius) x‖ ≤ 4 * ‖x‖⁻¹ ^ 3 := by
  sorry

/-- GC3. Cell translation: for a periodic `F` integrable on the cell and every lift `x`,
`∫_{y ∈ cell} F(x-y) = ∫_cell F`  (`y ↦ F(x-y)` is periodic, `IsAddFundamentalDomain.setIntegral_eq`, then
`y ↦ -y`).  The left side is written against `positionMeasure .torus` (`MeasurableEmbedding.integral_map`
for the comap, GA5).  40 lines. -/
theorem gc_cell_translate {F : Pos → ℝ} (hF : Periodic F) (hi : IntegrableOn F cell) (x : Pos) :
    ∫ y, F (x - y.val) ∂(positionMeasure .torus) = ∫ y in cell, F y := by
  sorry

/-- GC4. Row integrals of the singular powers, uniform in `x` and in the density.  Near/far split at radius
`1/4` (torus) or `1` (trap): near part `M ∫_{B(0,r)} |z|^{-s} = M 4π r^{3-s}/(3-s)` (Part A
`integral_rpow_norm_ball`, `integrableOn_rpow_norm_ball`, `s < 3`), far part `≤ r^{-s}` times total mass
`1`.  Torus: GC3 turns `∫_cell d(x-y,0)^{-s} dy` into the centred cell integral.  Integrability: Part A
`integrableOn_rpow_norm_ball` + bounded far part.  `s ∈ {1,2}` only.  100 lines.  The bound `B` depends on `M`
only (`M < 0` is excluded by `0 < M`; `probabilityDensity` makes `ρ ≤ M` a.e.). -/
theorem gc_row_power (g : Geometry) (hg : ValidGeometry g) (s : ℝ) (hs : s = 1 ∨ s = 2)
    (M : ℝ) (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g M ρ → ∀ x : Position g,
      Integrable (fun y : Position g => (distance g (x.val - y.val) 0) ^ (-s)) (mu g ρ) ∧
      (∫ y, (distance g (x.val - y.val) 0) ^ (-s) ∂mu g ρ) ≤ B := by
  sorry

/-! ## GD. `mollifier_facts` -/

/-- GD1 (Newton's shell theorem, general radial form) [R].  For a bounded, non-negative, integrable radial
`ν`, `∫ ν(y)/|x-y| dy = ∫ ν(y)/max(|x|,|y|) dy`.  Route: polar decomposition
`Measure.measurePreserving_homeomorphUnitSphereProd` and the formula of `integral_fun_norm_addHaar`; the sphere
average `∫_{S²} |x - sω|⁻¹ dσ(ω) = 4π / max(|x|, s)` by rotating `x` to `r e₁`, the cosine density `1/2` on
`[-1,1]` (Archimedes; cylinder coordinates in `ℝ³ = ℝ × ℝ²` if the sphere measure is inconvenient:
`∫ f(|y|, ⟨y,e⟩) dy = 2π ∫∫ f(√(z²+ρ²), z) ρ dρ dz`), and the elementary integral
`∫_{-1}^1 (r²+s²-2rsu)^{-1/2} du = (r+s-|r-s|)/(rs)`; the case `r = s` is an improper integral.
Consequences: `euclidH ≥ 0` (`≤ 1/|x|` since `max ≥ |x|` and `∫ν = 1`) and `= 0` for `|x| ≥ 2a` (equality
for `ν` supported in `B(0,|x|)`).  Hidden hypotheses: boundedness (local integrability of the product),
`ν ≥ 0` (for the Tonelli step).  Not used for `x = 0` by the caller but true there.  Split:
sphere average 120, Fubini/assembly 80. -/
theorem gd_newton_shell {ν : Pos → ℝ} (hrad : ∀ x y, ‖x‖ = ‖y‖ → ν x = ν y) (hnn : ∀ y, 0 ≤ ν y)
    (hb : ∃ B, ∀ y, ν y ≤ B) (hint : Integrable ν) (x : Pos) :
    Integrable (fun y => ‖x - y‖⁻¹ * ν y) ∧
      ∫ y, ‖x - y‖⁻¹ * ν y = ∫ y, (max ‖x‖ ‖y‖)⁻¹ * ν y := by
  sorry

/-- GD2. E2a `bump x = if ‖x‖ < 1 then exp(-(1-‖x‖²)⁻¹) else 0` equals `expNegInvGlue (1 - ‖x‖²)` (Mathlib root-namespace
`expNegInvGlue`, `expNegInvGlue.contDiff`, `expNegInvGlue.pos_of_pos`, `expNegInvGlue.zero_of_nonpos`): smooth,
`≥ 0`, support `{‖x‖ < 1}`, `∫ bump ∈ (0,∞)` (positive on `‖x‖ < 1/2`, continuous, compact support);
`eta a` by `integral_comp_smul` (Haar scaling, `a³`), radial, support `‖x‖ < a`, `∫ eta a = 1`.  The
normalisation fails for `a ≤ 0` (`a = 0`: division by `0`), hence the hypothesis `0 < a`.  80 lines. -/
theorem gd_eta_facts (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (eta a) ∧ (∀ x, 0 ≤ eta a x) ∧ (∀ x y, ‖x‖ = ‖y‖ → eta a x = eta a y) ∧
      (∀ x, a ≤ ‖x‖ → eta a x = 0) ∧ HasCompactSupport (eta a) ∧ ∫ x, eta a x = 1 := by
  sorry

/-- GD3. `nu a = eta a * eta a`: smooth (Mathlib `HasCompactSupport.contDiff_convolution_right` with
`L = lsmul`; the E2a `nu` is written as an integral, `convolution_eq`), `≥ 0`, support `‖x‖ < 2a`
(triangle inequality), mass one (Tonelli), radial (an orthogonal `R` with `R x = y` exists for equal norms:
`Submodule.reflection_sub`; `eta ∘ R = eta` and `R` preserves volume).  80 lines. -/
theorem gd_nu_facts (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (nu a) ∧ (∀ x, 0 ≤ nu a x) ∧ (∀ x y, ‖x‖ = ‖y‖ → nu a x = nu a y) ∧
      (∀ x, 2 * a ≤ ‖x‖ → nu a x = 0) ∧ HasCompactSupport (nu a) ∧ ∫ x, nu a x = 1 := by
  sorry

/-! ## GE. `green_split` -/

/-- GE1. Smoothness of the convolution of a locally integrable kernel with a smooth compactly supported
function; `F = green g` is locally integrable (trap: Part A `integrableOn_rpow_norm_ball`, `s = 1`; torus:
periodic and integrable on the cell, `ge`: cover a ball by finitely many translated cells).  Needed with
`F x ↦ F (x - y)` (reflection `y ↦ x - y`), i.e. `smoothGreen g a = green g ⋆ nu a`.  50 lines. -/
theorem ge_smooth (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothGreen g a) := by
  sorry

/-- GE2. `|smoothGreen g a x| ≤ C/a` uniformly for `0 < a < 1/16`: trap by GD1 (`≤ 1/|x|` and the cut at
`2a`: `1/(2a)` far, `‖nu‖∞ ≤ C a⁻³` times `∫_{B(0,2a)} 1/|y| = 8π a²` near); torus by `|G| ≤ C(1+1/d)`
(GC1) and the same split.  `C` independent of `a`: `a < 1/16` makes `1 ≤ 1/(16a)`.  60 lines. -/
theorem ge_smooth_bound (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ x, |smoothGreen g a x| ≤ C / a := by
  sorry

/-- GE3. `shortGreen`: measurable (tsum of measurable terms; at most one non-zero term for `2a < 1/8`:
`‖x + k‖ < 2a` and `‖x + k'‖ < 2a` give `‖k - k'‖ < 1`), even (`k ↦ -k`; `euclidH` even), `0 ≤ · ≤
1/d` (value `euclidH (nearRepresentative x)`; GD1), `= 0` for `d ≥ 2a`.  Evenness of `smoothGreen`:
`nu` even, `green` even (GB7).  70 lines. -/
theorem ge_short_props (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) :
    Measurable (shortGreen g a) ∧ (∀ x, smoothGreen g a (-x) = smoothGreen g a x) ∧
      (∀ x, shortGreen g a (-x) = shortGreen g a x) ∧
      ∀ x, 0 ≤ shortGreen g a x ∧ shortGreen g a x ≤ (distance g x 0)⁻¹ ∧
        (2 * a ≤ distance g x 0 → shortGreen g a x = 0) := by
  sorry

/-- GE4 [R]. The split identity on the torus.  `D = G - G⋆ν - H_per`.  Near a lattice point
`G = 1/r + h`, `H_per = 1/r - (1/r)⋆ν` (GD1: `1/r⋆ν = 1/r` for `r ≥ 2a`, and `H = 1/r - 1/r⋆ν` on `r < 2a`),
so `D = h - G⋆ν + (1/r)⋆ν` is smooth across the lattice (both convolutions smooth, GE1).  Laplacians off
the lattice: `ΔG = 4π` (`torusGreen_poisson_off`), `Δ(G⋆ν)(x) = ∫ G(y) Δν(x-y) dy = 4π - 4π ν_per(x)`
(GB-distribution with `φ = per (ν(x-·))`), `ΔH_per = -Δ((1/r)⋆ν) = 4π ν_per` on the punctured ball
(GB3 with `φ = ν(x - ·)`, `x ≠ 0`; outside `r ≥ 2a` both sides `0`).  So `ΔD = 0` off `ℤ³`, `D` is
`C²` and periodic: `const_of_periodic_lap` (`Oddness.lean`).  Edge: the identity is only claimed off the
lattice (`green` is `0` there by convention).  Trap: `c = 0`, trivial.  150 lines, split
(Laplacian of `G⋆ν`; Laplacian of `H_per`; assembly). -/
theorem ge_torus_split (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) :
    ∃ c : ℝ, ∀ x ∉ lattice,
      torusGreen x = smoothGreen .torus a x + shortGreen .torus a x + c := by
  sorry

/-- GE5. Row integrals of `shortGreen`: `0 ≤ short ≤ 1/d`, support in `d < 2a`, so
`∫ short(x-y) dμ ≤ M ∫_{d<2a} d⁻¹ = 8π M a²` and `∫ short² ≤ M ∫_{d<2a} d⁻² = 8π M a` (Part A
`integral_rpow_norm_ball` with `s = 1, 2`, `r = 2a`; torus via GC3-style translation of the cell to the centred
cell).  Integrability: bounded by an integrable majorant.  60 lines. -/
theorem ge_short_rows (g : Geometry) (hg : ValidGeometry g) (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ, probabilityDensity g M ρ →
      ∀ x : Position g,
        Integrable (fun y : Position g => shortGreen g a (x.val - y.val)) (mu g ρ) ∧
        Integrable (fun y : Position g => (shortGreen g a (x.val - y.val)) ^ 2) (mu g ρ) ∧
        (∫ y, shortGreen g a (x.val - y.val) ∂mu g ρ) ≤ C * a ^ 2 ∧
        (∫ y, (shortGreen g a (x.val - y.val)) ^ 2 ∂mu g ρ) ≤ C * a := by
  sorry

/-! ## GF. `smooth_positive_form`, `smooth_B_lower` -/

/-- The smoothed signed density `M = η_a * (Σ δ_{X_i} - N μ)` of the K3 proof: for the torus periodised.
`periodised g f` is `per f` on the torus and `f` for the trap. -/
noncomputable def periodised (g : Geometry) (f : Pos → ℝ) (x : Pos) : ℝ :=
  match g with
  | .torus => per f x
  | .trap _ => f x

noncomputable def Mfun (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ} (X : Fin N → Position g)
    (x : Pos) : ℝ :=
  (∑ i, periodised g (eta a) (x - (X i).val)) -
    (N : ℝ) * ∫ y, periodised g (eta a) (x - y.val) ∂mu g ρ

/-- The quadratic form of a kernel against `M` on the integration domain: `cell × cell` on the torus,
`ℝ³ × ℝ³` for the trap. -/
noncomputable def formIntegral (g : Geometry) (K : Pos → ℝ) (M : Pos → ℝ) : ℝ :=
  match g with
  | .torus => ∫ x in cell, ∫ y in cell, K (x - y) * (M x * M y)
  | .trap _ => ∫ x, ∫ y, K (x - y) * (M x * M y)

/-- GF1 [R]. Trap: `∫∫ |x-y|⁻¹ M(x) M(y) ≥ 0` for `M` bounded, integrable, mass zero.  Route: Gaussian
subordination `1/r = π^{-1/2} ∫_0^∞ t^{-1/2} e^{-t r²} dt` (substitution `u = r√t`; Mathlib Gaussian integral
`integral_gaussian`); for each `t`, `e^{-t|x-y|²} = (4t/π)^{3/2} ∫ e^{-2t|x-z|²} e^{-2t|y-z|²} dz`
(completing the square, `integral_gaussian` on `EuclideanSpace` through `PiLp` and three one-variable
integrals), so the `t`-form is `(4t/π)^{3/2} ∫ (∫ e^{-2t|x-z|²}M(x)dx)² dz ≥ 0`.  Tonelli/Fubini on
`(x,y,t)` justified by the absolutely convergent integral `∫∫ |M(x)||M(y)|/|x-y|` (near part `B ‖M‖₁ · 2π r²`,
far part `‖M‖₁²/r`).  No sign assumption on `M` beyond mass zero (the Gaussian form is positive
semidefinite for every `M`; mass zero is only used to make the form finite for the trap's `1/r` at
infinity: here finiteness already holds, so `∫M = 0` is in fact unnecessary — kept for symmetry with the torus).
250 lines, split in three (subordination identity; Gaussian form; Fubini). -/
theorem gf_trap_form_nonneg {M : Pos → ℝ} (hM : Measurable M) (hb : ∃ B, ∀ x, |M x| ≤ B)
    (hi : Integrable M) :
    Integrable (fun p : Pos × Pos => ‖p.1 - p.2‖⁻¹ * (M p.1 * M p.2)) ∧
      0 ≤ ∫ x, ∫ y, ‖x - y‖⁻¹ * (M x * M y) := by
  sorry

/-- GF2 [R]. Torus: `∫_cell ∫_cell G(x-y) M(x) M(y) ≥ 0` for smooth periodic `M` with `∫_cell M = 0`.
Route: `U(x) = ∫_cell G(x-y) M(y) dy = ∫_cell G(y) M(x-y) dy` is smooth and periodic (differentiate under the
integral: `M` smooth with bounded derivatives, `G` integrable on the cell; GC3), and
`ΔU(x) = ∫_cell G(y) Δ_y[M(x-y)] dy = -4π (M(x) - 0)` by the `distribution` clause with
`φ(y) = M(x-y)` (smooth periodic, `∫_cell φ = 0`).  Then `∫_cell U M = (1/4π) ∫_cell U (-ΔU)
= (1/4π) ∫_cell |∇U|² ≥ 0`: GB2 with `u = φ = U`, i.e. `∫ U ΔU = -∫ |∇U|²` (the flux computation of
`Oddness.lean` `int_Gsq_zero` gives `∫ |∇U|² + ∫ U ΔU = 0`).  The mass-zero hypothesis is essential
(`M = 1` gives `∫_cell∫_cell G(x-y) = 0` fine, but the distribution identity needs `∫M = 0`; with mass
`m ≠ 0` the form is `m²·(mean of G) ... = 0` only by luck).  Fubini for the double integral on the cell is
trivial: bounded `M`, `G ∈ L¹(cell)`.  200 lines, split (smoothness of `U`; Poisson for `U`; energy). -/
theorem gf_torus_form_nonneg {M : Pos → ℝ} (hM : ContDiff ℝ (⊤ : ℕ∞) M) (hp : Periodic M)
    (h0 : ∫ x in cell, M x = 0) :
    0 ≤ ∫ x in cell, ∫ y in cell, torusGreen (x - y) * (M x * M y) := by
  sorry

/-- GF3a. The identity behind the K3 proof: for `X : Fin N → Position g`, `ρ` a density,
`Σ_i Σ_j centered μ (smoothGreen) (X i) (X j) = formIntegral g (green g) (Mfun ..)`.
Expand `Mfun`: `∫∫ G(x-y) η(x-X_i) η(y-X_j) = (G ⋆ η ⋆ η)(X_i - X_j) = smoothGreen(X_i - X_j)` (η even; the E2a
`nu = η * η`, Tonelli with the locally integrable `G`); the cross terms give `rowMean`, the last
`∫ rowMean dμ`; total `Σ_{ij}[h - rowMean_i - rowMean_j + ∫ rowMean]` = `centered`.  Torus: unfold the
periodisations over `cell × cell` by GB4 (twice).  Requires `probabilityDensity` (so `∫ ρ = 1`; for `ρ` of mass
`≠ 1` the form is not the centred one, and `M` would not have mass zero).  `N = 0`: both sides `0` (empty sums;
`Mfun = 0`).  120 lines [R].  Integrability caveat (coordinator, task 11): `Mfun` is periodic on the torus, so it is NOT
integrable on `ℝ³`; the integrability statements are therefore given per geometry in GF3b/GF3c.
Shorter route (chief, 2026-12-24): apply the potential to one factor first.  `u_p = P(η_a)(·−p)`, `R = ∫ u_y dμ(y)`, `M = Σ_i (u_{X_i} − R)`, `V = green ⋆ η_a` (over `ℝ³`): continuous and
bounded.  (1) `∫_D G(x−y) u_q(y) dy = V(x−q)` (torus: `ge_per_unfold_general`, no continuity needed).  (2) `∫_D u_p(x) V(x−q) dx = (V ⋆ η_a)(p−q) = smoothGreen(p−q)`.  (3) all the averages in
`μ` are Fubini with bounded continuous integrands, except `∫_D G(x−y) R(y) dy = ∫ V(x−z) dμ(z)` (`G` integrable on the cell, resp. against compact support, `u` bounded). -/
theorem gf_form_expansion (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (N : ℕ) (X : Fin N → Position g) :
    ∑ i, ∑ j, centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X j) =
      formIntegral g (green g) (Mfun g a ρ X) := by
  sorry

/-- GF3b. Properties of `Mfun` needed by GF1 (trap): measurable, bounded (`ρ ≤ Cρ` a.e., `‖η‖∞ < ∞`), integrable on
`ℝ³` (finite sum of translates of the compactly supported `η` minus `N` times a convolution of `η` with a probability
measure), total mass `N - N = 0` (Tonelli, `∫ η = 1`, `∫ ρ = 1`; `N = 0` trivial). 70 lines. -/
theorem gf_Mfun_trap (ω : ℝ) (hω : 0 < ω) (Cρ : ℝ) (hC : 0 < Cρ)
    (ρ : Position (.trap ω) → ℝ) (hρ : probabilityDensity (.trap ω) Cρ ρ) (a : ℝ) (ha : 0 < a)
    (ha' : a < 1/16) (N : ℕ) (X : Fin N → Position (.trap ω)) :
    Measurable (Mfun (.trap ω) a ρ X) ∧ (∃ B, ∀ x, |Mfun (.trap ω) a ρ X x| ≤ B) ∧
      Integrable (Mfun (.trap ω) a ρ X) ∧ ∫ x, Mfun (.trap ω) a ρ X x = 0 := by
  sorry

/-- GF3c. Properties of `Mfun` needed by GF2 (torus): smooth, periodic, and mass zero on the CELL (`∫_cell`; it is not
integrable on `ℝ³`).  Smoothness: `per (eta a)` is a locally finite sum of smooth translates (support radius
`a < 1/16`), the `ρ`-average is smooth by differentiation under the integral (bounded derivatives of `eta`, probability
measure).  Periodicity: `per f (x+k) = per f x` by reindexing the tsum (summable by the support bound).  Mass:
`∫_cell per η(x - y) dx = ∫ η = 1` by GB4 with `φ = 1`.  `N = 0`: `Mfun = 0`.  90 lines. -/
theorem gf_Mfun_torus (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position .torus → ℝ)
    (hρ : probabilityDensity .torus Cρ ρ) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (N : ℕ)
    (X : Fin N → Position .torus) :
    ContDiff ℝ (⊤ : ℕ∞) (Mfun .torus a ρ X) ∧ Periodic (Mfun .torus a ρ X) ∧
      ∫ x in cell, Mfun .torus a ρ X x = 0 := by
  sorry

/-- GF4. Algebra of the diagonal subtraction (`smooth_B_lower`): for a symmetric array `c`,
`Σ_{i<j} c_ij = (Σ_{i,j} c_ij - Σ_i c_ii)/2`.  Pure `Finset` computation (`N = 0, 1` included: both sides `0`
resp. `c_00 - c_00 = 0`).  15 lines. -/
theorem gf_pair_sum_symm {N : ℕ} (c : Fin N → Fin N → ℝ) (hc : ∀ i j, c i j = c j i) :
    ∑ i, ∑ j ∈ Finset.Ioi i, c i j = ((∑ i, ∑ j, c i j) - ∑ i, c i i) / 2 := by
  sorry

/-- GF5. Pointwise bound of the centred smooth kernel: `|centered μ h x y| ≤ 4 C/a` if `|h| ≤ C/a`
everywhere (`rowMean` and `∫ rowMean` are averages of `h` against a probability measure).  Hidden:
`μ` must be a probability measure, `h` measurable and bounded (so all integrals are genuine).  `C < 0` is
impossible since `|h| ≥ 0`.  20 lines. -/
theorem gf_centered_bound {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (hm : Measurable (Function.uncurry h)) (B : ℝ) (hB : ∀ x y, |h x y| ≤ B)
    (x y : α) : |centered ν h x y| ≤ 4 * B := by
  sorry

end ThermalChaos.GreenProofs
