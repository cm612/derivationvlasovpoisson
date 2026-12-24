import RepulsiveChaos.Fast.Passages
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Blueprint statements for the module `Fast` (`Fast/Metric.lean`, `Fast/Passages.lean`)

Statements only (`sorry` proofs); the proof sketches, sizes, the order of coding and the checks of the
twelve frozen statements are in `harness/blueprint/FAST-PROOFS.md`.  The twelve frozen theorems are not
restated here: each is the assembly of the lemmas listed in its section.

Quantifier convention: every `∃ C` precedes all trajectory data (`n d p a P H s rho c ...`); constants
depend only on the explicitly listed parameters (`d`, `D`, `Delta`, `sigma`, `B`, `c`, `alpha`).

Parts: A generic AC calculus; M1 softmax regularity; M2 variance lower bound; M3 gap-metric along
AC curves; M4 marked metric bound; M5 trimming; P1 durations and ranks; P2 exterior discard;
P3 speed geometry; P4 impact geometry; P5 weighted triple tensor; P6 impact budget; P7 passage bound.
-/

namespace RepulsiveChaos.FastProofs

open MeasureTheory Set
open Classical
open scoped ENNReal

/-! ## Part A. Absolutely continuous calculus in the form used by `StressData.vel_ode`
(the same statements as `A1`, `A2` of `STRESS-CHORD.md`, with `Icc`-integrals) -/

/-- (A1) `g t = g 0 + ∫_{[0,t]} γ` gives a vector valued AC function: `‖g x - g y‖ ≤ |G x - G y|` with
`G t = ∫_{[0,t]} ‖γ‖`, then `absolutelyContinuousOnInterval_iff` (epsilon-delta). -/
theorem ac_of_Icc_integral_repr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g γ : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hγ : IntegrableOn γ (Icc 0 T))
    (hg : ∀ t ∈ Icc 0 T, g t = g 0 + ∫ s in Icc 0 t, γ s) :
    AbsolutelyContinuousOnInterval g 0 T := by
  sorry

/-- (A2) The same hypotheses give `g' = γ` almost everywhere on `[0,T]` (Lebesgue differentiation,
`IntervalIntegrable.ae_hasDerivAt_integral`; `Icc` and interval integrals agree). -/
theorem hasDerivAt_ae_of_Icc_integral_repr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g γ : ℝ → E} {T : ℝ} (hγ : IntegrableOn γ (Icc 0 T))
    (hg : ∀ t ∈ Icc 0 T, g t = g 0 + ∫ s in Icc 0 t, γ s) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasDerivAt g (γ t) t := by
  sorry

/-- (A3) Squared increment of an AC function from an a.e. bound on its derivative:
Cauchy-Schwarz (`integral_deriv_eq_sub`, `sq_integral_le`/Hölder in `ℝ≥0∞`); needs no integrability of `E`. -/
theorem ac_sq_increment {g : ℝ → ℝ} {T C : ℝ} (hC : 0 ≤ C)
    (hg : AbsolutelyContinuousOnInterval g 0 T) (E : ℝ → ℝ)
    (hE : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), |deriv g t| ^ 2 ≤ C * E t) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      ENNReal.ofReal |g b - g a| ^ 2 ≤
        ENNReal.ofReal (C * (b - a)) * ∫⁻ t in Icc a b, ENNReal.ofReal (E t) := by
  sorry

/-! ## Part M1. Softmax tests (`softmax_test_facts`) -/

section Softmax
variable {d : ℕ}

/-- The integrand `exp((⟨ξ,z⟩ - a(ξ))/u)`. -/
noncomputable def softmaxWeight (φ : Space d → ℝ) (center : Space d) (R u : ℝ) (z ξ : Space d) : ℝ :=
  Real.exp ((inner ℝ ξ z - supportingCost φ center ξ R) / u)

/-- The normaliser `Z_u(z)`. -/
noncomputable def softmaxZ (φ : Space d → ℝ) (center : Space d) (R u : ℝ) (z : Space d) : ℝ :=
  ∫ ξ in Metric.closedBall (0 : Space d) 1, softmaxWeight φ center R u z ξ

/-- The mean slope `E_{P_{u,z}}[⟨ξ,h⟩]`. -/
noncomputable def softmaxMean (φ : Space d → ℝ) (center : Space d) (R u : ℝ) (z h : Space d) : ℝ :=
  (∫ ξ in Metric.closedBall (0 : Space d) 1, inner ℝ ξ h * softmaxWeight φ center R u z ξ) /
    softmaxZ φ center R u z

/-- The variance `Var_{P_{u,z}}(⟨ξ,h⟩)`. -/
noncomputable def softmaxVar (φ : Space d → ℝ) (center : Space d) (R u : ℝ) (z h : Space d) : ℝ :=
  (∫ ξ in Metric.closedBall (0 : Space d) 1, (inner ℝ ξ h) ^ 2 * softmaxWeight φ center R u z ξ) /
      softmaxZ φ center R u z - softmaxMean φ center R u z h ^ 2

/-- The sublevel set `C_s = {ξ ∈ B_1 : D_ξ(z) ≤ s}`. -/
def levelSet (φ : Space d → ℝ) (center z : Space d) (R s : ℝ) : Set (Space d) :=
  {ξ | ξ ∈ Metric.closedBall (0 : Space d) 1 ∧ supportGap φ center ξ z R ≤ s}

/-- (M1.1) The maximum defining `a(ξ)` is attained on the closed ball and `a` is a supremum of affine
functions of `ξ` (compact ball, continuous function, `IsCompact.exists_isMaxOn`; `sSup` equals the max). -/
theorem supportingCost_spec {φ : Space d → ℝ} (hφ : ConvexLip φ) (center ξ : Space d) {R : ℝ}
    (hR : 0 ≤ R) :
    (∃ z ∈ Metric.closedBall center R, supportingCost φ center ξ R = inner ℝ ξ z - φ z) ∧
    ∀ z ∈ Metric.closedBall center R, inner ℝ ξ z - φ z ≤ supportingCost φ center ξ R := by
  sorry

/-- (M1.2) `ξ ↦ a(ξ)` is convex and Lipschitz with constant `‖center‖ + R` (sup of affine maps
`ξ ↦ ⟨ξ,z⟩ - φ z`, each `(‖center‖+R)`-Lipschitz), hence continuous and measurable. -/
theorem supportingCost_convex_lipschitz {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d)
    {R : ℝ} (hR : 0 ≤ R) :
    ConvexOn ℝ univ (fun ξ => supportingCost φ center ξ R) ∧
      LipschitzWith (Real.toNNReal (‖center‖ + R)) (fun ξ => supportingCost φ center ξ R) := by
  sorry

/-- (M1.3) Gap facts: for `z` in the ball and `ξ ∈ B_1`: `0 ≤ D_ξ(z) ≤ 4R`, and `D_ξ(z) = 0` when `ξ` is a
support slope at `z` (`φ z₀ - φ z - ⟨ξ,z₀ - z⟩` with `z₀` the maximiser, then 1-Lipschitz twice).
The gap is convex in `ξ` (convex `a` plus a linear term). -/
theorem supportGap_facts {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d) {R : ℝ}
    (hR : 0 ≤ R) {z : Space d} (hz : z ∈ Metric.closedBall center R) :
    (∀ ξ ∈ Metric.closedBall (0 : Space d) 1,
      0 ≤ supportGap φ center ξ z R ∧ supportGap φ center ξ z R ≤ 4 * R) ∧
    (∀ ξ ∈ supportSlopes φ z, supportGap φ center ξ z R = 0) ∧
    ConvexOn ℝ univ (fun ξ => supportGap φ center ξ z R) := by
  sorry

/-- (M1.4) The integrand is continuous, integrable on the closed ball, and the normaliser is strictly
positive and finite, for every `z`, `u > 0`, `R > 0` (continuous positive function on a compact set of
positive volume; `d ≥ 1`). -/
theorem softmax_weight_facts (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d)
    {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z : Space d) :
    Continuous (softmaxWeight φ center R u z) ∧
    IntegrableOn (softmaxWeight φ center R u z) (Metric.closedBall (0 : Space d) 1) ∧
    0 < softmaxZ φ center R u z := by
  sorry

/-- (M1.5) Smoothness `C^∞` of `z ↦ u log Z_u(z)`.  Write `exp((⟨ξ,z⟩ - a(ξ))/u) = g(ξ) exp(⟨ξ,z⟩/u)` with the
continuous bounded density `g(ξ) = exp(-a(ξ)/u)`; the measure `ν = volume.withDensity (ofReal ∘ g)` on the ball is
finite and `(z,ξ) ↦ exp(⟨ξ,z⟩/u)` is jointly smooth, so `ContDiff.parametric_integral` applies
(`integral_withDensity_eq_integral_smul`); `Z_u > 0` and `Real.contDiff_log`. -/
theorem softmax_contDiff (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d)
    {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    ContDiff ℝ (⊤ : ℕ∞) (softmaxTest φ center R u) := by
  sorry

/-- (M1.6) Gradient is the mean slope and the Hessian form is the covariance divided by `u`
(differentiate under the integral twice, quotient rule; `quad f z h = ⟪Df'(z) h, h⟫`). -/
theorem softmax_derivs (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d)
    {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z h : Space d) :
    inner ℝ (gradient (softmaxTest φ center R u) z) h = softmaxMean φ center R u z h ∧
    quad (softmaxTest φ center R u) z h = u⁻¹ * softmaxVar φ center R u z h := by
  sorry

/-- (M1.7) Convexity (Hölder: `integral_mul_le_Lp_mul_Lq_of_nonneg`, or `Var ≥ 0`), gradient of norm `≤ 1`
(a mean of vectors of the unit ball) and Hessian norm `≤ 1/u` (`Var ≤ ‖h‖²`). -/
theorem softmax_convexLip_hessian (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d)
    {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    ConvexLip (softmaxTest φ center R u) ∧
    ∀ z, ‖fderiv ℝ (gradient (softmaxTest φ center R u)) z‖ ≤ u⁻¹ := by
  sorry

end Softmax


/-! ## Part M2. Variance lower bound for the softmax (the heart of `convex_gap_metric`) -/

section Variance
variable {d : ℕ}

/-- (M2.1) Level sets: `C_s` is convex, compact, contains every support slope at `z` (for `s ≥ 0`), has positive
volume for `s > 0` (`ζ ∈ C_s`, `supportGap` is continuous in `ξ` by M1.2, and `B_1 ∩ ball(ζ, ε)` has positive
volume: take the segment from `ζ` to `0`), and the contraction `ξ ↦ ζ + (ξ - ζ)/t` about a support slope `ζ`
maps `C_{ts}` into `C_s` (convexity of the gap in `ξ`, M1.3, and `gap(ζ) = 0`), so `|C_{ts}| ≤ t^d |C_s|`. -/
theorem levelSet_facts (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d) {R : ℝ}
    (hR : 0 < R) {z : Space d} (hz : z ∈ Metric.closedBall center R) :
    (∀ s, Convex ℝ (levelSet φ center z R s)) ∧ (∀ s, IsCompact (levelSet φ center z R s)) ∧
    (∀ s, 0 ≤ s → supportSlopes φ z ⊆ levelSet φ center z R s) ∧
    (∀ s, 0 < s → 0 < volume (levelSet φ center z R s)) ∧
    ∀ s, 0 < s → ∀ t : ℝ, 1 ≤ t →
      volume (levelSet φ center z R (t * s)) ≤
        ENNReal.ofReal (t ^ d) * volume (levelSet φ center z R s) := by
  sorry

/-- (M2.2) Normaliser versus the level set (layer cake): `Z_u(z) e^{-?}`: with `w(ξ) = e^{-D_ξ(z)/u}` up to the
constant factor `e^{(⟨ξ,z⟩-a)/u}` normalisation, `∫_{B_1} w ≤ C_d |C_u|` (`C_{(j+1)u} ∖ C_{ju}`, `|C_{(j+1)u}| ≤ (j+1)^d|C_u|`)
and `w ≥ e^{-1}` on `C_u`.  Hence every measurable `K ⊆ C_u` with `|K| ≥ 4^{-d}|C_u|` has `P_{u,z}`-mass `≥ c_d`. -/
theorem softmax_mass_lower (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {φ : Space d → ℝ}, ConvexLip φ → ∀ (center : Space d) {R u : ℝ}, 0 < R → 0 < u →
      ∀ {z : Space d}, z ∈ Metric.closedBall center R → ∀ {K : Set (Space d)}, MeasurableSet K →
        K ⊆ levelSet φ center z R u →
        ENNReal.ofReal (((1 : ℝ) / 4) ^ d) * volume (levelSet φ center z R u) ≤ volume K →
        c ≤ (∫ ξ in K, softmaxWeight φ center R u z ξ) / softmaxZ φ center R u z := by
  sorry

/-- (M2.3) Two clusters of probability mass force variance: `Var ≥ ν(K₁) ν(K₂) (α-β)²`
(`Var f = ½ ∬ (f(ω) - f(ω'))² dν dν`, restrict to `K₁ × K₂` and `K₂ × K₁`). -/
theorem variance_two_cluster {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : MemLp f 2 ν) {K₁ K₂ : Set Ω} (hK₁ : MeasurableSet K₁)
    (hK₂ : MeasurableSet K₂) {α β : ℝ} (hαβ : β ≤ α) (h₁ : ∀ ω ∈ K₁, α ≤ f ω)
    (h₂ : ∀ ω ∈ K₂, f ω ≤ β) :
    ν.real K₁ * ν.real K₂ * (α - β) ^ 2 ≤ ∫ ω, (f ω - ∫ ω', f ω' ∂ν) ^ 2 ∂ν := by
  sorry

/-- (M2.4) The softmax variance is bounded below by the squared width of the level set in direction `h`
(`ζ, ξ ∈ C_u`: contract `C_u` by `1/4` towards the two extreme points in direction `h`; both images lie in
`C_u` by M2.1 and have volume `4^{-d}|C_u|`; M2.2, M2.3 with the normalised weight measure on `B_1`;
`ν.real` of the two images `≥ c_d`; separation `≥ ⟨ξ - ζ, h⟩ / 2`). -/
theorem softmax_variance_lower (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {φ : Space d → ℝ}, ConvexLip φ → ∀ (center : Space d) {R u : ℝ}, 0 < R → 0 < u →
      ∀ {z : Space d}, z ∈ Metric.closedBall center R → ∀ (h ξ ζ : Space d),
        ξ ∈ levelSet φ center z R u → ζ ∈ levelSet φ center z R u →
        c * (inner ℝ (ξ - ζ) h) ^ 2 ≤ softmaxVar φ center R u z h := by
  sorry

/-- (M2.5) Summing the dyadic scales: for a support slope `ζ` at `z ∈ B` and `ξ ∈ B_1` one has
`⟨ξ-ζ,h⟩² ≤ c⁻¹ (κ + D_ξ(z)) metricEnergy`.  (`dyadic_scale_exists` gives `j` with `u = 2^jκ ∈ [κ+D, 2(κ+D)]`;
`ξ, ζ ∈ C_u`; M2.4; `quad = u⁻¹ Var` (M1.6); the other scales contribute `≥ 0` (`quad_nonneg_of_convex`).) -/
theorem energy_ge_slope_gap (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {φ : Space d → ℝ}, ConvexLip φ → ∀ (center : Space d) {R κ : ℝ}, 0 < κ → κ ≤ R →
      ∀ {z : Space d}, z ∈ Metric.closedBall center R → ∀ (h : Space d),
        ∀ ξ ∈ Metric.closedBall (0 : Space d) 1, ∀ ζ ∈ supportSlopes φ z,
          c * (inner ℝ (ξ - ζ) h) ^ 2 ≤
            (κ + supportGap φ center ξ z R) * metricEnergy φ center R κ z h := by
  sorry

/-- (M2.6) Choice of the dyadic scale: the first `2^j κ ≥ κ + D` (`D ≤ 4R`) has `j < metricScaleCount R κ`
(`κ + D ≤ 5R`, `Nat.ceil`, `Real.log` monotone) and `2^jκ ≤ 2(κ+D)`. -/
theorem dyadic_scale_exists {R κ D : ℝ} (hκ : 0 < κ) (hκR : κ ≤ R) (hD0 : 0 ≤ D) (hD : D ≤ 4 * R) :
    ∃ j : ℕ, j < metricScaleCount R κ ∧ κ + D ≤ (2 : ℝ) ^ j * κ ∧
      (2 : ℝ) ^ j * κ ≤ 2 * (κ + D) := by
  sorry

end Variance

/-! ## Part M3. The gap metric along absolutely continuous curves (`convex_gap_metric`) -/

section GapMetric
variable {d : ℕ}

/-- (M3.1) The derivative of `φ ∘ Z` at a differentiability point is `⟨ζ, Z'⟩` for every support slope `ζ`
at `Z t` (the two one-sided supporting inequalities `φ(Z u) ≥ φ(Z t) + ⟨ζ, Z u - Z t⟩`, equality at `u = t`). -/
theorem convex_comp_hasDerivAt {φ : Space d → ℝ} {Z : ℝ → Space d} {Z' : Space d} {t : ℝ}
    (hZ : HasDerivAt Z Z' t) (hφZ : DifferentiableAt ℝ (fun u => φ (Z u)) t) {ζ : Space d}
    (hζ : ζ ∈ supportSlopes φ (Z t)) :
    HasDerivAt (fun u => φ (Z u)) (inner ℝ ζ Z') t := by
  sorry

/-- (M3.2) A.e. differentiability from the integral representation: `Z` has derivative `Z' t` a.e. (A2), `φ ∘ Z` is
AC (`LipschitzWith.comp_absolutelyContinuousOnInterval`, A1) hence differentiable a.e. (`ae_differentiableAt`);
the exceptional set does not depend on `ξ`. -/
theorem curve_ae_differentiable {φ : Space d → ℝ} (hφ : ConvexLip φ) {T : ℝ} (hT : 0 ≤ T)
    {Z Z' : ℝ → Space d} (hZ' : IntegrableOn Z' (Icc 0 T))
    (hZ : ∀ t ∈ Icc 0 T, Z t = Z 0 + ∫ s in Icc 0 t, Z' s) :
    AbsolutelyContinuousOnInterval Z 0 T ∧
    AbsolutelyContinuousOnInterval (fun u => φ (Z u)) 0 T ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      HasDerivAt Z (Z' t) t ∧ DifferentiableAt ℝ (fun u => φ (Z u)) t := by
  sorry

/-- (M3.3) Pointwise bound: at a point where `Z` and `φ ∘ Z` are differentiable and `Z t ∈ B`, every
`ξ ∈ B_1` has `gapMetric ∘ Z` differentiable (the radicand is `≥ κ > 0` near `t` by continuity) with
`|deriv|² ≤ C metricEnergy`.  Proof: `deriv = ⟨ζ - ξ, Z'⟩ / (2 d_ξ)` (M3.1, `HasDerivAt.sqrt`), M2.5 with
`d_ξ² = κ + D_ξ`: `|deriv|² = ⟨ξ-ζ,Z'⟩²/(4 d_ξ²) ≤ (1/(4c)) metricEnergy`. -/
theorem gapMetric_deriv_bound (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : Space d → ℝ}, ConvexLip φ → ∀ (center : Space d) {R κ : ℝ}, 0 < κ → κ ≤ R →
      ∀ (Z : ℝ → Space d) (Z' : Space d) (t : ℝ), HasDerivAt Z Z' t →
        DifferentiableAt ℝ (fun u => φ (Z u)) t → Z t ∈ Metric.closedBall center R →
        ∀ ξ ∈ Metric.closedBall (0 : Space d) 1,
          DifferentiableAt ℝ (fun u => gapMetric φ center ξ (Z u) R κ) t ∧
          |deriv (fun u => gapMetric φ center ξ (Z u) R κ) t| ^ 2 ≤
            C * metricEnergy φ center R κ (Z t) Z' := by
  sorry

/-- (M3.4) `gapMetric ∘ Z` is AC on `[0,T]` when `Z` is AC with values in the ball (`φ ∘ Z` AC, the radicand is
`≥ κ`, `sqrt` is Lipschitz on `[κ, ∞)`). -/
theorem gapMetric_ac {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d) {R κ : ℝ} (hκ : 0 < κ)
    {T : ℝ} {Z : ℝ → Space d} (hZ : AbsolutelyContinuousOnInterval Z 0 T)
    (hball : ∀ t ∈ Icc 0 T, Z t ∈ Metric.closedBall center R) {ξ : Space d}
    (hξ : ξ ∈ Metric.closedBall (0 : Space d) 1) :
    AbsolutelyContinuousOnInterval (fun u => gapMetric φ center ξ (Z u) R κ) 0 T := by
  sorry

end GapMetric


/-! ## Part M4. `marked_metric_bound` -/

section Marked

/-- (M4.1) Ball membership: `‖frameZ - frameCenter‖ ≤ τ + ‖x_i - mean x‖ + ‖frameVec‖τ ≤ 18 N^{3D+2}` for
`τ ≤ H s ≤ 8N^D N^D`, `‖x_i - x_j‖ ≤ N^D`, `‖b‖ ≤ N^{D+2}`; this is `≤ N^{4D+6} = metricRadius` for `N ≥ 18`
(`N₀` depends on `D` only).  Uses `polyBound`, `frameZ` is `spaceTimeVector τ (projection ..)`; `n = 0` is vacuous. -/
theorem marked_ball_membership (D : ℝ) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), p.D = D → N₀ ≤ p.N →
      StressData p a → ∀ (P : CoordinateProj d) (H s : ℝ), speedScale p H → s ∈ Icc 0 p.T →
      ∀ b : Frame, ‖frameVec b‖ ≤ (p.N : ℝ) ^ (p.D + 2) → ∀ τ ∈ Icc 0 (H * s), ∀ i,
        frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) := by
  sorry

/-- (M4.2) The number of dyadic scales is `≤ C_D logScale N` (`R/κ = N^{14D+16}`, `Nat.ceil_lt_add_one`,
`Real.log_pow`, `logScale N = log (2N) ≥ log N`). -/
theorem metricScaleCount_le (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ p : StressParams, p.D = D → N₀ ≤ p.N →
      (metricScaleCount (metricRadius p) (metricKappa p) : ℝ) ≤ C * logScale p.N := by
  sorry

/-- (M4.3) For each scale the soft-maximum family of a convex-Lipschitz frame family is a valid
`FrameTests` (`softmax_test_facts`; `d + 1 ≥ 1`). -/
theorem softmax_frameTests_valid {d : ℕ} (p : StressParams) {n : ℕ} (a : StressPaths n)
    (P : CoordinateProj d) (H R u : ℝ) (hR : 0 < R) (hu : 0 < u) (c : FrameTests d)
    (hc : ∀ b ∈ c.frames, ConvexLip (c.test b)) :
    (⟨c.frames, fun b => softmaxTest (c.test b) (frameCenter a P H b) R u⟩ : FrameTests d).Valid := by
  sorry

/-- (M4.4) `quad` is quadratic in the direction, so `metricEnergy` is `2`-homogeneous in `h`, and vanishes at
`h = 0` (so `metricChord i i = 0`, whence `markedWeight i i * metricChord i i = 0`). -/
theorem metricEnergy_smul {d : ℕ} (φ : Space d → ℝ) (center : Space d) (R κ : ℝ) (z h : Space d)
    (r : ℝ) : metricEnergy φ center R κ z (r • h) = r ^ 2 * metricEnergy φ center R κ z h := by
  sorry

/-- (M4.5) Pointwise identity for a marked pair: `markedWeight * metricChord = scaledStress *
∫_0^1 metricEnergy(chord)(frameP)`, using `frameZ i - frameZ j = scaledR • frameP`
(`spaceTimeVector 0 (projection (x_i - x_j))`, linearity of `projection`) and `r * (force / r) * r = r*force`.
For `i = j` the product is `0`. -/
theorem marked_pair_identity {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d + 1) → ℝ) (i j : Fin n) :
    markedWeight p a H τ i j * metricChord p a P H τ b φ i j =
      if i = j ∨ 3 < ‖scaledW a H τ i j‖ then 0 else
        scaledStress p a H τ i j *
          ∫ u in Icc 0 1, metricEnergy φ (frameCenter a P H b) (metricRadius p) (metricKappa p)
            (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) (frameP a P H τ i j) := by
  sorry

/-- (M4.6) Velocity weights along the chord: if `‖V_i - V_j‖ ≤ 3`, `0 ≤ u ≤ 1`, then
`velocityWeight (V_i - b) ≤ e^3 velocityWeight (chord u V_i V_j - b)` and likewise for `V_j`
(`√(1+(x+3)^2) ≤ √(1+x^2) + 3`, monotonicity of `exp`). -/
theorem velocityWeight_chord_ge (V V' b : Pos) (hVV : ‖V - V'‖ ≤ 3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    velocityWeight (V - b) ≤ Real.exp 3 * velocityWeight (chord u V V' - b) ∧
    velocityWeight (V' - b) ≤ Real.exp 3 * velocityWeight (chord u V V' - b) := by
  sorry

/-- (M4.7) `stressPsi w = 1` for `‖w‖ ≤ 10` (`smoothSwitch x = 0` for `x ≤ 0`; check the exact name in
`Stress/Setting.lean`: `smoothSwitch`). -/
theorem stressPsi_eq_one {w : Pos} (hw : ‖w‖ ≤ 10) : stressPsi w = 1 := by
  sorry

/-- (M4.8) The marked integrand is dominated by `2 e^3` times the action densities of the scale families:
for `c` convex-Lipschitz frame family and `c_j = softmax family at scale 2^jκ`,
`∑_b∑_i χ_i (metricKinetic + ∑_j markedWeight metricChord) ≤ 2 e^3 ∑_{j<count} actionDensity(c_j)` pointwise
in `τ` (kinetic terms agree exactly; the ordered pair `(i,j)` is bounded by `e^3 * pressureTerm_{ij}` and `(j,i)` by
`e^3 * pressureTerm_{ij}` using M4.4-M4.7 and `∫ ω quad(chord)(P) ≥ e^{-3} χ ∫ quad(chord)(P)`;
`quad ≥ 0` by convexity). -/
theorem marked_density_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (c : FrameTests d) (hc : ∀ b ∈ c.frames, ConvexLip (c.test b)) (hlam : 0 ≤ p.lam)
    (hH : 0 < H) :
    ∑ b ∈ c.frames, ∑ i, frameChi a H τ b i *
        (metricKinetic p a P H τ b (c.test b) i +
          ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b (c.test b) i j) ≤
      2 * Real.exp 3 * ∑ j ∈ Finset.range (metricScaleCount (metricRadius p) (metricKappa p)),
        ∑ b ∈ c.frames, actionDensity p a P H τ b
          (softmaxTest (c.test b) (frameCenter a P H b) (metricRadius p)
            ((2 : ℝ) ^ j * metricKappa p)) := by
  sorry

/-- (M4.9) `actionFamily ≤ stressJ` for admissible families (`d ∈ {1,2}`), so with `stressJ < ⊤` the real
parts compare; and the integral of the sum of scale action densities is the sum of `toReal (actionFamily)`
(`action_facts`: finite, densities nonnegative and continuous; `integral_eq_lintegral_of_nonneg_ae`). -/
theorem marked_integral_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s : ℝ) (hd : d = 1 ∨ d = 2) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (hJ : stressJ p a s < ⊤) (c : FrameTests d) (hc : ∀ b ∈ c.frames, ConvexLip (c.test b)) :
    (∫ τ in Icc 0 (H * s), 2 * Real.exp 3 *
        ∑ j ∈ Finset.range (metricScaleCount (metricRadius p) (metricKappa p)),
          ∑ b ∈ c.frames, actionDensity p a P H τ b
            (softmaxTest (c.test b) (frameCenter a P H b) (metricRadius p)
              ((2 : ℝ) ^ j * metricKappa p))) ≤
      2 * Real.exp 3 * (metricScaleCount (metricRadius p) (metricKappa p) : ℝ) * stressJReal p a s := by
  sorry

end Marked

/-! ## Part M5. Trimming far frames (`trim_frame_budget`) -/

section Trim

/-- (M5.1) Lipschitz variant of `deep_excursion_family_card` (the library statement needs `C^1`, but
`scaledR` is only Lipschitz): each deep excursion has length `≥ ρ/L` (two drops of `ρ/2`), interiors are
disjoint (`deep_excursion_disjoint`), so `card ≤ L T / ρ`. -/
theorem lipschitz_deep_excursion_card {r : ℝ → ℝ} {T ρ L : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ) (hL : 0 < L)
    (hr : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |r s - r t| ≤ L * |s - t|)
    (es : Finset (ℝ × ℝ)) (hes : ∀ e ∈ es, DeepExcursion r T ρ e) :
    (es.card : ℝ) * ρ ≤ L * T := by
  sorry

/-- (M5.2) `scaledR` is `2 N^D / H`-Lipschitz on `[0, H s]` (`relR` is Lipschitz with constant `sup ‖v_i - v_j‖`
by the AC calculus Part A applied to `x`, `pos_ode`; `‖v‖ ≤ N^D` by `polyBound`). -/
theorem scaledR_lipschitz {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    ∀ x ∈ Icc 0 (H * s), ∀ y ∈ Icc 0 (H * s),
      |scaledR a H x i j - scaledR a H y i j| ≤ 2 * (p.N : ℝ) ^ p.D / H * |x - y| := by
  sorry

/-- (M5.3) At most `4 N^{2D}` retained excursions per pair (M5.1, M5.2 with `ρ ≥ 1/2`, `H s ≤ H N^D`);
the set is finite. -/
theorem retained_card_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1)
    (i j : Fin n) :
    {e : ℝ × ℝ | retainedExcursion a H s rho i j e}.Finite ∧
      (({e : ℝ × ℝ | retainedExcursion a H s rho i j e}.ncard : ℕ) : ℝ) ≤ 4 * (p.N : ℝ) ^ (2 * p.D) := by
  sorry

/-- (M5.4) Frame tail: for any finite set `F` of frames and `R ≥ 0`,
`∑_{b ∈ F, ‖b‖ > R} exp(-‖b‖) ≤ C₃ (1+R)^2 exp(-R)` with an absolute `C₃`
(lattice points in shells of `ℤ^3`, `‖b‖ ≥ ⌊‖b‖⌋`, at most `C (m+1)^2` points with `m ≤ ‖b‖ < m+1`). -/
theorem frame_tail_sum :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (F : Finset Frame) (R : ℝ), 0 ≤ R →
      ∑ b ∈ F.filter (fun b => R < ‖frameVec b‖), Real.exp (-‖frameVec b‖) ≤
        C₃ * (1 + R) ^ 2 * Real.exp (-R) := by
  sorry

/-- (M5.5) Frame weights are summable uniformly: `∑_{b ∈ F} velocityWeight (V - frameVec b) ≤ C_χ` for every
finite set of frames and every `V` (same lattice count; `velocityWeight w ≤ exp(-‖w‖)`). -/
theorem frame_weight_sum :
    ∃ Cχ : ℝ, 0 < Cχ ∧ ∀ (F : Finset Frame) (V : Pos),
      ∑ b ∈ F, velocityWeight (V - frameVec b) ≤ Cχ := by
  sorry

/-- (M5.6) Far frames in one excursion cost at most `2 C₃ (1+R)^2 exp(N^D - R)`, `R = N^{D+2}`:
`min(χ_i(e.1), χ_i(e.2)) ≤ exp(N^D - ‖b‖)` since `‖V_i‖ ≤ N^D`, and the integral of
`‖excursionVector e.2 - excursionVector e.1‖ ≤ 2` (`‖∇φ‖ ≤ 1`, `‖frameP‖ ≤ 1`, `‖n‖ = 1`). -/
theorem excursionAffine_trim :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ (P : CoordinateProj d) (H : ℝ), speedScale p H → ∀ (c : FrameTests d), c.Valid →
    ∀ (i j : Fin n) (e : ℝ × ℝ), e.1 / H ∈ Icc 0 p.T → e.2 / H ∈ Icc 0 p.T →
    excursionAffine a P H c i j e ≤ excursionAffine a P H (trimFrames p c) i j e +
      2 * C₃ * (1 + (p.N : ℝ) ^ (p.D + 2)) ^ 2 * Real.exp ((p.N : ℝ) ^ p.D - (p.N : ℝ) ^ (p.D + 2)) := by
  sorry

/-- (M5.7) `trim_frame_budget` for an arbitrary selection (needed by `fast_passage_bound`; the frozen statement
is the case `select = fun _ _ _ => True`).  Proof: `∑'` over the finite set of retained excursions
(M5.3), M5.6, `ENNReal.tsum_add`, `Finset.sum`/`ncard` count `≤ k^2 · 4N^{2D}`, and
`(1+R)^2 e^{N^D - R} 8 N^{2D} k^2 ≤ k^2` for `N ≥ N₀(D)`. -/
theorem trim_frame_budget_select (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    p.D = D → N₀ ≤ p.N → StressData p a → ∀ (P : CoordinateProj d) H s rho,
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 →
    ∀ c : FrameTests d, c.Valid → ∀ select : Fin n → Fin n → ℝ × ℝ → Prop,
      levelBudget p a P H s rho c select ≤
        levelBudget p a P H s rho (trimFrames p c) select +
          ENNReal.ofReal (C * ell p H * (p.k : ℝ) ^ 2) := by
  sorry

end Trim


/-! ## Part P1. Durations and ranks (`active_duration_finite`, `fast_ranks`) -/

section Ranks

/-- Active excursion of the pair `(i, j)` at time `τ`. -/
def ActiveAt {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n)
    (e : ℝ × ℝ) : Prop :=
  i ≠ j ∧ retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ τ ∈ Ioo e.1 e.2

/-- (P1.1) Two retained excursions of one pair that share an interior time are equal
(`deep_excursion_disjoint`; `retainedExcursion` is a `DeepExcursion` of `τ ↦ scaledR a H τ i j`). -/
theorem retained_interior_unique {n : ℕ} (a : StressPaths n) (H s rho : ℝ) (i j : Fin n)
    {e e' : ℝ × ℝ} (he : retainedExcursion a H s rho i j e) (he' : retainedExcursion a H s rho i j e')
    {τ : ℝ} (h : τ ∈ Ioo e.1 e.2) (h' : τ ∈ Ioo e'.1 e'.2) : e = e' := by
  sorry

/-- (P1.2) The `ℝ≥0∞` duration is `0` or exactly the length of the unique active excursion; in particular it is
`≤ ofReal (H s)` (`tsum` over `ℝ × ℝ` with at most one non-zero term: `tsum_eq_single`), hence `< ⊤`; this is
`active_duration_finite`. -/
theorem active_duration_cases {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ)
    (i j : Fin n) :
    ((¬ ∃ e, ActiveAt p a H s rho c τ i j e) → activeFastDurationENN p a H s rho c τ i j = 0) ∧
    ∀ e, ActiveAt p a H s rho c τ i j e →
      activeFastDurationENN p a H s rho c τ i j = ENNReal.ofReal (e.2 - e.1) := by
  sorry

/-- (P1.3) Symmetry `s_ij = s_ji` (`scaledR`, `‖scaledW‖`, `localCountM i + localCountM j`, `DeepExcursion` are
symmetric). Needed to apply row sums in both indices. -/
theorem active_duration_symm {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ)
    (i j : Fin n) :
    activeFastDurationENN p a H s rho c τ i j = activeFastDurationENN p a H s rho c τ j i := by
  sorry

/-- (P1.4) Pure rank-sum lemma: if a finite family `x ≥ 0` satisfies the rank bound
`m ≤ #{j | r ≤ x j} → r ≤ A/√m`, then `∑ x ≤ 2 A √n` and `∑ x² ≤ A² (1 + log n)`
(sort decreasingly: `x_(m) ≤ A/√m`, `∑_{m ≤ n} m^{-1/2} ≤ 2√n`, `∑ 1/m ≤ 1 + log n`). -/
theorem rank_sum_bounds {n : ℕ} (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) {A : ℝ} (hA : 0 < A)
    (hrank : ∀ r > 0, ∀ m : ℕ, 1 ≤ m → m ≤ (Finset.univ.filter (fun j => r ≤ x j)).card →
      r ≤ A / Real.sqrt m) :
    (∑ j, x j ≤ 2 * A * Real.sqrt n) ∧ (∑ j, x j ^ 2 ≤ A ^ 2 * (1 + Real.log n)) := by
  sorry

/-- (P1.5) `localCountM` is nonnegative, continuous on `[0, H s]` (`scaledR` continuous, `(1+r)^{-3}` continuous
for `r ≥ 0`), and counts neighbours: if `S ⊆ {j ≠ i}` has `scaledR a H τ i j ≤ 1` on `S` then
`#S / 8 ≤ localCountM a H τ i`. -/
theorem localCountM_facts {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    (∀ τ, 0 ≤ localCountM a H τ i) ∧ ContinuousOn (fun τ => localCountM a H τ i) (Icc 0 (H * s)) ∧
    ∀ (τ : ℝ) (S : Finset (Fin n)), (∀ j ∈ S, j ≠ i ∧ scaledR a H τ i j ≤ 1) →
      (S.card : ℝ) / 8 ≤ localCountM a H τ i := by
  sorry

/-- (P1.6) Rank threshold with an absolute constant: if `m` labels `j` have active excursions `e_j ∋ τ` of length
`≥ r`, then `ℓ m r² ≤ 32 c`.  Proof: each `e_j` contains `[τ, τ + r/2]` or `[τ - r/2, τ]`; at least `⌈m/2⌉`
labels share one side `I`; on `I` all of them have `scaledR ≤ ρ ≤ 1` (so `(1+r)^{-3} ≥ 1/8`, `localCountM_facts`),
hence `localCountM i ≥ m/16` on `I`; `fastPassage` for one of them gives `ℓ r (r/2) (m/16) ≤ c`. -/
theorem fast_rank_threshold :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H * s), ∀ i : Fin n, ∀ r > 0, ∀ m : ℕ, 1 ≤ m →
        m ≤ (Finset.univ.filter (fun j => r ≤ activeFastDuration p a H s rho c τ i j)).card →
        r ≤ C / Real.sqrt (ell p H * m) := by
  sorry

/-- (P1.7) First two rank statements with an absolute `C` (no dependence on `D`):
threshold (P1.6), and `ℓ ∑_j s_ij ≤ C √(ℓ k)` by `rank_sum_bounds` with `A = C₁/√ℓ`, `n ≤ k`. -/
theorem fast_ranks_core :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H * s), ∀ i : Fin n,
      (∀ r > 0, ∀ m : ℕ, 1 ≤ m →
        m ≤ (Finset.univ.filter (fun j => r ≤ activeFastDuration p a H s rho c τ i j)).card →
        r ≤ C / Real.sqrt (ell p H * m)) ∧
      ell p H * (∑ j, activeFastDuration p a H s rho c τ i j) ≤ C * Real.sqrt (ell p H * p.k) := by
  sorry

/-- (P1.8) Third rank statement: `ℓ ∑ s_ij² ≤ C₁² (1 + log k) ≤ C_D logScale N` (`k ≤ N^D`). -/
theorem fast_ranks_sq (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.D = D → StressData p a →
      ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H * s), ∀ i : Fin n,
      ell p H * (∑ j, (activeFastDuration p a H s rho c τ i j) ^ 2) ≤ C * logScale p.N := by
  sorry

end Ranks

/-! ## Part P2. `fast_exterior_discard` -/

section Discard

/-- (P2.1) Absolute cost of one excursion: `excursionDirection ≤ 1` (`crossNorm` of unit vectors, Cauchy-Schwarz),
`excursionAffine ≤ 2 ∑_b χ_i(e.1) ≤ 2 C_χ` (`‖∇φ‖ ≤ 1`, `‖frameP‖ ≤ 1`, `frame_weight_sum`). -/
theorem excursion_cost_le :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (P : CoordinateProj d) (H s rho : ℝ), speedScale p H → ∀ (c : FrameTests d), c.Valid →
      ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j →
        excursionDirection a H i j e + excursionAffine a P H c i j e ≤ C₀ := by
  sorry

/-- (P2.2) Exchange of `∑'` over excursions and the time integral (the excursions of a pair have disjoint interiors, so at
most countably many are non-trivial; `lintegral_tsum` on that countable set, `lintegral_indicator`):
`∑'_e [retained ∧ select] ofReal (w e) * ∫⁻_{[e.1,e.2]} ofReal g = ∫⁻_{[0,Hs]} (∑'_e [retained ∧ select ∧ τ∈ e°] ofReal (w e)) * ofReal (g τ)`. -/
theorem retained_tsum_swap {n : ℕ} (a : StressPaths n) (H s rho : ℝ) (i j : Fin n)
    (select : ℝ × ℝ → Prop) (w : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
    (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ select e then
        ENNReal.ofReal (w e) * ∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (g τ) else 0) =
      ∫⁻ τ in Icc 0 (H * s),
        (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ select e ∧ τ ∈ Ioo e.1 e.2 then
          ENNReal.ofReal (w e) else 0) * ENNReal.ofReal (g τ) := by
  sorry

/-- (P2.3) Number of exterior-heavy fast excursions: each has `1 < c⁻¹ (e.2-e.1) ∫_e g`, `g = (‖f_i‖+‖f_j‖)/H²`
(`¬ fastExteriorGood`), hence (P2.2 with `w = d`, `select = fastPassage ∧ ¬good`, `activeFastDurationENN`)
`#bad ≤ c⁻¹ ∫⁻ s_ij(τ) ofReal(g τ)`. -/
theorem bad_excursion_count_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho c : ℝ) (hc : 0 < c) (i j : Fin n) :
    (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧
        ¬ fastExteriorGood a H c i j e then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ τ in Icc 0 (H * s),
        activeFastDurationENN p a H s rho c τ i j *
          ENNReal.ofReal ((‖a.f (τ / H) i‖ + ‖a.f (τ / H) j‖) / H ^ 2) := by
  sorry

end Discard

/-! ## Part P3. `fast_speed_geometry` -/

section Speed

/-- (P3.1) The velocity difference is the integral of the scaled acceleration (`vel_ode`, change of variables
`integral_scale_div`): `W(τ) - W(τ') = ∫_{[τ',τ]} (scaledAccel_i - scaledAccel_j)`. -/
theorem scaledW_integral_repr {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) {τ' τ : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ τ)
    (h2 : τ ≤ H * s) :
    scaledW a H τ i j - scaledW a H τ' i j =
      ∫ σ in Icc τ' τ, (scaledAccel p a H σ i - scaledAccel p a H σ j) := by
  sorry

/-- (P3.2) Relative internal acceleration at a close pair: for `i ≠ j` with `scaledR a H τ i j ≤ 1`
(and `σ ≤ 1/2`), the pair-force part of `scaledAccel i - scaledAccel j` has norm `≤ C₀ ℓ (M_i + M_j)`.
Pieces: mutual force `≤ 2ℓ ≤ 16 ℓ M_i` (`(1+r)^{-3} ≥ 1/8`, `dimForce ≤ λ r^{1-σ} ≤ λ`); sources `l` with `r_il ≤ 4`:
`dimForce ≤ 4λ ≤ 500 λ (1+r)^{-3}`; sources with `r_il > 4`: the Coulomb field `x ↦ x|x|^{-3}` is `C |x|^{-3}`-Lipschitz
on the segment `[x_i - x_l, x_j - x_l]` of length `≤ 1` (mean value inequality). -/
theorem relative_internal_accel_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      p.sigma ≤ 1 / 2 → ∀ (H τ : ℝ), 1 ≤ H → τ / H ∈ Icc 0 p.T → ∀ i j : Fin n, i ≠ j →
        scaledR a H τ i j ≤ 1 →
        ‖(H ^ 2)⁻¹ • ((dimAccel p a (τ / H) i - a.f (τ / H) i) -
            (dimAccel p a (τ / H) j - a.f (τ / H) j))‖ ≤
          C₀ * ell p H * (localCountM a H τ i + localCountM a H τ j) := by
  sorry

/-- (P3.3) Oscillation of `W` on a good fast excursion: `‖W τ - W τ'‖ ≤ C₁ c / (e.2 - e.1)`
(P3.1, P3.2 inside the excursion where `scaledR ≤ ρ ≤ 1`, `fastPassage`, `fastExteriorGood`;
`‖∫_e g‖ ≤ ∫_e ‖g‖`, time interval of length `d`, `c/d`). -/
theorem fast_osc_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      p.sigma ≤ 1 / 2 → ∀ (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 →
      0 < c → ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j → retainedExcursion a H s rho i j e →
        fastPassage p a H c i j e → fastExteriorGood a H c i j e →
        ∀ τ ∈ Icc e.1 e.2, ∀ τ' ∈ Icc e.1 e.2,
          ‖scaledW a H τ i j - scaledW a H τ' i j‖ ≤ C₁ * c / (e.2 - e.1) := by
  sorry

/-- (P3.4) Pure geometry of a deep excursion with small oscillation: if `osc W ≤ 1/(8d)`, `d = e.2 - e.1`, then
`1/((17/8) d) ≤ ‖W‖ ≤ (17/8)/d`, `‖W‖ ≤ 2`.  Proof: depth gives `d sup‖W‖ ≥ ρ/2 ≥ 1/4`
(`|r'| ≤ ‖W‖`, `r(e.1) = ρ`, `r(s) < ρ/2`); `‖∫_e W‖ = ‖x(e.2) - x(e.1)‖/… ≤ 2ρ ≤ 2` since `∫_e W = relX(e.2/H) - relX(e.1/H)`
(`pos_ode`); retained: `‖W(e.1)‖ ≤ 1`, so `sup ≤ 1 + 1/(8d)`, `d ≥ 1/8`. -/
theorem speed_geometry_of_osc {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i ≠ j) (he : retainedExcursion a H s rho i j e)
    (hosc : ∀ τ ∈ Icc e.1 e.2, ∀ τ' ∈ Icc e.1 e.2,
      ‖scaledW a H τ i j - scaledW a H τ' i j‖ ≤ 1 / (8 * (e.2 - e.1))) :
    ∀ τ ∈ Icc e.1 e.2, 1 / ((17 / 8) * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖ ∧
      ‖scaledW a H τ i j‖ ≤ (17 / 8) / (e.2 - e.1) ∧ ‖scaledW a H τ i j‖ ≤ 2 := by
  sorry

end Speed

/-! ## Part P4. `impact_geometry` -/

section Impact

/-- (P4.1) For a unit vector `ω`: `crossNorm x ω = ‖x - ⟨x,ω⟩ ω‖ ≤ ‖x‖`; for unit `u, v`: `crossNorm u v = sineAngle u v`
(`1 - ⟨u,v⟩² ≥ 0`); `crossNorm x (c • y) = |c| crossNorm x y`; `crossNorm x y = crossNorm y x`. -/
theorem crossNorm_facts :
    (∀ x ω : Pos, ‖ω‖ = 1 → crossNorm x ω = ‖x - (inner ℝ x ω) • ω‖) ∧
    (∀ x ω : Pos, ‖ω‖ = 1 → crossNorm x ω ≤ ‖x‖) ∧
    (∀ u v : Pos, ‖u‖ = 1 → ‖v‖ = 1 → crossNorm u v = sineAngle u v) ∧
    (∀ (c : ℝ) (x y : Pos), crossNorm x (c • y) = |c| * crossNorm x y) ∧
    (∀ x y : Pos, crossNorm x y = crossNorm y x) := by
  sorry

/-- (P4.2) Sine triangle inequality for unit vectors (`rankOne_sine`: the rank-one operators `v⊗v` satisfy
`‖u⊗u - w⊗w‖_op = sineAngle u w`, triangle inequality for the operator norm) and `sineAngle u w ≤ ‖u - w‖`
(`sin θ = 2 sin(θ/2) cos(θ/2) ≤ 2 sin(θ/2)`; algebraically `1 - ⟨u,w⟩² ≤ ‖u-w‖²` since `⟨u,w⟩ ≥ -1`). -/
theorem sine_triangle {u v w : Pos} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    sineAngle u w ≤ sineAngle u v + sineAngle v w ∧ sineAngle u v ≤ ‖u - v‖ := by
  sorry

/-- (P4.3) Regularity of the direction on a nonzero-speed excursion: `ω = W/‖W‖` is absolutely continuous on `e`
(`W` AC by P3.1 and `‖W‖ ≥ 1/(C d) > 0`, `x ↦ x/‖x‖` Lipschitz away from `0`), `‖ω‖ = 1`, and
`‖deriv ω‖` is integrable on `e` (so the Bochner integral in `impact_geometry` is genuine and
`‖ω(e.2) - ω(e.1)‖ ≤ ∫_e ‖deriv ω‖`).  The points `e.1, e.2` carry junk `deriv` values only on a null set. -/
theorem fastDirection_regular {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho C : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) (hC : 1 ≤ C)
    (i j : Fin n) (hij : i ≠ j) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1 / (C * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) :
    AbsolutelyContinuousOnInterval (fun τ => fastDirection a H τ i j) e.1 e.2 ∧
    (∀ τ ∈ Icc e.1 e.2, ‖fastDirection a H τ i j‖ = 1) ∧
    IntegrableOn (fun τ => ‖deriv (fun u => fastDirection a H u i j) τ‖) (Icc e.1 e.2) ∧
    ‖fastDirection a H e.2 i j - fastDirection a H e.1 i j‖ ≤
      ∫ τ in Icc e.1 e.2, ‖deriv (fun u => fastDirection a H u i j) τ‖ := by
  sorry

/-- (P4.4) The impact function `g(τ) = crossNorm (x_ij(τ/H)) ω(τ)` is AC on `e` with `|g'| ≤ ‖x‖ ‖ω'‖ ≤ ‖ω'‖` a.e.
(`x⊥ = x - ⟨x,ω⟩ω`, `(x⊥)' = -⟨x,ω'⟩ω - ⟨x,ω⟩ω'` because `x' = W ∥ ω`; `ω' ⊥ ω` gives
`‖(x⊥)'‖² ≤ ‖ω'‖² ‖x‖²`; `|g'| ≤ ‖(x⊥)'‖` where `g = ‖x⊥‖ > 0`, and `g` is Lipschitz-composed otherwise). -/
theorem impact_function_ac {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho C : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) (hC : 1 ≤ C)
    (i j : Fin n) (hij : i ≠ j) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1 / (C * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) :
    AbsolutelyContinuousOnInterval
      (fun τ => crossNorm (relX a (τ / H) i j) (fastDirection a H τ i j)) e.1 e.2 ∧
    ∀ᵐ τ ∂(volume.restrict (Icc e.1 e.2)),
      |deriv (fun u => crossNorm (relX a (u / H) i j) (fastDirection a H u i j)) τ| ≤
        ‖deriv (fun u => fastDirection a H u i j) τ‖ := by
  sorry

/-- (P4.5) A real AC function with `|g'| ≤ h` a.e. satisfies `g τ ≤ (1/(β-α)) ∫_α^β g + ∫_α^β h` on `[α, β]`
(`g τ ≤ g τ' + ∫ h` for all `τ, τ'`, then average in `τ'`). -/
theorem sup_le_avg_add_variation {g h : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hg : AbsolutelyContinuousOnInterval g α β) (hh : IntegrableOn h (Icc α β))
    (hgh : ∀ᵐ τ ∂(volume.restrict (Icc α β)), |deriv g τ| ≤ h τ) :
    ∀ τ ∈ Icc α β, g τ ≤ (β - α)⁻¹ * (∫ t in Icc α β, g t) + ∫ t in Icc α β, h t := by
  sorry

/-- (P4.6) Direction of the endpoints: with `B = sup g`, `ρ ≥ 1/2`: `excursionDirection ≤ 4 B + ∫_e ‖ω'‖`
(`n(e.k) = x(e.k)/ρ`, `crossNorm n ω = g/ρ`, `sine_triangle` twice, `sineAngle ω(e.1) ω(e.2) ≤ ‖Δω‖ ≤ ∫‖ω'‖`). -/
theorem excursionDirection_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho C : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) (hC : 1 ≤ C)
    (i j : Fin n) (hij : i ≠ j) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1 / (C * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) :
    excursionDirection a H i j e ≤
      4 * impactParameter a H i j e +
        ∫ τ in Icc e.1 e.2, ‖deriv (fun u => fastDirection a H u i j) τ‖ := by
  sorry

/-- (P4.7) The minimum of `r` on `e` is attained in the interior where `r' = ⟨n, W⟩ = 0`, so there
`crossNorm (x) ω = r(τ₀)` (`x ⊥ ω`); `impactParameter` is a `sSup` of a bounded set (continuity of
`τ ↦ crossNorm .. ..` on `Icc`, compactness) so `r(τ₀) ≤ impactParameter`.  The derivative of `r` exists in the
interior (`pos_ode` `HasDerivWithinAt` on `Icc 0 T` becomes `HasDerivAt` in the interior). -/
theorem min_radius_le_impact {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho C : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) (hC : 1 ≤ C)
    (i j : Fin n) (hij : i ≠ j) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1 / (C * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) :
    (∃ τ₀ ∈ Icc e.1 e.2, scaledR a H τ₀ i j ≤ impactParameter a H i j e) ∧
    BddAbove ((fun τ => crossNorm (relX a (τ / H) i j) (fastDirection a H τ i j)) '' Icc e.1 e.2) := by
  sorry

/-- (P4.8) `impact_geometry` is the assembly: `B ≤ avg g + ∫‖ω'‖` (P4.4, P4.5), `g ≤ C d crossNorm(x, W)`
(`crossNorm x W = ‖W‖ g`, `‖W‖ ≥ 1/(C d)`), `direction ≤ 4B + ∫‖ω'‖` (P4.6): total `≤ 5C ∫ cross + 6 ∫‖ω'‖ ≤ 12 C (…)`;
integrability of `crossNorm (relX) W` (continuous). -/
theorem crossNorm_relX_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) {α β : ℝ} (h0 : 0 ≤ α) (h1 : β ≤ H * s) :
    IntegrableOn (fun τ => crossNorm (relX a (τ / H) i j) (scaledW a H τ i j)) (Icc α β) := by
  sorry

end Impact

/-! ## Part P5. `weighted_triple_tensor` -/

section Triple

/-- (P5.1) `mixedTrace` is monotone in each argument for the Loewner order on PSD matrices
(`trA trS - tr(AS) = tr(A (trS·1 - S))` and `trS·1 - S ≥ 0`; for `A ≤ A'`, `S ≤ S'` with all four PSD:
`mixedTrace A S ≤ mixedTrace A' S'`). -/
theorem mixedTrace_mono {A A' S S' : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hAA : (A' - A).PosSemidef) (hSS : (S' - S).PosSemidef) :
    mixedTrace A S ≤ mixedTrace A' S' := by
  sorry

/-- (P5.2) Loewner comparison of the weighted tensors with the plain ones, for `q ≥ 0` with row and column sums `≤ L`:
`∑_{i,j,l} q_ij (V_i - V_j)⊗² ≤ 4 L ∑_{i<j} (V_i - V_j)⊗²` (the `l`-sum gives `m`; `(a-b)⊗² ≤ 2 a̅⊗² + 2 b̅⊗²` after centring at the
mean `V̄`; row/column sums; `m ∑_i (V_i - V̄)⊗² = ∑_{i<j} (V_i - V_j)⊗²` is `finiteDim_pair_variance` entrywise)
and, for antisymmetric `y`, `∑_{i,j,l} q_ij y_il⊗² ≤ L ∑_{i,l} y_il⊗² = 2 L ∑_{i<l} y_il⊗²` (row sums). -/
theorem weighted_tensor_loewner {m : ℕ} (V : Fin m → Pos) (y : Fin m → Fin m → Pos)
    (qij : Fin m → Fin m → ℝ) (L : ℝ) (hL : 0 ≤ L) (hy : ∀ i, y i i = 0)
    (hys : ∀ i j, y j i = -y i j) (hq : ∀ i j, 0 ≤ qij i j) (hr : ∀ i, (∑ j, qij i j) ≤ L)
    (hc : ∀ j, (∑ i, qij i j) ≤ L) :
    (((4 * L) • (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, outerMatrix (V i - V j))) -
        ∑ i : Fin m, ∑ j : Fin m, ∑ _l : Fin m, qij i j • outerMatrix (V i - V j)).PosSemidef ∧
    (((2 * L) • (∑ i : Fin m, ∑ l ∈ Finset.Ioi i, outerMatrix (y i l))) -
        ∑ i : Fin m, ∑ _j : Fin m, ∑ l : Fin m, qij i _j • outerMatrix (y i l)).PosSemidef := by
  sorry

end Triple


/-! ## Part P6. `fast_impact_budget` -/

section Impact

/-- The force-direction integrand of `‖ω'‖` (the exterior force is kept separately):
`∑_{l ≠ i} F_H(r_il) |ω × n_il| + ∑_{l ≠ j} F_H(r_jl) |ω × n_jl|`, `ω = fastDirection`. -/
noncomputable def forceDir {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : ℝ :=
  (∑ l ∈ Finset.univ.filter (fun l => l ≠ i),
      scaledForce p a H τ i l * crossNorm (fastDirection a H τ i j) (scaledN a H τ i l)) +
  (∑ l ∈ Finset.univ.filter (fun l => l ≠ j),
      scaledForce p a H τ j l * crossNorm (fastDirection a H τ i j) (scaledN a H τ j l))

/-- (P6.1) `‖ω'‖ ≤ ‖ω × W'‖/‖W‖ ≤ C₁ d (forceDir + (‖f_i‖+‖f_j‖)/H²)` a.e. on a good fast excursion
(`ω' = (W' - ⟨W',ω⟩ω)/‖W‖`, `W' = scaledAccel_i - scaledAccel_j`
a.e. by P3.1 + Lebesgue differentiation; `‖ω × (F n)‖ = F crossNorm ω n`; `1/‖W‖ ≤ C d` by P3.4). -/
theorem omega_deriv_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (H s rho : ℝ) (C : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 1 ≤ C →
      ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j → retainedExcursion a H s rho i j e →
        (∀ τ ∈ Icc e.1 e.2, 1 / (C * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) →
        ∀ᵐ τ ∂(volume.restrict (Icc e.1 e.2)),
          ‖deriv (fun u => fastDirection a H u i j) τ‖ ≤
            C₁ * C * (e.2 - e.1) *
              (forceDir p a H τ i j + (‖a.f (τ / H) i‖ + ‖a.f (τ / H) j‖) / H ^ 2) := by
  sorry

/-- (P6.2) One-excursion bound by `impact_geometry` composed with `fast_speed_geometry`:
for a retained, fast, exterior-good excursion, with `c, C` from `fast_speed_geometry`,
`B_e + d_e ≤ 12 C ∫_e (crossNorm(x, W) + ‖ω'‖)`.  (Direct instance; the hypothesis `hv` of `impact_geometry` is the
lower bound of `fast_speed_geometry`.) -/
theorem impact_excursion_bound :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → p.sigma ≤ 1 / 2 → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T →
      rho ∈ Icc (1 / 2 : ℝ) 1 → ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j →
        retainedExcursion a H s rho i j e → fastPassage p a H c i j e → fastExteriorGood a H c i j e →
        impactParameter a H i j e + excursionDirection a H i j e ≤
          12 * C * ∫ τ in Icc e.1 e.2,
            (crossNorm (relX a (τ / H) i j) (scaledW a H τ i j) +
              ‖deriv (fun u => fastDirection a H u i j) τ‖) := by
  sorry

/-- (P6.3) Cross term: `ℓ ∑_{i<j} ∑_e [retained ∧ fast ∧ good] ∫_e crossNorm(x_ij, W_ij) ≤ (budgetT + budgetW)/H²`
(the integrals over the disjoint interiors add up to an integral over `[0, H s]` of the pair sum;
`crossNorm(x, W) = r ‖W⊥‖ = r‖perpV‖/H`; on an excursion `‖relV‖ = H‖W‖ ≤ 2H`;
`ℓ r ≤ dimForce/H²` for `r ≤ 1` since `r ≤ r^{1-σ}`; `‖perpV‖ ≤ ‖relV‖` and
`‖relV‖ ≤ 1` goes to `budgetT`, `‖relV‖ > 1` to `budgetW` (`min 1 ‖relV‖ = 1`); change of variables `integral_scale_div`). -/
theorem impact_cross_budget {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (hσ : p.sigma ≤ 1 / 2) (H s rho c : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) :
    ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
      (if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e ∧
          (∀ τ ∈ Icc e.1 e.2, ‖scaledW a H τ i j‖ ≤ 2) then
        ENNReal.ofReal (∫ τ in Icc e.1 e.2, crossNorm (relX a (τ / H) i j) (scaledW a H τ i j)) else 0) ≤
      ENNReal.ofReal ((budgetT p a s + budgetW p a s) / H ^ 2) := by
  sorry

/-- (P6.4) Exterior part of the direction derivative: `ℓ ∑_e C d_e ∫_e (‖f_i‖+‖f_j‖)/H² ≤ C' √(ℓ k) budgetE/H`
(P2.2 swap with `w = d`, `s_ij ≥ 0`, ordered pair sum, `fast_ranks_core (2)`, `∫_0^{Hs} ‖f(τ/H)‖ dτ/H² = (1/H)∫_0^s ‖f‖`). -/
theorem omega_exterior_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
      ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        (if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e then
          ENNReal.ofReal ((e.2 - e.1) * ∫ τ in Icc e.1 e.2, (‖a.f (τ / H) i‖ + ‖a.f (τ / H) j‖) / H ^ 2)
        else 0) ≤ ENNReal.ofReal (C * Real.sqrt (ell p H * p.k) * budgetE a s / H) := by
  sorry

/-- Active duration restricted to good (exterior-light) fast excursions: the only ones where `‖W‖ ≳ 1/d`. -/
noncomputable def activeGoodDurationENN {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (i j : Fin n) : ℝ≥0∞ := by
  classical
  exact ∑' e : ℝ × ℝ, if i ≠ j ∧ retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧
    fastExteriorGood a H c i j e ∧ τ ∈ Ioo e.1 e.2 then ENNReal.ofReal (e.2 - e.1) else 0

/-- (P6.4') `activeGoodDurationENN ≤ activeFastDurationENN` (termwise, `ENNReal.tsum_le_tsum`), hence the rank bounds
of `fast_ranks_core`, `fast_ranks_sq` hold for the good durations too. -/
theorem activeGood_le {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n) :
    activeGoodDurationENN p a H s rho c τ i j ≤ activeFastDurationENN p a H s rho c τ i j := by
  sorry

/-- The part of `forceDir` coming from the sources `l` in a given region (`pred τ i l`), weighted by the active duration
`s_ij(τ)` and `ℓ`; `i` is the anchor, `l` runs over all labels `≠ i`, and `j ≠ i`. -/
noncomputable def forceDirPart {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c : ℝ)
    (pred : ℝ → Fin n → Fin n → Prop) (τ : ℝ) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    activeGoodDurationENN p a H s rho c τ i j *
      ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ pred τ i l),
        ENNReal.ofReal (scaledForce p a H τ i l *
          crossNorm (fastDirection a H τ i j) (scaledN a H τ i l))

/-- (P6.5) Near-singular sources `r_il < 1/N`: with `F_H(r) ≤ ℓ r^{1-σ} ≤ ℓ N^{-1/2}` (`σ ≤ 1/2`),
`crossNorm ≤ 1`, `ℓ ∑_j s_ij ≤ C√(ℓk)`, `#l ≤ k`, `#i ≤ k`, time `≤ H T`, `H √(ℓ k) = √(λ k) ≤ 1`,
`T ≤ N^{5/12}`: `∫ forceDirPart ≤ C ℓ k²`. -/
theorem omega_near_budget (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma)
    (hσ' : sigma ≤ 1 / 2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a → p.T ≤ (p.N : ℝ) ^ (5 / 12 : ℝ) →
      ∀ (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
        (∫⁻ τ in Icc 0 (H * s),
          forceDirPart p a H s rho c (fun τ i l => scaledR a H τ i l < (p.N : ℝ)⁻¹) τ) ≤
          ENNReal.ofReal (C * ell p H * (p.k : ℝ) ^ 2) := by
  sorry

/-- (P6.6) Fast sources `‖W_il‖ > 1`: `F_H(r_il) ≤ dimForce(r_il) ‖relV_il‖/H³` there, so with the row sum
`C √(ℓ k)` the cost is `≤ C √(ℓ k) budgetW/H²` (`min 1 ‖relV‖ = 1`; change of variables). -/
theorem omega_fastsource_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
        (∫⁻ τ in Icc 0 (H * s),
          forceDirPart p a H s rho c (fun τ i l => 1 < ‖scaledW a H τ i l‖) τ) ≤
          ENNReal.ofReal (C * Real.sqrt (ell p H * p.k) * budgetW p a s / H ^ 2) := by
  sorry

/-- (P6.7) Pointwise reduction of a triple term to the tensor form: on a good fast active excursion (`‖W_ij‖ ≥ 1/(C d)`),
`s_ij F_H(r_il) crossNorm(ω_ij, n_il) ≤ C s_ij² √(F_H(r_il)/r_il) crossNorm(W_ij, y_il)`, `y = stressYVec`
(`crossNorm ω n = crossNorm W n / ‖W‖`, `crossNorm W y = √(r F) crossNorm W n`). -/
theorem triple_term_le {n : ℕ} (p : StressParams) (a : StressPaths n) (hlam : 0 ≤ p.lam) (H τ C d : ℝ) (hC : 1 ≤ C)
    (hd : 0 < d) (i j l : Fin n) (hil : i ≠ l) (hr : 0 < scaledR a H τ i l)
    (hW : 1 / (C * d) ≤ ‖scaledW a H τ i j‖) :
    d * scaledForce p a H τ i l * crossNorm (fastDirection a H τ i j) (scaledN a H τ i l) ≤
      C * d ^ 2 * Real.sqrt (scaledForce p a H τ i l / scaledR a H τ i l) *
        crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l) := by
  sorry

/-- (P6.8) Shell bound on `F_H`: for `1/N ≤ r < 1`, `√(F_H(r)/r) ≤ √ℓ N^{σ/2}` (`F_H/r ≤ ℓ r^{-σ} ≤ ℓ N^σ`); for
`R ≤ r < 2R`, `R ≥ 1`, `√(F_H(r)/r) ≤ √ℓ R^{-3/2}·2^{3/2}`. -/
theorem shell_force_bound (p : StressParams) (H r : ℝ) (hH : 1 ≤ H) (hσ0 : 0 ≤ p.sigma) (hσ : p.sigma ≤ 1 / 2) (hlam : 0 < p.lam) :
    ((1 / (p.N : ℝ) ≤ r ∧ r < 1 ∧ 2 ≤ p.N) →
      Real.sqrt (dimForce p r / H ^ 2 / r) ≤ Real.sqrt (ell p H) * (p.N : ℝ) ^ (p.sigma / 2)) ∧
    (∀ R : ℝ, 1 ≤ R → R ≤ r → r < 2 * R →
      Real.sqrt (dimForce p r / H ^ 2 / r) ≤ 2 * Real.sqrt (ell p H) * R ^ (-(3 / 2 : ℝ))) := by
  sorry

/-- (P6.9) Triple sum over one velocity bin and one cube: for the labels of a cube `Q` (`cubeLabels`) and `q_ij = ℓ s_ij²`
(row/column sums `≤ L = C logScale N` by `fast_ranks_sq` and symmetry `active_duration_symm`),
`∑_{i,j,l ∈ cube} q_ij crossNorm(W_ij, y_il) ≤ 12 L √(mixedTrace (cubeVel) (cubeForce))`
(`weighted_triple_tensor` applied to the labels of the cube, `y = stressYVec`, `V = scaledV`). -/
theorem triple_cube_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ L : ℝ) (hL : 0 ≤ L)
    (m : Finset (Fin n)) (q : Fin n → Fin n → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (hr : ∀ i ∈ m, (∑ j ∈ m, q i j) ≤ L) (hc : ∀ j ∈ m, (∑ i ∈ m, q i j) ≤ L) :
    (∑ i ∈ m, ∑ j ∈ m, ∑ l ∈ m, q i j * crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l)) ≤
      12 * L * Real.sqrt (mixedTrace (cubeVel a H τ m) (cubeForce p a H τ m)) := by
  sorry

/-- (P6.10) Shell sums via cubes and the plane bound.  For a shell `{R ≤ r_il < 2R, ‖W_il‖ ≤ 1}` (`R ≥ 1`) or the near shell
(`R = 1`, `1/N ≤ r_il < 1`): the three labels `i,j,l` have pairwise `‖V - V'‖ ≤ 3`, so they lie in one velocity bin
(`‖V - b‖ ≤ 5`) and, for a uniformly random offset, in one cube of side `16R` with probability `≥ 1/4`
(`grid_translation_mass`); average over offsets, `cube_plane_bound` (statement needs `stressJ < ⊤`). Gives
`∫ ∑ q_ij √(F/r) crossNorm(W_ij, y_il) ≤ w √ℓ · C L R J^{3/2}` with `w` the shell weight of P6.8. -/
theorem shell_triple_budget :
    ∀ (D : ℝ), 0 < D → ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      p.D = D → N₀ ≤ p.N → StressData p a → p.sigma ≤ 1 / 2 →
      ∀ (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
      stressJ p a s < ⊤ →
      (∫⁻ τ in Icc 0 (H * s),
        forceDirPart p a H s rho c
          (fun τ i l => (1 / (p.N : ℝ) ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1 ∨
              1 ≤ scaledR a H τ i l) ∧ ‖scaledW a H τ i l‖ ≤ 1) τ) ≤
        ENNReal.ofReal (C * (logScale p.N) ^ A *
          ((p.N : ℝ) ^ (p.sigma / 2) * Real.sqrt p.lam * (stressJReal p a s) ^ (3 / 2 : ℝ))) := by
  sorry

/-- (P6.11) The region predicates of P6.5, P6.6, P6.10 cover all sources: for every `(i, l)`, `l ≠ i`, one of
`r_il < 1/N`, `‖W_il‖ > 1`, or the shell predicate of P6.10 holds, so `forceDirPart (True) ≤` the sum of the three. -/
theorem forceDirPart_cover {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) :
    forceDirPart p a H s rho c (fun _ _ _ => True) τ ≤
      forceDirPart p a H s rho c (fun τ i l => scaledR a H τ i l < (p.N : ℝ)⁻¹) τ +
      forceDirPart p a H s rho c (fun τ i l => 1 < ‖scaledW a H τ i l‖) τ +
      forceDirPart p a H s rho c
        (fun τ i l => (1 / (p.N : ℝ) ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1 ∨
              1 ≤ scaledR a H τ i l) ∧ ‖scaledW a H τ i l‖ ≤ 1) τ := by
  sorry

/-- (P6.12) `fast_impact_budget` assembled: with `c, C` of P6.2; `ℓ ∑_e (B_e + d_e) ≤ 12 C ℓ ∑_e ∫_e (cross + ‖ω'‖)`;
cross by P6.3 and `stress_three_budgets`; `‖ω'‖` by P6.1 (the factor `d_e` is `s_ij`, P2.2 swap) and
P6.4, P6.5, P6.6, P6.10, P6.11 (and `forceDir` counts both `i` and `j` as anchors, each an ordered pair of
`forceDirPart`).  Frozen statement plus the hypothesis `stressJ p a s < ⊤` (STATEMENT_ISSUE: see FAST-PROOFS.md). -/
theorem fast_impact_budget_finite (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta)
    (hσ : 0 < sigma) (hσ' : sigma ≤ 1 / 2) (hB : 0 ≤ B) :
    ∃ c C A : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
    ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N : ℝ) ^ (5 / 12 : ℝ) → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T →
    rho ∈ Icc (1 / 2 : ℝ) 1 → stressJ p a s < ⊤ →
      ENNReal.ofReal (ell p H) *
      (∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧
          fastExteriorGood a H c i j e then
          ENNReal.ofReal (impactParameter a H i j e + excursionDirection a H i j e)
        else 0) ≤ ENNReal.ofReal (C * (logScale p.N) ^ A *
        ((p.N : ℝ) ^ (p.sigma / 2) * Real.sqrt p.lam * (stressJReal p a s) ^ (3 / 2 : ℝ) +
          p.lam * (stressJReal p a s) ^ 2)) := by
  sorry

end Impact

/-! ## Part P7. `fast_passage_bound` -/

section Passage

/-- (P7.1) `frameZ` is an integral of `frameH`: `frameZ τ = frameZ 0 + ∫_{[0,τ]} frameH`, `frameH` bounded and
continuous (`pos_ode`, `x` is `C^1` on `[0,T]`: FTC `integral_eq_sub_of_hasDerivAt`; `Icc`/interval integrals). Needed to apply
`convex_gap_metric` along `τ ↦ frameZ τ b l`. -/
theorem frameZ_integral_repr {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (b : Frame) (l : Fin n) :
    IntegrableOn (fun τ => frameH a P H τ b l) (Icc 0 (H * s)) ∧
    ∀ τ ∈ Icc 0 (H * s), frameZ a P H τ b l = frameZ a P H 0 b l + ∫ σ in Icc 0 τ, frameH a P H σ b l := by
  sorry

/-- (P7.2) Splitting the selection: `levelBudget (fast) ≤ levelBudget (fast ∧ ¬good) + levelBudget (fast ∧ good)`
(`if P ∧ (Q ∨ ¬Q)` pointwise inequality in `ℝ≥0∞`, `ENNReal.tsum_add`, `mul_add`). -/
theorem levelBudget_split {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s rho c : ℝ) (tests : FrameTests d) :
    levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e) ≤
      levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e ∧ ¬ fastExteriorGood a H c i j e) +
      levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e) := by
  sorry

/-- (P7.3) The exterior-heavy part after `fast_exterior_discard`: `√(ℓ k) budgetE/H ≤ extBound · k · √(ℓ k)/H
= B k √(λ k)/H² ≤ B √λ J^{3/2}` (`budgetE ≤ extBound k` by `ext_sum`, `k ≤ J`, `H ≥ 1`). -/
theorem exterior_discard_final (D Delta sigma B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → StressData p a → ∀ H s, speedScale p H → s ∈ Icc 0 p.T →
      stressJ p a s < ⊤ →
      Real.sqrt (ell p H * p.k) * budgetE a s / H ≤ C * Real.sqrt p.lam * (stressJReal p a s) ^ (3 / 2 : ℝ) := by
  sorry

/-- (P7.4) The velocity moves by `O(1)` along a good fast excursion, for `l ∈ {i, j}`:
`∫_e ‖scaledAccel_l‖ ≤ c/d + ℓ ∫_e (∑_m (1+r)^{-2}) + ext ≤ C₂` (Cauchy-Schwarz `∑ (1+r)^{-2} ≤ √(k M)`,
`ℓ ∫_e √(k M) ≤ √(ℓ k) √(c)`, `d ≥ 1/8` from P3.4, `ℓ k ≤ 1`). Then
`velocityWeight (V - b) ≤ e^{C₂} velocityWeight (V' - b)` for `V, V'` on the excursion. -/
theorem excursion_velocity_osc :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      p.sigma ≤ 1 / 2 → ∀ (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 →
      0 < c → c ≤ 1 → ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j → retainedExcursion a H s rho i j e →
        fastPassage p a H c i j e → fastExteriorGood a H c i j e →
        ∀ τ ∈ Icc e.1 e.2, ∀ τ' ∈ Icc e.1 e.2,
          ‖scaledV a H τ i - scaledV a H τ' i‖ ≤ C₂ ∧ ‖scaledV a H τ j - scaledV a H τ' j‖ ≤ C₂ := by
  sorry

/-- (P7.5) Weight shift: `velocityWeight w ≤ exp ‖w' - w‖ · velocityWeight w'` (`√(1+‖w‖²)` is 1-Lipschitz in `w`).
(generalises M4.6.) -/
theorem velocityWeight_shift (w w' : Pos) : velocityWeight w ≤ Real.exp ‖w' - w‖ * velocityWeight w' := by
  sorry

/-- (P7.6) Slack at the minimum point: for `ξ ∈ supportSlopes φ z₀`, `z₀, z₁ ∈ closedBall center R`, `ConvexLip φ`:
`supportGap φ center ξ z₀ R = 0` and `supportGap φ center ξ z₁ R ≤ 2 ‖z₁ - z₀‖` (`φ` and `⟨ξ,·⟩` are 1-Lipschitz). -/
theorem slope_gap_at_min {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d) {R : ℝ}
    {z₀ z₁ ξ : Space d} (hz₀ : z₀ ∈ Metric.closedBall center R) (hz₁ : z₁ ∈ Metric.closedBall center R)
    (hξ : ξ ∈ supportSlopes φ z₀) :
    supportGap φ center ξ z₀ R = 0 ∧ supportGap φ center ξ z₁ R ≤ 2 * ‖z₁ - z₀‖ := by
  sorry

/-- (P7.7) Gap along the excursion from the metric lemma: if `Z` is in the ball, `Z t = Z 0 + ∫ Z'`, then for `ξ ∈ B_1`,
`τ₀, τ ∈ [α, β]`: `supportGap ξ (Z τ) ≤ 2 (κ + supportGap ξ (Z τ₀)) + 2 C (β - α) ∫_{[α,β]} metricEnergy`
(second conjunct of `convex_gap_metric`: `|g τ - g τ₀|² ≤ C d ∫ E`, `D = g² - κ`, `(x+y)² ≤ 2x²+2y²`). -/
theorem gap_sup_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Space d → ℝ), ConvexLip φ → ∀ (center : Space d) (R κ T : ℝ), 0 < κ → κ ≤ R →
      0 ≤ T → ∀ (Z Z' : ℝ → Space d), IntegrableOn Z' (Icc 0 T) →
      (∀ t ∈ Icc 0 T, Z t ∈ Metric.closedBall center R) →
      (∀ t ∈ Icc 0 T, Z t = Z 0 + ∫ s in Icc 0 t, Z' s) →
      ∀ ξ ∈ Metric.closedBall (0 : Space d) 1, ∀ α β, 0 ≤ α → α ≤ β → β ≤ T → ∀ τ₀ ∈ Icc α β, ∀ τ ∈ Icc α β,
        ENNReal.ofReal (supportGap φ center ξ (Z τ) R) ≤
          ENNReal.ofReal (2 * (κ + supportGap φ center ξ (Z τ₀) R)) +
            ENNReal.ofReal (2 * C * (β - α)) *
              ∫⁻ t in Icc α β, ENNReal.ofReal (metricEnergy φ center R κ (Z t) (Z' t)) := by
  sorry

/-- (P7.8) Affine term of one frame, pure convex analysis: for `ξ ∈ supportSlopes φ z₀` and an excursion with
`r(e.k) = ρ ≥ 1/2`, `∫_u ‖excursionVector e.2 - excursionVector e.1‖ ≤ 4 (excursionDirection + ∑_{k ∈ {1,2}} ∑_{l ∈ {i,j}} supportGap ξ (Z_l(e.k)))`:
`⟨frameP, ∇φ(chord)⟩ = ⟨frameP, ξ⟩ + ⟨z_i - z_j, ∇φ - ξ⟩/r`; `chord_slack` bounds the second by the two gaps
(times `2`); the first gives `rankOne_sine` (`‖⟨n₂,ξ'⟩ n₂ - ⟨n₁,ξ'⟩ n₁‖ ≤ sineAngle n₁ n₂ ‖ξ'‖`, `‖ξ'‖ ≤ 1`). -/
theorem affine_frame_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s rho : ℝ) (b : Frame) (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (hij : i ≠ j)
    (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1)
    (z₀ ξ : Space (d + 1)) (hξ : ξ ∈ supportSlopes φ z₀) (center : Space (d + 1)) (R : ℝ)
    (hz₀ : z₀ ∈ Metric.closedBall center R) :
    (∫ u in Icc 0 1, ‖excursionVector a P H e.2 b φ i j u - excursionVector a P H e.1 b φ i j u‖) ≤
      4 * (excursionDirection a H i j e +
        ((supportGap φ center ξ (frameZ a P H e.1 b i) R + supportGap φ center ξ (frameZ a P H e.1 b j) R) +
         (supportGap φ center ξ (frameZ a P H e.2 b i) R + supportGap φ center ξ (frameZ a P H e.2 b j) R))) := by
  sorry

/-- (P7.9) Affine budget of a good fast excursion in terms of `B_e + d_e` and the metric kinetic energies
(`k` over the trimmed frames, `c' = trimFrames p c`): with `τ₀` minimising `r` (P4.7), slope `ξ_b ∈ supportSlopes (φ_b) (Z_i(τ₀))`,
`slope_gap_at_min` (`‖Z_i - Z_j‖ = r(τ₀) ≤ B_e`), `gap_sup_bound` for `l = i, j`, `frameZ_integral_repr`, ball membership M4.1,
weight comparison P7.4–P7.5 (`min(χ(e.1),χ(e.2)) ≤ C χ_l(τ)`), `frame_weight_sum`:
`excursionAffine ≤ C₃ (B_e + d_e + κ + d_e ∫_e ∑_{l∈{i,j}} ∑_b χ_l(τ) metricKinetic_l(τ) dτ)`. -/
theorem affine_excursion_le (D : ℝ) (hD : 0 < D) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), p.D = D → N₀ ≤ p.N →
      StressData p a → p.sigma ≤ 1 / 2 → ∀ (P : CoordinateProj d) (H s rho c : ℝ), (d = 1 ∨ d = 2) →
      speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ (tests : FrameTests d), (∀ b ∈ tests.frames, ConvexLip (tests.test b)) →
      (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N : ℝ) ^ (p.D + 2)) →
      ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j → retainedExcursion a H s rho i j e → fastPassage p a H c i j e →
        fastExteriorGood a H c i j e → (∀ τ ∈ Icc e.1 e.2, 1 / ((17 / 8) * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) →
        excursionAffine a P H tests i j e ≤
          C₃ * (impactParameter a H i j e + excursionDirection a H i j e + metricKappa p +
            (e.2 - e.1) * ∫ τ in Icc e.1 e.2, ∑ b ∈ tests.frames,
              (frameChi a H τ b i * metricKinetic p a P H τ b (tests.test b) i +
               frameChi a H τ b j * metricKinetic p a P H τ b (tests.test b) j)) := by
  sorry

/-- (P7.10) Kinetic part of the affine budget: `ℓ ∑_{i<j} ∑_e d_e ∫_e ∑_b (χ_i K_i + χ_j K_j) ≤ C √(ℓ k) logScale N · J`
(P2.2 swap, `fast_ranks_core (2)`, `marked_metric_bound` with `k ≤ J`, `√(ℓ k) J ≤ √λ J^{3/2}`), and the `κ` term
`ℓ κ k² ·(4N^{2D}) ≤ λ k²` (`retained_card_le`, `κ = N^{-10(D+1)}`). -/
theorem affine_kinetic_budget (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma)
    (hσ' : sigma ≤ 1 / 2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a → ∀ (P : CoordinateProj d) (H s rho c : ℝ),
    (d = 1 ∨ d = 2) → speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
    stressJ p a s < ⊤ → ∀ (tests : FrameTests d), (∀ b ∈ tests.frames, ConvexLip (tests.test b)) →
    (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N : ℝ) ^ (p.D + 2)) →
      ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        (if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e then
          ENNReal.ofReal ((e.2 - e.1) * ∫ τ in Icc e.1 e.2, ∑ b ∈ tests.frames,
            (frameChi a H τ b i * metricKinetic p a P H τ b (tests.test b) i +
             frameChi a H τ b j * metricKinetic p a P H τ b (tests.test b) j)) else 0) ≤
        ENNReal.ofReal (C * (logScale p.N) ^ A *
          (Real.sqrt p.lam * (stressJReal p a s) ^ (3 / 2 : ℝ) + p.lam * (stressJReal p a s) ^ 2)) := by
  sorry

/-- (P7.11) `fast_passage_bound` with the finiteness hypothesis (STATEMENT_ISSUE) assembled:
`levelBudget_split`, bad part `fast_exterior_discard` + P7.3, good part `ℓ ∑ (B_e + d_e)` by `fast_impact_budget_finite`
and `affine_excursion_le`, `affine_kinetic_budget`, with `trim_frame_budget_select` to pass from `tests` to `trimFrames p tests`
(`trim` applied to the selection `fast ∧ good`; `ℓ k²` absorbed by `λ J²`). -/
theorem fast_passage_bound_finite (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta)
    (hσ : 0 < sigma) (hσ' : sigma ≤ 1 / 2) (hB : 0 ≤ B) :
    ∃ c C A : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
    ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N : ℝ) ^ (5 / 12 : ℝ) → ∀ (P : CoordinateProj d) H s rho,
    (d = 1 ∨ d = 2) → speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → stressJ p a s < ⊤ →
    ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e) ≤
      ENNReal.ofReal (C * (logScale p.N) ^ A *
        ((p.N : ℝ) ^ (p.sigma / 2) * Real.sqrt p.lam * (stressJReal p a s) ^ (3 / 2 : ℝ) +
          p.lam * (stressJReal p a s) ^ 2)) := by
  sorry

end Passage

end RepulsiveChaos.FastProofs
