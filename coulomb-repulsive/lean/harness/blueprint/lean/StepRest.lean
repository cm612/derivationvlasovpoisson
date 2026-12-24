import RepulsiveChaos.Step.Comparison

/-!
# STEP-REST (blueprint): statements only

Lemma statements for `relative_pair_comparison`, `geometric_step_tests`, `comparison_from_prices`,
`short_step_comparison`.  Every `sorry` is a statement to be proved by a writer (each under 150 lines).
Definitions are the library ones (`RepulsiveChaos.Step.Comparison`).
-/

namespace RepulsiveChaos.StepRest

open MeasureTheory Set
open Classical
open scoped ENNReal

/-! ## Part SM. monotonicity and restriction of the geometric output (used by `short_step_comparison` and by `restart_step_test`) -/

section PartSM

/-- (SM1) `GeometricStepOutput` is monotone in the constants `C`, `K` (`logScale N ≥ 1` for `N ≥ 2`; every clause is `≤ C * L^K * …` or `≤ C * …` with nonnegative right factors). -/
theorem geometric_output_mono {N : ℕ} (hN : 2 ≤ N) (s : PhysicalStep N) (S : Finset (Fin N))
    {C C' : ℝ} {K K' : ℕ} (hC : C ≤ C') (hK : K ≤ K') (hC0 : 0 ≤ C)
    (h : GeometricStepOutput s S C K) : GeometricStepOutput s S C' K' := by
  sorry

/-- (SM2) Restriction to a smaller union of whole components (same lemma as `geometric_output_restrict` of RestartProofs; prove it ONCE, here).
Every clause is `∀ i ∈ S`, or a sum of nonnegative terms over `internalEdges s S`, which is monotone in `S`; the cardinality clause is the hypothesis. -/
theorem geometric_output_restrict {N : ℕ} (hN : 2 ≤ N) (s : PhysicalStep N) (S S' : Finset (Fin N)) (C C' : ℝ) (K K' : ℕ)
    (hC : 0 ≤ C) (hS : GeometricStepOutput s S C K) (hsub : S' ⊆ S)
    (hwhole : WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S')
    (hcard : ((N-S'.card:ℕ):ℝ) ≤ C'*logScale N^K'*likelihoodScale s.δ N) :
    GeometricStepOutput s S' (max C C') (max K K') := by
  sorry

/-- (SM3) `stepAbsoluteError χ s S back` is monotone in `S` (each summand `charge N * ∫ |…|` is `≥ 0`, also when the integrand is not integrable). -/
theorem stepAbsoluteError_mono {N : ℕ} (χ : ℝ → ℝ) (s : PhysicalStep N) (S S' : Finset (Fin N)) (hS : S' ⊆ S) (back : Bool) :
    stepAbsoluteError χ s S' back ≤ stepAbsoluteError χ s S back := by
  sorry

/-- (SM4) Removing whole components: if `R` is a set of labels with `|R| ≤ m` and every component of the step has at most `C L` labels (`SmallStepGeometry`),
then `S' = S \ ⋃_{i ∈ R} componentLabels i` is a union of whole components with `|S \ S'| ≤ C L m`. -/
theorem remove_components {N : ℕ} (s : PhysicalStep N) (S R : Finset (Fin N)) (C : ℝ) (K : ℕ) (hC : 0 ≤ C)
    (hS : SmallStepGeometry s S C K) :
    ∃ S' : Finset (Fin N), S' ⊆ S ∧ Disjoint S' R ∧ WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S' ∧
      ((S.card-S'.card:ℕ):ℝ) ≤ C*logScale N*R.card := by
  sorry

end PartSM

/-! ## Part RP. `relative_pair_comparison` -/

section PartRP

/-- (RP1) Exponent arithmetic for `N ≥ N₀` (`Real.rpow_le_rpow_of_exponent_le`): `D³ L^K / core → 0`, `D L/(p · (core/D)) → 0` (so `b_e/u_e ≤ sqrt(D/(p u_e)) → 0` for `u_e ≥ core/D`),
`L^K D² → 0`, `D/p ≤ D`, `C L^{-8} L² ≤ 1/8`, `D s L^K ≤ D`. -/
theorem relative_scale_facts (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (C : ℝ) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      C*logScale N^K*(spacingD N)^3/coreRadius δ N ≤ 1/16 ∧
      C*logScale N*Real.sqrt (spacingD N/(likelihoodScale δ N*(coreRadius δ N/spacingD N))) ≤ 1/16 ∧
      C*logScale N^K*spacingD N*scatterS δ N ≤ spacingD N ∧
      C*logScale N^2*(logScale N)^(-8:ℝ) ≤ 1/16 := by
  sorry

/-- (RP2) Deterministic consequences of the prices of ONE internal edge (`EdgePrices`, clause 2 and 3): `b_e ≤ sqrt(D u_e/p)`, `b_e/u_e ≤ sqrt(D/(p u_e))`, and
`∑_{f ≠ e, same component} D b_f/r_f ≤ C' L^{-8}`  (`≤ (C L)²` edges in a component of size `≤ C L`, each `D b_f/r_e < L^{-10}` by clause 3: `r_e r_f u_f > L^{10} q D` and `D³ = q`).
In particular all three terms of the right side of the `relativeError` bound are `≤ 1/16` for `N ≥ N₀`, hence `relativeError < 1/2` follows from the bound. -/
theorem edge_price_consequences (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
    ∀ e ∈ internalEdges s S,
      edgeImpulse s back e ≤ Real.sqrt (spacingD N*edgeSpeed s back e/likelihoodScale δ N) ∧
      edgeSpeed s back e ≤ C'*logScale N ∧
      (∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
        spacingD N*edgeImpulse s back f/edgeRadius s back e) ≤ C'*(logScale N)^(-8:ℝ) := by
  sorry

/-- (RP3) Dwell estimate on the REFERENCE pair path (`refStep`): with `ρ(t) = max(core, |R̄_e(t)|)`, `r_e = min ρ`, `u_e` as in `edgeSpeed`: `∫_{Icc a b} q/ρ(t)² dt ≤ C L b_e`, `b_e = q/(r_e u_e)`.
Proof (paper `I:self`): the relative reference velocity is `w(t) = w(a) + O(C D)` (Lipschitz field: `reference_field_lip`/`outer_force_rows`), so `|t-v| ≲ (ρ(t)+ρ(v))/u_e` (projection on the initial relative velocity if `|w(a)| ≥ r_e/D`, `|I| ≤ D` otherwise);
sum over dyadic shells `y ≥ r_e` with duration `O(y/u_e)` each: `∑ q y^{-2} y/u_e`, a geometric series ending at `y = r_e`.  Pure real analysis on a `C¹` path. [R: ~140 lines] -/
theorem reference_pair_dwell (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, ∀ e ∈ internalEdges s S,
      IntegrableOn (fun t => charge N/(edgeRho s back e t)^2) (Icc s.a s.b) volume ∧
      (∫ t in Icc s.a s.b, charge N/(edgeRho s back e t)^2) ≤ C*logScale N*edgeImpulse s back e := by
  sorry

/-- (RP4) Double integral: for `t ∈ [a,b]`, `∫_a^t ∫_a^v q/ρ(w)² dw dv ≤ C ρ(t) L b_e/u_e` (the inner integral is `≤ C L b_e`; use `|t - v| ≲ (ρ(t) + ρ(v))/u_e`; paper `I:self`, "more precisely"). [R] -/
theorem reference_pair_double_dwell (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, ∀ e ∈ internalEdges s S, ∀ t ∈ Icc s.a s.b,
      (∫ v in Icc s.a t, ∫ w in Icc s.a v, charge N/(edgeRho s back e w)^2) ≤
        C*edgeRho s back e t*logScale N*edgeImpulse s back e/edgeSpeed s back e := by
  sorry

/-- (RP5) Pointwise force secant for the three kernels of the statement: with `ρ = max(core, |y|)` and `|x - y| ≤ ρ/2`,
`q ‖F x - F y‖ ≤ C q ρ^{-3} |x - y|` if `|y| ≥ 2 core` (derivative bound of `coreForce` outside the core; `coreForce_secant_proof`, `core_inner_derivative_proof`), and
`q ‖F x - F y‖ ≤ C M (|x-y|/core)(core/max(|x-y|,|y|))^σ` for `|y| ≤ 2 core` with `M = q/core²` (power law inside; `σ* = σ < 1`), for `F = coreForce core σ`; for `F = radialForce χ (coreForce …) r` with `r ∈ {side/4, R}` the extra factor `χ(|x|/r)` is
Lipschitz with constant `C/r`, and the pairs inside a component have `|x| ≤ C L d`, so only `F = coreForce` or the cutoff region `|x| ~ d/4` matter. -/
theorem force_secant_three (δ σ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ F ∈ ({coreForce (coreRadius δ N) σ, radialForce χ (coreForce (coreRadius δ N) σ) (c₀*spacingD N/4),
        nearForce χ δ σ N} : Set (Pos → Pos)),
    ∀ x y : Pos, ‖x-y‖ ≤ max (coreRadius δ N) ‖y‖/2 →
      charge N*‖F x-F y‖ ≤ C*charge N*(‖x-y‖/(max (coreRadius δ N) ‖y‖)^3 +
        (if ‖y‖ ≤ 2*coreRadius δ N then ((coreRadius δ N)^(-2:ℝ)*(‖x-y‖/coreRadius δ N)*
          (coreRadius δ N/max ‖x-y‖ ‖y‖)^σ) else 0)) := by
  sorry

/-- (RP6) Bootstrap for the relative error (paper `I:self`).  Let `Δ_e(t) = sup_{[a,t]} |R_e - R̄_e|/ρ_e`.  Duhamel on `R_e - R̄_e` with the relative acceleration split as
(self force of the pair, RP5 + RP3/RP4) + (other pairs of the component, `D b_f/r_e` each) + (exterior and mean-field differences, `≤ C L^K D³/r_e`: `∫‖ext_i - ext_j‖ ≤ L^K D²` from `SmallStepGeometry`, `E` Lipschitz with `|X - X̄| ≤ C L^K D s`)
+ (third-body secant terms `|R_e| D² L^K Δ`, absorbed because `D² L^K ≪ 1`).  Continuity/stop argument: the set of `t` with `Δ_e(t) ≤ 1/2` is closed, open (strict inequality `Δ_e ≤ 1/4` is proved on it) and contains `a`.
Output: the bound of the statement and `relativeError < 1/2`.  [R: ~150 lines; split into `Δ`-recursion (algebra) and continuity argument] -/
theorem relative_bootstrap (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
      ∀ e ∈ internalEdges s S,
        relativeError s back e < 1/2 ∧
        relativeError s back e ≤ C*logScale N^K*(spacingD N)^3/edgeRadius s back e +
          C*logScale N*edgeImpulse s back e/edgeSpeed s back e +
          C*(∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
            spacingD N*edgeImpulse s back f/edgeRadius s back e) := by
  sorry

/-- (RP7) Force difference integral for one edge: `∫_I q ‖F(R_e) - F(R̄_e)‖ ≤ C b_e L^K (Δ_e + D³/r_e…)`: on `|R̄| > 2 core` RP5 + RP3 (`∫ q ρ^{-3} |R - R̄| ≤ Δ ∫ q ρ^{-2}`), inside `|R̄| ≤ 2 core` the power-law bound and the projection duration `O(y/u_e)` at radii `y < core` (so `σ < 1` gives `O(M core Δ/u_e) = O(b_e Δ)`).
Integrability: the integrand is continuous on `Icc` (both paths continuous). [R] -/
theorem edge_force_difference (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
    ∀ F ∈ ({coreForce (coreRadius δ N) σ, radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4),
        nearForce χ δ σ N} : Set (Pos → Pos)),
    ∀ e ∈ internalEdges s S,
      IntegrableOn (fun t => charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
        F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) (Icc s.a s.b) volume ∧
      (∫ t in Icc s.a s.b, charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
        F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) ≤
        C*logScale N^K*edgeImpulse s back e*
          (relativeError s back e+(spacingD N)^3/edgeRadius s back e) := by
  sorry

/-- (RP8) Summation (paper `I:intdiff`): `∑_e b_e (D³ L^K/r_e + L b_e/u_e + ∑_f D b_f/r_e) ≤ C L^K D` using the prices (`EdgePrices`, clause 1) and `q b_e/r_e = b_e² u_e ≤ L² b_e²/u_e` (`u_e ≤ C L`, `q = D³`).  Pure algebra on finite sums. -/
theorem price_sum_algebra (N : ℕ) (C₀ P L D q : ℝ) (E : Finset (EdgeLabel N)) (b r u : EdgeLabel N → ℝ) (adj : EdgeLabel N → EdgeLabel N → Prop)
    [DecidableRel adj] (hq : q = D^3) (hD : 0 < D) (hL : 1 ≤ L) (hb : ∀ e ∈ E, 0 ≤ b e) (hr : ∀ e ∈ E, 0 < r e) (hu : ∀ e ∈ E, 0 < u e)
    (hbe : ∀ e ∈ E, b e = q/(r e*u e)) (hu' : ∀ e ∈ E, u e ≤ C₀*L) (hP : (∑ e ∈ E, (b e)^2/u e) +
      (∑ e ∈ E, ∑ f ∈ E.filter (fun f => f ≠ e ∧ adj e f), D*b e*b f/r e) ≤ P) (hC₀ : 0 < C₀) :
    (∑ e ∈ E, b e*(D^3/r e+L*b e/u e+∑ f ∈ E.filter (fun f => f ≠ e ∧ adj e f), D*b f/r e)) ≤
      (1+L*(1+C₀^2*L^2))*P := by
  sorry

/-- (RP9) Assembly of `relative_pair_comparison` (statement copied): RP6 for the first conjunct, RP7 + RP8 for the sum (`F` runs over the three kernels, `relativeError ≤ 1/2`). -/
theorem relative_pair_comparison_assembly (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N →
    ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom →
    ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
      (∀ e ∈ internalEdges s S,
        relativeError s back e < 1/2 ∧
        relativeError s back e ≤ C*logScale N^K*(spacingD N)^3/edgeRadius s back e +
          C*logScale N*edgeImpulse s back e/edgeSpeed s back e +
          C*(∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
            spacingD N*edgeImpulse s back f/edgeRadius s back e)) ∧
      ∀ F ∈ ({coreForce (coreRadius δ N) σ,
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4),
          nearForce χ δ σ N} : Set (Pos → Pos)),
        (∀ e ∈ internalEdges s S, IntegrableOn (fun t =>
          charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
            F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖)
              (Icc s.a s.b) volume) ∧
        (∑ e ∈ internalEdges s S, ∫ t in Icc s.a s.b,
          charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
            F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) ≤
            C*logScale N^K*spacingD N := by
  sorry

end PartRP

/-! ## Part GT. `geometric_step_tests` -/

section PartGT

/-- Common hypothesis on a finite family of steps. -/
def StepData (tuning : StepTuning) (T : ℝ) (N : ℕ) (steps : Finset (ℝ × ℝ)) : Prop :=
  ∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1 ≤ stepLength tuning N

/-- (GT1) Tuning and large components (paper: size of large components).  `η` small, then `c₀` and `C` from `cube_shape_test` (proved), then `sizeC > 2 C'` where `C'` is independent of the confidence `a₀`
(`cube_shape_test` has `∃ c₀ C` BEFORE `∀ a`), finally `c₁` small.  Output: the tuning (before `B`) and, for every `B`, `meshPower`: at most `C p` labels in large components (`n + k ≤ C(mL + a₀ p)`, hence `k ≤ ...`).
Route: (i) `component_cube_count` (deterministic): `n ≤ 27 (k + d⁻¹ ∫_I J)` for a union of components (cover each path by pieces of length `d`); (ii) `cube_shape_test` at the time `a` for `k` and, at a.e. time of `I`, for `J` (bad times by `transferred_tests`, crude energy bound `particle_energy_bound` on the bad set);
(iii) `η` small absorbs `k` into the left side; (iv) a large component has size `> sizeC L`, so it has `n + k > sizeC L` and hence `m ≤ (n+k)/(sizeC L)`, `n + k ≤ C(mL + a₀ p)` gives `n + k ≤ 2 C a₀ p` (take `sizeC > 2C`).
Finite union over the `≤ N^meshPower` steps absorbed in `c`.  [R: ~150 each for (i), (ii), (iv); the enumeration over `m` and `cells : Fin m → Finset GridCell` is exactly the quantifier of `cube_shape_test`.] -/
theorem large_components_tuning (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧ ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          ((largeLabels tuning (physical (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N)) ab.1 ab.2).card:ℝ) ≤
            C*likelihoodScale δ N := by
  sorry

/-- (GT2) Number of labels with an endpoint speed above `C₃ L`: `≤ C p` at both endpoints (product exponential moment `∫ e^{c|v|} f_t ≤ K`, Markov with `N` independent marks (Chernoff for the count of heavy marks), then `transferred_tests`).
The tuning is an INPUT here (does not matter). -/
theorem endpoint_speed_tail (δ σ T pad Cdata cdata : ℝ) (tuning : StepTuning) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C₃ C c : ℝ, 0 < C₃ ∧ 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          ((Finset.univ.filter (fun i : Fin N => C₃*logScale N < ‖(particleFlow δ σ ab.1 Z i).2‖ ∨
              C₃*logScale N < ‖(particleFlow δ σ ab.2 Z i).2‖)).card:ℝ) ≤ C*likelihoodScale δ N ∧
          (∑ i ∈ Finset.univ.filter (fun i : Fin N => C₃*logScale N < ‖(particleFlow δ σ ab.1 Z i).2‖),
            ‖(particleFlow δ σ ab.1 Z i).2‖) ≤ C*likelihoodScale δ N ∧
          (∑ i ∈ Finset.univ.filter (fun i : Fin N => C₃*logScale N < ‖(particleFlow δ σ ab.2 Z i).2‖),
            ‖(particleFlow δ σ ab.2 Z i).2‖) ≤ C*likelihoodScale δ N := by
  sorry

/-- (GT3) Row tests on the three arrays (`Y ∈ {physical s, refStep s false, refStep s true}`), pointwise in time: for all labels `i` and every dyadic radius `r = 2^k d ≤ 1`, the number of labels within `r` is `≤ C (N r³ + p)`
(`Step/Exterior/Count.lean`; for `refStep` transfer of the product law from the launch time).  Omit the centres whose counts exceed `C L^K` (`omit_rows` with `U` an indicator of the ball, mean `N r³`).  Consequently, for the kernel `q max(d, r)^{-3}`:
`∑_{j ≠ i} q max(d,|x_ij|)^{-3} ≤ C L^K (N r_0³ + ...)`.  The deterministic output actually needed by `SmallStepGeometry` is stated in GT4. -/
theorem neighbour_counts (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a₀ c₀ : ℝ) (ha₀ : 0 < a₀) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ (i : Fin N) (k : ℕ),
        c₀*spacingD N*2^k ≤ 1 →
        ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧ ‖(Z i).1-(Z j).1‖ ≤ c₀*spacingD N*2^k)).card:ℝ) ≤
          C*((N:ℝ)*(c₀*spacingD N*2^k)^3+likelihoodScale δ N) := by
  sorry

/-- (GT4) Inverse-cube rows (`SmallStepGeometry`, 6th and 7th clauses) and reverse packing.  After omitting `O_L(p)` labels (and their components, SM4), `∫_{Icc a b} inverseCubeRow s Y t i ≤ C L^K D` for `i` in the retained list,
for `Y ∈ {physical s, refStep s false, refStep s true}` (paper: at any time a `D`-ball meets `O(L)` retained particles by separation and displacement bound; the rows of `q max(d,r)^{-3}` towards all sources are `O_L(m + p)` for any `m` centres, by packing the centres on dyadic annuli;
select the `m` centres whose row integral exceeds `D L^A`: `m D L^A ≤ C D L^C (m + p) + o(D)`; `A > C + 1` gives `m ≤ C p`).  DETERMINISTIC given GT3 on a time grid of mesh `≤ d/(4 C L)` and the speed bound; the time-uniformity uses that a `D`-ball is covered by `O(L³)` balls of radius `d`.  [R: ~300 lines, split packing / selection / time grid] -/
theorem inverse_cube_row_omission (δ σ T pad Cdata cdata : ℝ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∃ R : Finset (Fin N), (R.card:ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
            ∀ i, i ∉ R → (∀ back : Bool,
              IntegrableOn (fun t => inverseCubeRow s (refStep s back) t i) (Icc s.a s.b) volume ∧
              (∫ t in Icc s.a s.b, inverseCubeRow s (refStep s back) t i) ≤ C*spacingD N*logScale N^K) ∧
              (IntegrableOn (fun t => inverseCubeRow s (physical s) t i) (Icc s.a s.b) volume ∧
              (∫ t in Icc s.a s.b, inverseCubeRow s (physical s) t i) ≤ C*spacingD N*logScale N^K) := by
  sorry

/-- (GT5) Absolute exterior rows of the physical and reference arrays: for every label `i` and a.e. time, `∑_j q ‖coreForce (X_ij) - radialForce … (d/4) (X_ij)‖ ≤ C` (conjunct 3 of `exterior_step_test`, `J = univ`), so that the
exterior work term of `projected_virial` for a small component `J` (`physicalExterior`) is `≤ C (size) D`: `∫_I ∑_{i ∈ J} ∑_{j ∉ J} q ‖coreForce‖ ≤ |J| (C + 1) D` since the sources `j ∉ J` are at distance `≥ d` from `J` (`component_geometry`, 4th clause) so `coreForce = radialForce(…)`'s complement plus the plateau part inside `d/4 ≤ d`.
Deterministic given `exterior_step_test` at a.e. time (`transferred_tests` volume form + the crude bound `|row| ≤ N q core^{-2}`). -/
theorem exterior_abs_row_integral (δ σ T pad Cdata cdata : ℝ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∀ J : Finset (Fin N), (J.card:ℝ) ≤ logScale N*C →
            WholeComponents (physical s) s.a s.b (stepSide tuning N) J →
            physicalExterior δ σ (physical s) (fun _ => J) s.a s.b ≤ C*(J.card:ℝ)*spacingD N := by
  sorry

/-- (GT6) Virial for the small components (`projected_virial`, PROVED): for a non-large component `J` (`|J| ≤ k := ⌈sizeC L⌉`, entry times `0`) the weighted work
`∫ ∑ F_ij (s + |w_ij|) = s · physicalWeightedWork ≤ C s (k³ s + k E)`, with `E ≤ C k D` (GT5), i.e. `≤ C L^K (s² + s D)`.  Deterministic. -/
theorem small_component_work (δ σ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (Cext : ℝ) (hCext : 0 < Cext) (k₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ a b : ℝ, a ≤ b → b-a ≤ spacingD N →
      ∀ J : Finset (Fin N), (J.card:ℝ) ≤ k₀*logScale N → 1 ≤ J.card →
      physicalExterior δ σ (fun t => particleFlow δ σ t Z) (fun _ => J) a b ≤ Cext*(J.card:ℝ)*spacingD N →
      (∫ t in Icc a b, ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k),
        physicalPairForce δ σ (particleFlow δ σ t Z) j k *
          (scatterS δ N+pairSpeed (particleFlow δ σ t Z) j k)) ≤
        C*logScale N^3*((scatterS δ N)^2+scatterS δ N*spacingD N) := by
  sorry

/-- (GT7) Price tests (`EdgePrices`, both directions) after omission: dyadic ranges `r_e ≍ r ≲ D`, `u_e ≍ u ≲ 1`; the conditional probability of a pair given either initial mark is `O(D r² u⁴)`
(`two_time_mass` at `O(D u/r)` mesh times; the relative speed stays `O(u)` by the Lipschitz field); for two distinct pairs the bounds multiply by conditioning on a common endpoint, and for disjoint pairs one gains `O_L(D³)` (initial proximity).
Expectations of the two sums of `I:prices`: `O_L(N² D q² u)` and `O_L(N³ D³ q² r_f u_e³ u_f³)`, both `O_L(D)`.  Remove components with a summand `> D/p` and with `r_e r_f u_f ≤ L^{10} q D` (expected witnesses `O_L(N³ D⁴ q²) = O_L(1)`), one witness per component by `disjoint_tuple_test`.
Statement: some retained list `S₂` (union of whole components) satisfies the three `EdgePrices` clauses for both directions.  The pair path used is the REFERENCE path launched from the ACTUAL marks (law: product at launch by transfer), edges are those of the PHYSICAL components.  [R: ~400 lines; split: pair probability / one-pair expectation / two-pair expectation / selection] -/
theorem edge_price_test (δ σ T pad Cdata cdata : ℝ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∀ S : Finset (Fin N), WholeComponents (physical s) s.a s.b (stepSide tuning N) S →
          ∃ S₂ : Finset (Fin N), S₂ ⊆ S ∧ WholeComponents (physical s) s.a s.b (stepSide tuning N) S₂ ∧
            ((S.card-S₂.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧ ∀ back : Bool, EdgePrices s S₂ back C K := by
  sorry

/-- (GT8) Reference-contact deletion (clause 5 of `GeometricStepOutput`): remove the components whose reference trajectories come within `d/2` of the reference trajectories of omitted labels (`R`, `|R| ≤ C L^K p`).
Deterministic: the omitted labels visit `O_L(p)` cubes in total (endpoint speed sums: `n ≤ C(k + d⁻¹ ∫J)`), each cube meets `O_L(1)` remaining reference trajectories (initial packing GT3 at the launch time, speeds `O(L)`, displacement `≤ L D`);
distinct remaining components stay at distance `≥ d - o(D)` on the reference trajectories (`component_geometry`, 4th clause for the physical, `‖phys - ref‖ ≤ o(D)`).  Applies in both directions and needs no iteration. [R] -/
theorem reference_contact_deletion {N : ℕ} (s : PhysicalStep N) (S R : Finset (Fin N)) (C : ℝ) (K : ℕ)
    (hS : SmallStepGeometry s S C K) (hRS : ∀ j, j ∉ S → j ∈ R) :
    ∃ S' : Finset (Fin N), S' ⊆ S ∧ WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S' ∧
      (∀ back : Bool, ∀ i ∈ S', ∀ j, j ≠ i → (∃ t ∈ Icc s.a s.b, pairDist (refStep s back t) i j < stepSide s.tuning N/2) →
        sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j) ∧
      ((S.card-S'.card:ℕ):ℝ) ≤ C*logScale N^(K+2)*((R.card:ℝ)+
        (stepSide s.tuning N)⁻¹*∫ t in Icc s.a s.b, ∑ j ∈ R, ‖(physical s t j).2‖) := by
  sorry

/-- (GT9) Assembly of `geometric_step_tests` (statement copied).  `tuning` from GT1; for `B, meshPower`: GT1, GT2, GT4, GT5, GT7 supply the `G`s (intersect with `sampleGood_inter` of RestartProofs, same statement; and with `goodInitial`);
for `Z ∈ G` and each step define, in this order, `S₀ = univ \ largeLabels`, remove components with a speed `> C₃ L` at an endpoint (SM4), remove the components of the labels in `R` of GT4 (SM4), apply GT7 (prices), then GT8, then the small-component clauses:
`SmallStepGeometry` = whole (by construction), disjoint from large, size `≤ sizeC L` (non-large), speeds `≤ C L` on `[a,b]` (endpoint speeds `≤ C₃ L` plus `∫ F ≤ ...` change `O_L(s + LD)` by GT6; this is the bound `‖v(t)‖ ≤ ‖v(a)‖ + ∫ |F|` with `∫ ∑_j F_ij ≤ s + D` from GT6 and the exterior impulse),
`‖phys - ref‖ ≤ C L^K D s` (`displacement_bound`, deterministic from GT6 and the exterior row `≤ p D` of `exterior_step_test`, with the exterior test applied on both arrays, `J = univ`), inverse-cube rows (GT4), exterior acceleration differences within a component
(`|K(x)-K(y)| ≲ |x-y|(|x|^{-3} + |y|^{-3})`, diameter `≤ 4 d size` and GT4: `D² L^K`).  Cardinality: sum of the removed counts times component size `≤ C L`.  The clause for `i ∉ large` is GT6 applied to `componentLabels i` (non-large components have `size ≤ sizeC L`, so `|J| ≤ sizeC L`). -/
theorem geometric_step_tests_assembly (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
        (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧
          ab.2-ab.1 ≤ stepLength tuning N) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∃ S : Finset (Fin N), GeometricStepOutput s S C K := by
  sorry

end PartGT

/-! ## Part CP. `comparison_from_prices` -/

section PartCP

/-- The conclusion of `relative_pair_comparison` for one `(s, S, back)` (used as a hypothesis below, so that the lemmas of this part are deterministic and stand alone). -/
def RelPairOutput {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (s : PhysicalStep N) (S : Finset (Fin N)) (back : Bool) (C : ℝ) (K : ℕ) : Prop :=
  (∀ e ∈ internalEdges s S, relativeError s back e < 1/2) ∧
  ∀ F ∈ ({coreForce (coreRadius δ N) σ, radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4),
      nearForce χ δ σ N} : Set (Pos → Pos)),
    (∀ e ∈ internalEdges s S, IntegrableOn (fun t => charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
        F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) (Icc s.a s.b) volume) ∧
    (∑ e ∈ internalEdges s S, ∫ t in Icc s.a s.b, charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
        F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) ≤ C*logScale N^K*spacingD N

/-- (CP1) Row identity (algebra): for `N ≥ 2`, `force δ σ Z i - E f t (Z i).1 = ∑_j forceRow δ σ f t Z i j` (the `(N-1)⁻¹ E` terms sum over the `N-1` labels `j ≠ i`; `forceRow … i i = 0`;
unfold `force`, `CoulombCutoff.particleForce`). -/
theorem force_sub_field_eq_rows (δ σ : ℝ) {N : ℕ} (hN : 2 ≤ N) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) (i : Fin N) :
    force δ σ Z i - E f t (Z i).1 = ∑ j, forceRow δ σ f t Z i j := by
  sorry

/-- (CP2) Exact identity for the step remainder.  Let `ρ_i(u) = ∑_{j ≠ i} q (K(X_ij(u)) - K(X̄_ij(u)))`, `K = coreForce core σ`, `X = physical`, `X̄ = refStep s back`.  Then
`scaledError s back (stepFinish s back) i - ∑_j fullImpulse s back i j = ∫_{launch}^{finish} (((finish-u)/D) • ρ_i(u), ρ_i(u))`.
Proof: `X̄_i` solves `Ẍ̄ = E(X̄)` (`ReferenceFlow.deriv`), `X_i` solves `Ẍ = force` (`IsEntireTrajectory`); `force - E(X̄_i) = ∑_j q K(X_ij) - E(X̄_i)` hence `Δacc - ∑_j forceRow(ref) = ρ_i` (the `E` terms cancel exactly);
`Δx(launch) = Δv(launch) = 0`; double integration by parts (`intervalIntegral.integral_eq_sub_of_hasDerivAt`, Fubini on the triangle).  Valid for both orientations. [R: ~140 lines, derivative bookkeeping] -/
theorem remainder_identity (T pad Cdata cdata : ℝ) {N : ℕ} (s : PhysicalStep N) (hs : s.Valid T pad Cdata cdata) (back : Bool) (i : Fin N) :
    scaledError s back (stepFinish s back) i - ∑ j, fullImpulse s back i j =
      ∫ u in stepLaunch s back..stepFinish s back,
        (((stepFinish s back-u)/spacingD N) •
            (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), charge N •
              (coreForce (coreRadius s.δ N) s.σ ((physical s u i).1-(physical s u j).1) -
                coreForce (coreRadius s.δ N) s.σ ((refStep s back u i).1-(refStep s back u j).1))),
          ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), charge N •
              (coreForce (coreRadius s.δ N) s.σ ((physical s u i).1-(physical s u j).1) -
                coreForce (coreRadius s.δ N) s.σ ((refStep s back u i).1-(refStep s back u j).1))) := by
  sorry

/-- (CP3) Scaled error and the total physical row (stability, Gronwall for the Lipschitz field `E`): for `i` and `s.b - s.a ≤ D`,
`maxStepError s back i ≤ C ∫_{Icc a b} ‖∑_j forceRow s.δ s.σ s.f u (physical s u) i j‖ du`.  (`Δacc = ∑_j forceRow(phys) + E(X_i) - E(X̄_i)`, `|E(X)-E(X̄)| ≤ Λ |X - X̄| ≤ Λ D |e_x|`, Gronwall over time `≤ D`, `Λ D ≤ 1/2`;
`CP1`, `reference_field_lip`/`outer_force_rows` for `Λ`.) -/
theorem scaled_error_gronwall (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
      ∀ back : Bool, ∀ i : Fin N, IntegrableOn (fun u => ‖∑ j, forceRow δ σ s.f u (physical s u) i j‖) (Icc s.a s.b) volume ∧
        maxStepError s back i ≤ C*∫ u in Icc s.a s.b, ‖∑ j, forceRow δ σ s.f u (physical s u) i j‖ := by
  sorry

/-- (CP4) Internal/exterior split (algebra + support of the cutoff): for all `u`, `∑_j forceRow(Z) i j = exteriorStepRow χ δ σ side f u Z univ i + ∑_{j ≠ i} q radialForce χ (coreForce …) (side/4) (Z_i.1 - Z_j.1)`
(definition of `exteriorStepRow`); and `radialForce … (side/4) x = 0` for `‖x‖ ≥ side/2` (`hχ.outer`: `χ = 0` for `r ≥ 2`), so on a physical (or reference) array in which `i, j` are not in the same component the term vanishes
(`component_geometry` 4th clause: distance `≥ side`; for the reference array use `‖phys - ref‖ ≤ C L^K D s = o(D)`). -/
theorem exterior_split (δ σ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {N : ℕ} (side : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) (i : Fin N) :
    ∑ j, forceRow δ σ f t Z i j = exteriorStepRow χ δ σ side f t Z Finset.univ i +
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), charge N • radialForce χ (coreForce (coreRadius δ N) σ) (side/4) ((Z i).1-(Z j).1) := by
  sorry

/-- (CP5) Internal part of the remainder, `L²` form.  From `relative_pair_comparison` (`RelPairOutput`, hypothesis) and the geometry: `∑_{i ∈ S} (∫_I ‖∑_{j ∈ comp(i)} q (K^{d/4}(X_ij) - K^{d/4}(X̄_ij))‖)² ≤ C L^K D`.
Each `i`'s inner integral is `≤ ∑_{e ∋ i} ∫ q‖ΔF‖ ≤ C` (relative error `< 1/2`, prices) and `∑_i (…) ≤ 2 ∑_e ∫ q ‖ΔF‖ ≤ C L^K D` (each edge has two endpoints), hence the square sum is `≤ max · sum`.  Pure algebra on finite sums. -/
theorem internal_L2 {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (s : PhysicalStep N) (S : Finset (Fin N)) (back : Bool) (C : ℝ) (K : ℕ)
    (hRP : RelPairOutput δ σ χ s S back C K) (hC : 0 ≤ C) (Cm : ℝ) (hCm : 0 ≤ Cm) (hmax : ∀ i ∈ S,
      (∑ e ∈ (internalEdges s S).filter (fun e => e.1 = i ∨ e.2 = i), ∫ t in Icc s.a s.b,
        charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((physical s t e.1).1-(physical s t e.2).1)-
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) ≤ Cm) :
    (∑ i ∈ S, (∑ e ∈ (internalEdges s S).filter (fun e => e.1 = i ∨ e.2 = i), ∫ t in Icc s.a s.b,
        charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((physical s t e.1).1-(physical s t e.2).1)-
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((refStep s back t e.1).1-(refStep s back t e.2).1)‖)^2) ≤
      2*Cm*C*logScale N^K*spacingD N := by
  sorry

/-- (CP6) Exterior rows, Cauchy-Schwarz in time: `∑_i (∫_I ‖row_i‖)² ≤ (b-a) ∫ ∑_i ‖row_i‖² ≤ D · Cgeom L^K N D³` (premise 1 of `comparison_from_prices`), on both arrays. -/
theorem exterior_rows_L2 {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (s : PhysicalStep N) (Y : ℝ → Config N) (Cgeom : ℝ) (Kgeom : ℕ) (hC : 0 ≤ Cgeom)
    (hab : s.b-s.a ≤ spacingD N) (hint : ∀ i, IntegrableOn (fun t => ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖) (Icc s.a s.b) volume)
    (hint2 : ∀ i, IntegrableOn (fun t => ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖^2) (Icc s.a s.b) volume)
    (h1 : (∫ t in Icc s.a s.b, ∑ i, ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖^2) ≤
      Cgeom*logScale N^Kgeom*N*(spacingD N)^3) :
    (∑ i, (∫ t in Icc s.a s.b, ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖)^2) ≤
      Cgeom*logScale N^Kgeom*N*(spacingD N)^4 := by
  sorry

/-- (CP6b) Column packing (DETERMINISTIC; this is why no column test is needed): for EVERY source `j` (retained or not) and every time,
`∑_{i ∈ S, i ≠ j} q max(side, |x_ij|)^{-3} ≤ C L^K` on the reference array, hence the time integral is `≤ C D L^K`.
The retained labels lie in components that are pairwise `≥ side` apart on the physical paths (`component_geometry`, 4th clause), hence `≥ side/2` apart on the reference array (displacement `≤ C L^K D s = o(D)`, clause 5 of `SmallStepGeometry`);
each component has `≤ C L` labels (clause 3) and diameter `≤ 4 side · size` (`component_geometry`, 5th clause).  A ball of radius `r` meets `≤ C (r/side + L)³` components, so `≤ C L (r/side + L)³` retained labels;
dyadic shells `r_k = 2^k side ≤ 1`: `∑_k q r_k^{-3} · C L (2^k + L)³ ≤ C L (q/side³) (#scales + L³)`, `q/side³ = c₀^{-3}`, `#scales ≤ L`. -/
theorem column_packing (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.tuning = tuning →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool,
    ∀ Y ∈ ({physical s, refStep s back} : Set (ℝ → Config N)), ∀ j : Fin N, ∀ t ∈ Icc s.a s.b,
      (∑ i ∈ S.filter (fun i => i ≠ j), charge N/(max (stepSide s.tuning N) (pairDist (Y t) i j))^3) ≤ C*logScale N^K := by
  sorry

/-- (CP7) Exterior secant (paper "In comparing the exterior forces"): `∑_{i ∈ S} ∫_I ‖ext(phys)_i - ext(ref)_i‖ ≤ C L^K D² ∑_j maxStepError s back j` given the inverse-cube row integrals of `SmallStepGeometry` (receivers) and the COLUMN bound
`∫ ∑_{i ∈ S} q max(d, |x_ij|)^{-3} ≤ C D L^K` for every source `j`, even omitted (packing of retained receivers; hypothesis, supplied by `inverse_cube_row_omission` for the transposed sum).
Pointwise secant `|K(x)-K(y)| ≲ |x-y|(|x|^{-3}+|y|^{-3})` for the exterior part of the kernel (`coreForce` outside `core`, plateau of `χ`), `|X - X̄| = D |e_x| ≤ D d`.  The `E(X_i) - E(X̄_i)` term is `≤ Λ D d_i`, sum `≤ Λ D² ∑ d_i·`(time `D`). -/
theorem exterior_secant (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ → s.tuning = tuning →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool,
      (∀ Y ∈ ({physical s, refStep s back} : Set (ℝ → Config N)), ∀ j, (∫ t in Icc s.a s.b, ∑ i ∈ S.filter (fun i => i ≠ j),
        charge N/(max (stepSide s.tuning N) (pairDist (Y t) i j))^3) ≤ Cgeom*spacingD N*logScale N^Kgeom) →
      (∑ i ∈ S, ∫ t in Icc s.a s.b, ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i -
          exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (refStep s back t) Finset.univ i‖) ≤
        C*logScale N^K*(spacingD N)^2*(∑ j, maxStepError s back j) := by
  sorry

/-- (CP8) The linear/square bound `(I:lin)`: `∑_{i ∈ S} (d_i² + R_i) ≤ C L^K D`.  By CP3 and CP4, `d_i ≤ C(∫‖ext(phys)_i‖ + ∫‖∑_j q K^{d/4}(X_ij)‖)`; the internal sum is `∑_j q K^{d/4}(X̄_ij)`-part (zero: reference array has no internal, it is the same decomposition)
so `d_i ≤ C(∫‖ext(phys)_i‖ + ∫ ‖internal difference‖ ...)`; squares: CP5, CP6, plus `∑ b_e²` (prices) for the self-force of internal pairs.  `R_i = stepRemainder` by CP2: `R_i ≤ ∫‖ext(phys) - ext(ref)‖_i + ∫‖internal difference‖_i + Λ ∫ |X - X̄|`, sum by CP5, CP7, relative_pair_comparison, premise 2.
All as deterministic inequalities between the listed hypotheses and the conclusion.  [R: ~150 lines, algebra of seven terms; split `d`-part and `R`-part] -/
theorem lin_bound (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ → s.tuning = tuning →
    ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom →
    (∀ back : Bool, ∀ Y ∈ ({physical s, refStep s back} : Set (ℝ → Config N)),
      (∫ t in Icc s.a s.b, ∑ i, ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖^2) ≤
        Cgeom*logScale N^Kgeom*N*(spacingD N)^3) →
    (∀ back : Bool, (∑ i, maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/(spacingD N)) →
    ∀ back : Bool, (∑ i ∈ S, ((maxStepError s back i)^2 + stepRemainder s back i)) ≤ C*logScale N^K*spacingD N := by
  sorry

/-- (CP9) The absolute work `(I:work)`: `stepAbsoluteError χ s S back ≤ C L^K R`.  Pair score `cs(z,z') = ⟨s(z) - s(z'), K(x-x')⟩ - (row terms)` (`centredScore`), so
`|cs(phys) - cs(ref)| ≤ |Δ score|·|K(R̄)| + |score|·|K(R) - K(R̄)| + (centring-term differences)`.
(a) internal pairs: `|score| ≤ C L` times `∫ q‖K(R)-K(R̄)‖` (`RelPairOutput` for `F = nearForce`): `≤ C L^K D ≤ R`; (b) `|Δ score| ≤ C (D |e_x| + |e_v|) ≤ C(d_i + d_j)`, times the absolute rows between retained particles up to `2R`
(premise 3, `≤ C L^K R`) times the time length `D` and `∑ d_i ≤ L^K/D`: `R L^K`; (c) internal `b_e (d_i + d_j)`, `∑ ≤ sqrt(∑ b_e²) sqrt(∑ d²) ≤ L^K D`; (d) the projections (centring) have first derivatives `O(R)` by moving the derivative to the density (`outer_global_joint_C1`, `kernelConv_C1_holder`),
cost `R D ∑ d_i ≤ L^K R`.  Integrability of each term: continuity on `Icc`. [R: ~150 lines per piece (a),(b),(c),(d) — four lemmas] -/
theorem absolute_work_bound (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ → s.tuning = tuning →
    ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom →
    (∀ back : Bool, (∑ i, maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/(spacingD N)) →
    (∀ back : Bool, ∀ t ∈ Icc s.a s.b, ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => j ≠ i),
        charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N)
          ((refStep s back t i).1-(refStep s back t j).1) -
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
          ((refStep s back t i).1-(refStep s back t j).1)‖) ≤
        Cgeom*logScale N^Kgeom*radiusR δ N) →
    ∀ back : Bool, stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N := by
  sorry

/-- (CP10) Assembly of `comparison_from_prices` (statement copied): `lin_bound` for the first conjunct, `absolute_work_bound` for the second; the column hypothesis of `lin_bound` is NOT among the premises of the statement:
it is derived inside the proof by `column_packing` (deterministic, from `SmallStepGeometry`) and integrated over the step (length `≤ D`); the ROW integrals (retained receiver, all sources) are the clauses of `SmallStepGeometry`. -/
theorem comparison_from_prices_assembly (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hgeom : 0 < Cgeom) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N →
    ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ → s.tuning=tuning →
    ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom →
    (∀ back : Bool, ∀ Y ∈ ({physical s,refStep s back} : Set (ℝ → Config N)),
      (∫ t in Icc s.a s.b, ∑ i,
        ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖^2) ≤
        Cgeom*logScale N^Kgeom*N*(spacingD N)^3) →
    (∀ back : Bool, (∑ i, maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/(spacingD N)) →
    (∀ back : Bool, ∀ t ∈ Icc s.a s.b, ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => j ≠ i),
        charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N)
          ((refStep s back t i).1-(refStep s back t j).1) -
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
          ((refStep s back t i).1-(refStep s back t j).1)‖) ≤
        Cgeom*logScale N^Kgeom*radiusR δ N) →
      ∀ back : Bool,
        (∑ i ∈ S, ((maxStepError s back i)^2 + stepRemainder s back i)) ≤
          C*logScale N^K*spacingD N ∧
        stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N := by
  sorry

end PartCP

/-! ## Part SC. `short_step_comparison` -/

section PartSC

/-- (SC1) Exterior row test on ALL labels and a.e. time on both arrays: `∫_{Icc a b} ∑_i ‖exteriorStepRow χ δ σ side f t (Y t) univ i‖² ≤ C L^K N D³` for `Y ∈ {physical s, refStep s back}` (premise 1 of `comparison_from_prices`).
Route: conjunct 2 of `exterior_step_test` (C4; still `sorry` in `Step/Geometry.lean`; takes `c₀` of the tuning and `a`) at all times of a fine grid is NOT enough: use `transferred_tests` in its a.e.-time form
(exceptional-time volume `≤ exp(-p)`, outside it `∑_i ‖row_i‖² ≤ C L^K N D²`; at exceptional times the crude bound `∑_i ‖row_i‖² ≤ N · (N q core^{-2})²` times `exp(-p)` is negligible since `p = N^{1/6-δ/8}`).  Integrate over a step of length `≤ D`.
For the reference array the law at time `t` is the product law (transfer from the launch time; `refStep_continuousOn` for measurability of the events). -/
theorem exterior_rows_test (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∀ back : Bool, ∀ Y ∈ ({physical s, refStep s back} : Set (ℝ → Config N)),
            (∫ t in Icc s.a s.b, ∑ i, ‖exteriorStepRow χ δ σ (stepSide tuning N) f t (Y t) Finset.univ i‖^2) ≤
              C*logScale N^K*N*(spacingD N)^3 := by
  sorry

/-- (SC0) Maximal speed (paper l.250: "`max_i |V_i| ≲_B p` up to the stop"). Event `A = {(t,Z) | ∃ i, C₀ p < ‖v_i‖}`: by the exponential tail of `f t` and the union over `i`,
`productLaw f t N (A_t) ≤ N C e^{-c C₀ p} ≤ e^{-a p}` for `C₀` large. `transferred_tests` (volume form): the exceptional times have measure `≤ e^{-p}`. A time `t` with `‖v_i(t)‖ > 2 C₀ p` would give, as `‖F_i‖ ≤ N q core^{-2}` (polynomial),
an interval of length `≥ C₀ p/(N q core^{-2}) ≫ e^{-p}` of exceptional times inside `[0, stopTime]` (if `stopTime` itself is `< e^{-p/2}`, use the initial bound at time `0`: include `0` in the grid `times`). -/
theorem max_speed_bound (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (B : ℝ) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ t ∈ Icc 0 (stopTime δ σ T B f Z), ∀ i : Fin N,
          ‖(particleFlow δ σ t Z i).2‖ ≤ C*likelihoodScale δ N := by
  sorry

/-- (SC2) Total scaled error over ALL labels (premise 2): `∑_i maxStepError s back i ≤ C L^K / D`.
(b) Omitted labels (`≤ C L^K p` of them): `d_i ≤ C p` directly from (SC0), as in the paper (l.754): the velocity part of `e_i` is `≤ ‖v_i(t)‖ + ‖v̄_i(t)‖ ≤ C p` (the reference speed changes by `O(1)`), the position part is
`D⁻¹ ∫_I (…) ≤ C p` as `|I| ≤ D`. Total `≤ C L^K p² ≤ C L^K/D` because `p² = N^{1/3-δ/4}`. No pair estimate is needed.
(a) Labels in components of `S` (retained): Cauchy-Schwarz and (I:lin)-type bounds: `∑_{i∈S} d_i ≤ sqrt(N · ∑ d_i²)`, `∑_{i∈S} d_i² ≤ C L^K (N D⁴ + ∑_e b_e²) ≤ C L^K D` from CP3, CP5, CP6 with premise 1 (SC1), so `∑ d_i ≤ C L^K sqrt(N D) = C L^K/D`.
The good set is the intersection of those of `geometric_step_tests`, SC0, SC1. [split (a), (b)] -/
theorem total_error_bound (δ σ T pad Cdata cdata : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∀ back : Bool, (∑ i, maxStepError s back i) ≤ C*logScale N^K/spacingD N := by
  sorry

/-- (SC3) Ring rows (premise 3), DETERMINISTIC ("by packing", paper l.773): distinct retained components stay at distance `≥ side/2` on the reference array for all times of the step (clause 5 of `GeometricStepOutput`), and each has `≤ C L^K` labels.
Hence for `i ∈ S` and `r ≥ side/4` the number of `j ∈ S` with `|x_ij| ≤ r` is `≤ C L^K (r/side)³` (one label in the ball for each component: these points are `side/2`-separated; volume). The kernel difference vanishes for `|x| ≤ side/4` and for `|x| ≥ 2R` and is
`≤ C |x|⁻²`: sum over `r_k = 2^k side/4 ≤ 4R`: `∑_k N⁻¹ r_k⁻² C L^K (r_k/side)³ ≤ C L^K ∑_k r_k ≤ C L^K R` as `N side³ = c₀³`. Same counting lemma as `column_packing` (CP6b): prove the count once. No omission, no probability, no time grid. -/
theorem ring_row_packing (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ → s.tuning = tuning →
    ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom →
      ∀ back : Bool, ∀ t ∈ Icc s.a s.b, ∀ i ∈ S,
        (∑ j ∈ S.filter (fun j => j ≠ i),
          charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N)
            ((refStep s back t i).1-(refStep s back t j).1) -
            radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
            ((refStep s back t i).1-(refStep s back t j).1)‖) ≤ C*logScale N^K*radiusR δ N := by
  sorry

/-- (SC4) Assembly of `short_step_comparison` (statement copied). Order of the choices:
1. `tuning` from `geometric_step_tests`; then `B`, `meshPower`; constants `C_g, c_g, K_g` and the good set `G_g`.
2. SC1, SC2 (same `tuning`, `B`, `meshPower`): constants `C₁, K₁`; intersect the good sets (`outer_sampleGood_inter`).
3. `S` from `geometric_step_tests`; premise 3 by SC3 with `Cgeom := C_g`, `Kgeom := K_g`: constants `C₃, K₃`. No label is removed.
4. `comparison_from_prices` with `max C_g C₁ C₃`, `max K_g K₁ K₃` (SM1: `GeometricStepOutput` is monotone in `(C,K)`). -/
theorem short_step_comparison_assembly (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
        (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧
          ab.2-ab.1 ≤ stepLength tuning N) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∃ S : Finset (Fin N), GeometricStepOutput s S C K ∧
            ∀ back : Bool,
              (∑ i ∈ S, ((maxStepError s back i)^2 + stepRemainder s back i)) ≤
                C*logScale N^K*spacingD N ∧
              stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N := by
  sorry

end PartSC

end RepulsiveChaos.StepRest
