import RepulsiveChaos.Restart.Assembly
import RepulsiveChaos.Restart.Pure.Colour
import RepulsiveChaos.Restart.Pure.Positive
import RepulsiveChaos.Restart.Pure.Lists
import RepulsiveChaos.Restart.Pure.Canon
import RepulsiveChaos.Restart.Rest.Coefficient.Uniform

/-!
# VariationAssemblySplit: split of VT11 (`shell_variation_test_assembly` = library `shell_variation_test`)

Statements only (`sorry`), each lemma with at most ~80 lines of proof.  Auditor report 2026-12-24.

## Notation (all scales are the library ones, `N ≥ N₀`)
`q = charge N = 1/N`, `D = spacingD N = N^{-1/3}`, `R = radiusR δ N = N^{-1/6-δ/4}`, `τ = avgTau δ N = N^{-1/6+δ/6}`, `ε = coreRadius δ N = N^{-2/3+δ}`,
`M = coreM δ N = q/ε² = N^{1/3-2δ}`, `p = likelihoodScale δ N = N^{1/6-δ/8} = N^θ`, `L = logScale N`, `σ' = lagEnd δ N late ∈ {R, τ}`,
for a shell of radius `r`: `U = shellU = q r/max(r,ε)²`, `ell = r/σ'`, `m = shellMass = N σ' r²`, `g = shellGradient`, `I = shellVisit`, `M_sh = shellTaylorCost`.
`ball' := max ball 8`.

## The proof in one page (paper lines 936-1005)
Library inputs: `clipped_coefficient_uniform` (CU: list `S Z`, coefficient bounds for every class `J` and every `ell ∈ [N^{-6},1]`, event `GJ`), `shell_gradient_gram` (GG),
`shell_taylor`-parts (ST9 `shell_gradient_bound`, ST5 `shell_cost_bounds`, ST2 `shell_visit_and_primitive_bound`), `shell_ell_range` (SC2), `colour_lists_union` (VT7), `signed_colour_average_sources` (VT8a'),
`positive_colour_average` (VT8b), `shellVisit_symm`; open: VT1 `visit_row_list`, VT2 `gram_row_list`, VT5 `signed_colour_tail`, VT6 `positive_colour_tail`, VT10 `repeated_source_sum` (statement corrected 2026-12-24, accepted: `p` on the row cap, inputs `Cr, Kr`; section 0),
`signed_event_measurable`, `positive_event_measurable` (RestartTailSplit).
1. `S₀ := S Z ∩ S₁ ∩ S₂` (CU, VT1, VT2 for `ball'`).  No list depends on a colouring.
2. Colourings `κ : Fin N → Bool`, `I_κ = {κ = true}`, `J_κ = {κ = false}`; `c_κ i = (coefficient … Z I_κ i).1` (`i ∈ I_κ`), weight `w_κ i = 4 C₁ ‖coefficient … Z I_κ i‖/ell`.
3. Deterministic premises of VT5 and VT6 for every `κ` whose class event `GJ(I_κ)` holds and every list `S ⊆ S₀` (sections B, C, F): all four premises are `I:cap` (sup) and `D(Mτ³+τ⁴) ≪ pD²`, `Dτ³/ε ≪ pD` (variance and mean).
4. The bad events of VT5/VT6 for all `κ` and all lists `S` with `N-|S| ≤ budget` (budget = `C L^K p + Cdel L^Kdel p`): `colour_lists_union` (list family independent of `Z`), absorbed because the number of lists is `≤ (N+1)^{budget} = exp(O(L^{K+1} p))` and the tail is `exp(-p N^η)`.
   The events `(GJ(I_κ))ᶜ` get their own `colour_lists_union` with the single list `∅` (no union over lists is affordable: their probability is only `exp(-(a₀+1)p)`).
5. `signed_colour_average_sources` / `positive_colour_average` (factor 8, `ε = 2N^{-100}`, crude bound `N^5` resp. `N^{10}`) pass from colour sums to the sums over all `k ∉ {i,j}`.
6. The source `k = j`: VT10 on `S₀` (sums over `S ⊆ S₀` are smaller, all terms are nonnegative) together with the pointwise bounds `‖g‖ ≤ B (U/ell) I`, `M(w) ≤ B U w I`, and `M(a+b) ≤ M(2a)+M(2b)` (monotone).
7. VT9 (`deletion_robustness`) is NOT needed.
8. The last conjunct is `(U/ell)·(row of I) ≤ (U(1+m)/ell) C L^K ≤ C L^K (Mτ+τ²)`.

## Exponents (verified by exact rational arithmetic, `δ ∈ (0, 1/100]`, `N → ∞`; ratios to the right-hand sides)
`q/ε = D N^{-δ}`, `τR = D N^{-δ/12}`, `pD²Mτ = D N^{-47δ/24}`, `pD²τ² = D N^{-1/2+5δ/24}`  (so `I:cap ≤ 4 D N^{-δ/12}`);
`Mτ³ = pD N^{-11δ/8}`, `τ⁴ = pD N^{-1/2+19δ/24}`;  `τ³/ε = p N^{-3δ/8}`;  `Dτ² = pD N^{-1/2+11δ/24}`, `R = pD N^{-δ/8}`, `τD/R = pD N^{-1/6+13δ/24}`;  `Mτ = N^{1/6-11δ/6}`.
Premise gain `γ₀ = δ/24` (`L^K ≤ N^{δ/100}`), final gain `γ = min(γ₀, η₅, η₆, δ/12)/2`: it depends on `δ` and on `η₅, η₆` of VT5, VT6 (themselves functions of `δ, γ₀` only), NOT on `Cdel, Kdel`;
`Cdel, Kdel` enter only `N₀` (through the number of lists).  `B, C, K` do not depend on `Cdel, Kdel`: as in the statement.

## Map of the file
Section 0: dependencies (VT1, VT2, VT5, VT6, event measurability, VT10).  A: scale ratios, gains, `NumProfile` (all exponent arithmetic; `numeric_profile`).  B: facts on shell objects (gradient/visit bound, ball monotonicity, measurability, `costClamp`).
C: abstract premise estimates of VT5/VT6.  D: algebra of colour sums.  E: lists, union bound, `SampleGood` intersections.  F: events, `VTBase`, `VTProfile`, `vt11_events`.  G: deterministic conclusions (signed, positive, last).
H: one array and the final assembly.  Quantifier order of the final theorem: `B, Cb, Kb` (before `Cdel, Kdel`) -> `η₅, η₆` -> `γ := γf` -> `N₀`.  `η₅, η₆` depend on `(δ, δ/24)` only; `γf` on `η₅, η₆, δ` only.

## Statement issues found (details in the docstrings)
* VT10 `repeated_source_sum`: wrong placement of `p`, and output constants used in the hypothesis (corrected statement accepted and now in `RestartProofs.lean`; section 0 uses exactly that form).
* VT11 itself: no problem.  `hball : 0 < ball` is fine but needs `shell_ball_mono` (VB2), since all of ST2, ST5, ST9 need `ball ≥ 4` resp. `8`: the proof runs with `ball' = max ball 8` and the monotonicity of `I`, `M_sh` in `ball`.
-/

namespace RepulsiveChaos.VariationAssembly

open MeasureTheory Set
open Classical
open scoped ENNReal

/-! ## Definitions -/

/-- Class `I_κ = {i | κ i = true}` of the colouring `κ` (the marks of the first class). -/
def colourT {N : ℕ} (κ : Fin N → Bool) : Finset (Fin N) := Finset.univ.filter (fun i => κ i = true)

/-- Class `J_κ = {j | κ j = false}`. -/
def colourF {N : ℕ} (κ : Fin N → Bool) : Finset (Fin N) := Finset.univ.filter (fun j => κ j = false)

/-- The vector `c` of VT5 for the colouring `κ`: first component of the coefficient with sources in `I_κ`, zero outside `I_κ`
(so that it depends on `Z|_{I_κ}` only, as VT5 demands for all `i`). -/
noncomputable def classCoef {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (κ : Fin N → Bool) (Z : Config N) (i : Fin N) : Phase :=
  if κ i = true then (coefficient δ σ back ell bound f φ a b Z (colourT κ) i).1 else 0

/-- The weight of VT6 for the colouring `κ`: `K₀ ‖coefficient‖/ell` (flag included in the norm) for `i ∈ I_κ`, zero outside. -/
noncomputable def classWeight {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b K₀ : ℝ) (κ : Fin N → Bool) (Z : Config N) (i : Fin N) : ℝ :=
  if κ i = true then K₀*‖coefficient δ σ back ell bound f φ a b Z (colourT κ) i‖/ell else 0

/-- The clamped Taylor cost: monotone and nonnegative on all of `ℝ`, equal to `shellTaylorCost … w` for `w ≥ 0`. -/
noncomputable def costClamp (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (ball : ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) (s : ℝ) : ℝ :=
  shellTaylorCost δ N late sh ball φ t z z' (max s 0)

/-- The VT5 bad event for the colouring `κ` and the list `S` (`c` is the vector of the first class). -/
def sigEvent {N : ℕ} (δ γ η : ℝ) (μ : Measure Phase) (g : Phase → Phase → Phase →L[ℝ] ℝ)
    (c : Config N → Fin N → Phase) (κ : Fin N → Bool) (S : Finset (Fin N)) : Set (Config N) :=
  {Z | (∀ j ∈ colourF κ ∩ S, |∑ i ∈ colourT κ ∩ S, g (Z i) (Z j) (c Z i)| ≤ spacingD N*(N:ℝ)^(-γ)) ∧
    (∑ i ∈ colourT κ ∩ S, ‖c Z i‖^2*∑ i' ∈ colourT κ ∩ S, gradGram N μ g (Z i) (Z i')) ≤
      (N:ℝ)^((1/6-δ/8)-γ)*(spacingD N)^2 ∧
    spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤
      |∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, g (Z i) (Z j) (c Z i)|}

/-- The VT6 bad event for the colouring `κ` and the list `S` (`wt` is the weight of the first class). -/
def posEvent {N : ℕ} (δ γ η : ℝ) (μ : Measure Phase) (M' : Phase → Phase → ℝ → ℝ)
    (wt : Config N → Fin N → ℝ) (κ : Fin N → Bool) (S : Finset (Fin N)) : Set (Config N) :=
  {Z | (∀ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, M' (Z i) (Z j) (wt Z i) ≤ spacingD N*(N:ℝ)^(-γ)) ∧
    (∑ i ∈ colourT κ ∩ S, ∫ w, M' (Z i) w (wt Z i) ∂μ)*(N:ℝ) ≤ (N:ℝ)^((1/6-δ/8)-γ)*spacingD N ∧
    spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤ ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, M' (Z i) (Z j) (wt Z i)}

/-- Standing data of VT11 at fixed `(N, f, φ, a, b, back, late, sh)` (blueprint abbreviation). -/
structure VTSetting (δ σ T pad Cdata cdata Csh : ℝ) (tuning : StepTuning) (N : ℕ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (sh : RestartShell) : Prop where
  shell : ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh
  ha : a ∈ Icc 0 T
  hb : b ∈ Icc a T
  hlen : b-a ≤ stepLength tuning N


/-! ## Section 0. Dependencies (statements of the open lemmas which VT11 calls)

Verbatim from `RestartProofs.lean` / `RestartTailSplit.lean` (their writers prove them), EXCEPT VT10, restated in the corrected form.
All of them are for the library `ShellSetting`. -/

namespace Dep

/-- (VT1) `visit_row_list`, verbatim: rows of `I` on a retained list `S₀`, valid for `ball ≥ 4`, `a₀` is the confidence. -/
theorem visit_row_list (δ σ T pad Cdata cdata Csh a₀ ball : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀)
    (hCsh : 0 < Csh) (hball : 4 ≤ ball) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (b : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh →
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G,
        ∃ S₀ : Finset (Fin N), ((N-S₀.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
          ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), shellVisit δ N late sh.r ball φ b (Z i) (Z j)) ≤
            C*logScale N^K*(1+shellMass δ N late sh.r) := by
  sorry

/-- (VT2) `gram_row_list`, verbatim: Gram rows (diagonal included) on a retained list. -/
theorem gram_row_list (δ σ T pad Cdata cdata Csh a₀ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) (hCsh : 0 < Csh) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (b : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh →
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G,
        ∃ S₀ : Finset (Fin N), ((N-S₀.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
          ∀ i ∈ S₀, (∑ j ∈ S₀,
            gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) (Z i) (Z j)) ≤
            C*logScale N^K*(coreM δ N*(lagEnd δ N late)^3+(lagEnd δ N late)^4) := by
  sorry

/-- (VT5) `signed_colour_tail`, verbatim (RestartTailSplit). -/
theorem signed_colour_tail (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (g : Phase → Phase → Phase →L[ℝ] ℝ),
    Measurable (Function.uncurry g) → (∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M) →
    (∀ z, (∫ z', g z z' ∂μ) = 0) →
    ∀ (I J S : Finset (Fin N)), Disjoint I J → ∀ (c : Config N → Fin N → Phase),
    (∀ Z Z' i, (∀ k ∈ I, Z k = Z' k) → c Z i = c Z' i) → Measurable (fun p : Config N × Fin N => c p.1 p.2) →
      (Measure.pi (fun _ : Fin N => μ))
        {Z | (∀ j ∈ J ∩ S, |∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)| ≤ spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ I ∩ S, ‖c Z i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Z i) (Z i')) ≤
            (N:ℝ)^((1/6-δ/8)-γ)*(spacingD N)^2 ∧
          spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤
            |∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)|} ≤
        ENNReal.ofReal (Real.exp (-a*(N:ℝ)^((1/6-δ/8)+η))) := by
  sorry

/-- (VT6) `positive_colour_tail`, verbatim (RestartTailSplit, corrected version). -/
theorem positive_colour_tail (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (M' : Phase → Phase → ℝ → ℝ),
    Measurable (fun q : Phase × Phase × ℝ => M' q.1 q.2.1 q.2.2) → (∀ z z' s, 0 ≤ M' z z' s) →
    (∀ z s, Integrable (fun w => M' z w s) μ) →
    ∀ (I J S : Finset (Fin N)), Disjoint I J → ∀ (wt : Config N → Fin N → ℝ),
    (∀ Z Z' i, (∀ k ∈ I, Z k = Z' k) → wt Z i = wt Z' i) → Measurable (fun p : Config N × Fin N => wt p.1 p.2) →
      (Measure.pi (fun _ : Fin N => μ))
        {Z | (∀ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i) ≤ spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ I ∩ S, ∫ w, M' (Z i) w (wt Z i) ∂μ)*(N:ℝ) ≤ (N:ℝ)^((1/6-δ/8)-γ)*spacingD N ∧
          spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤ ∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i)} ≤
        ENNReal.ofReal (Real.exp (-a*(N:ℝ)^((1/6-δ/8)+η))) := by
  sorry

/-- (VT5-3) `signed_event_measurable`, verbatim (RestartTailSplit); needed to apply `colour_lists_union`. -/
theorem signed_event_measurable {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (g : Phase → Phase → Phase →L[ℝ] ℝ)
    (hg : Measurable (Function.uncurry g)) (hgb : ∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M)
    (I J S : Finset (Fin N)) (c : Config N → Fin N → Phase) (hc : Measurable (fun p : Config N × Fin N => c p.1 p.2)) (b1 b2 b3 : ℝ) :
    MeasurableSet {Z : Config N | (∀ j ∈ J ∩ S, |∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)| ≤ b1) ∧
      (∑ i ∈ I ∩ S, ‖c Z i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Z i) (Z i')) ≤ b2 ∧
      b3 ≤ |∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)|} := by
  sorry

/-- (VT6-1) `positive_event_measurable`, verbatim (RestartTailSplit). -/
theorem positive_event_measurable {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (M' : Phase → Phase → ℝ → ℝ)
    (hM : Measurable (fun q : Phase × Phase × ℝ => M' q.1 q.2.1 q.2.2))
    (I J S : Finset (Fin N)) (wt : Config N → Fin N → ℝ) (hwt : Measurable (fun p : Config N × Fin N => wt p.1 p.2)) (b1 b2 b3 : ℝ) :
    MeasurableSet {Z : Config N | (∀ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i) ≤ b1) ∧
      (∑ i ∈ I ∩ S, ∫ w, M' (Z i) w (wt Z i) ∂μ)*(N:ℝ) ≤ b2 ∧
      b3 ≤ ∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i)} := by
  sorry

/-- (VT10) `repeated_source_sum`, verbatim from `RestartProofs.lean` after the correction of 2026-12-24 (inputs `Cr, Kr`, factor `p` on the row cap).
`b-a ≤ spacingD N` follows from `b-a ≤ stepLength tuning N` (`c₀, c₁ ≤ 1`). -/
theorem repeated_source_sum (δ σ T pad Cdata cdata Csh a₀ ball B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀)
    (hCsh : 0 < Csh) (hball : 4 ≤ ball) (hB : 0 < B) (Cr : ℝ) (Kr : ℕ) (hCr : 0 < Cr) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (b : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh →
      ∀ a : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ spacingD N → ∀ back : Bool,
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G,
        ∀ S₀ : Finset (Fin N),
          (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), shellVisit δ N late sh.r ball φ b (Z i) (Z j)) ≤
            Cr*logScale N^Kr*(1+shellMass δ N late sh.r)) →
          (∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i),
            (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*
              ‖clipImpulse (shellEll δ N late sh.r) (B*(spacingD N)^2)
                (impulseAtEnd δ σ N back f φ a b (Z i) (Z j))‖) ≤
            C*logScale N^K*((spacingD N*(lagEnd δ N late)^2+radiusR δ N+
              avgTau δ N*spacingD N/radiusR δ N)+
              likelihoodScale δ N*(shellU δ N sh.r/shellEll δ N late sh.r*(1+shellMass δ N late sh.r)*(shellEll δ N late sh.r+B*(spacingD N)^2))) := by
  sorry

end Dep


/-! ## Section A. Exponent arithmetic for the shell scales

All of it is pure real arithmetic; `N₀` depends on `δ` only. -/

section SectionA

/-- (VA1) The three shell ratios of the paper (eq. `I:cap`, the variance bound and the mean bound), as inequalities between explicit scales, for ALL valid radii, early and late
(`σ' = lagEnd ∈ {R, τ}`, `σ' ≤ τ`, `r ≤ R`, `ε ≤ max(r,ε)`).  With `qN = 1`, `a = max(r,ε)`, `ell = r/σ'`, `m = Nσ'r²`:
`U ≤ q/ε` (`U = q r/a²`, `r/a² ≤ 1/ε`); `U m = σ' r³/a² ≤ σ' r ≤ τR`; `U p D²/ell = q p D² σ'/a² ≤ p D² M τ`; `U m p D²/ell = σ'² r² p D²/a² ≤ p D² τ²`: first inequality (sum of the four, constant `1`).
Second: `U/ell = qσ'/a² ≤ Mσ'`, `U m/ell = σ'² r²/a² ≤ σ'²`.  Third: `U m/ell² = σ'³ r/a² ≤ σ'³/ε ≤ τ³/ε`.  Needs `shell_scale_facts` (`lagEnd ≤ τ`, `R ≤ τ`, `ε ≤ R`) and `0 < r ≤ R`. [~60 lines] -/
theorem shell_scale_ratios (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (late : Bool) (r : ℝ), 0 < r → r ≤ radiusR δ N →
      0 ≤ shellU δ N r ∧ 0 < shellEll δ N late r ∧
      shellU δ N r*(1+shellMass δ N late r)*(1+likelihoodScale δ N*(spacingD N)^2/shellEll δ N late r) ≤
        charge N/coreRadius δ N+avgTau δ N*radiusR δ N+
          likelihoodScale δ N*(spacingD N)^2*(coreM δ N*avgTau δ N+(avgTau δ N)^2) ∧
      shellU δ N r*(1+shellMass δ N late r)/shellEll δ N late r ≤ coreM δ N*avgTau δ N+(avgTau δ N)^2 ∧
      shellU δ N r*shellMass δ N late r/(shellEll δ N late r)^2 ≤ (avgTau δ N)^3/coreRadius δ N := by
  sorry

/-- (VA2) The power gains (`x₀ = δ/12`), `N ≥ N₀(δ)`; each line is `N^a ≤ N^b` after `Real.rpow_add`/`rpow_natCast`, ratios (exponent of `lhs/rhs` for `δ ∈ (0,1/100]`):
(1) `q/ε = D N^{-δ}`, `τR = D N^{-δ/12}`, `pD²Mτ = D N^{-47δ/24}`, `pD²τ² = D N^{-1/2+5δ/24}`  (sum `≤ 4 D N^{-δ/12}`);
(2) `Mτ³ = pD N^{-11δ/8}`, `τ⁴ = pD N^{-1/2+19δ/24}`;  (3) `τ³/ε = p N^{-3δ/8}`;
(4) `Dτ² = pD N^{-1/2+11δ/24}`, `R = pD N^{-δ/8}`, `τD/R = pD N^{-1/6+13δ/24}`;  (5) `Mτ = N^{1/6-11δ/6} ≤ N/2`, `τ² ≤ 1`.  Also `1 ≤ p`. [~70 lines] -/
theorem scale_gains (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      1 ≤ likelihoodScale δ N ∧
      charge N/coreRadius δ N+avgTau δ N*radiusR δ N+
          likelihoodScale δ N*(spacingD N)^2*(coreM δ N*avgTau δ N+(avgTau δ N)^2) ≤
        4*spacingD N*(N:ℝ)^(-δ/12) ∧
      coreM δ N*(avgTau δ N)^3+(avgTau δ N)^4 ≤ 2*likelihoodScale δ N*spacingD N*(N:ℝ)^(-δ/12) ∧
      (avgTau δ N)^3/coreRadius δ N ≤ likelihoodScale δ N*(N:ℝ)^(-δ/12) ∧
      spacingD N*(avgTau δ N)^2+radiusR δ N+avgTau δ N*spacingD N/radiusR δ N ≤
        3*likelihoodScale δ N*spacingD N*(N:ℝ)^(-δ/12) ∧
      coreM δ N*avgTau δ N+(avgTau δ N)^2 ≤ N := by
  sorry

/-- (VA3) The numeric profile: everything the deterministic part of VT11 needs, with `Λ := Cb L^Kb` standing for the log-power constants of the retained lists.
`Bg` = constant of ST9 (`‖g‖ ≤ Bg (U/ell) I`), `Bm` = constant of ST5 (`M ≤ Bm U w I`, `∫ M ≤ Bm U w² m/N`), `Cgg` = sup constant of GG (`‖g‖ ≤ Cgg U/ell`), `BI` = bound `I ≤ BI` (ST2),
`B` = clip constant of CU (`bound = B D²`), `C₁` the constant of the statement, `γ₀ = δ/24`, `γf` the final gain, `η₅, η₆` those of VT5, VT6.  `ell, U, m, σ'` are those of a valid shell (`σ' = lagEnd`). -/
def NumProfile (δ : ℝ) (N : ℕ) (U ell m σ' Bg Bm Cgg BI B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ : ℝ) : Prop :=
  let L := logScale N
  let p := likelihoodScale δ N
  let D := spacingD N
  let Λ := Cb*L^Kb
  -- premise 1 of VT5 and VT6 (sup), `I:cap`
  Bg*(U/ell)*(Λ*(ell+p*D^2))*(Λ*(1+m)) ≤ D*(N:ℝ)^(-γ₀) ∧
  Bm*U*(4*C₁*(Λ*(ell+p*D^2))/ell)*(Λ*(1+m)) ≤ D*(N:ℝ)^(-γ₀) ∧
  -- premise 2 of VT5 (variance) and of VT6 (mean)
  (Λ*D)*(Λ*(coreM δ N*σ'^3+σ'^4)) ≤ (N:ℝ)^((1/6-δ/8)-γ₀)*D^2 ∧
  Bm*U*m*(4*C₁/ell)^2*(Λ*D) ≤ (N:ℝ)^((1/6-δ/8)-γ₀)*D ∧
  -- the repeated source (VT10 bound times the pointwise constants)
  (Bg+2*C₁*Bm)*(Λ*((spacingD N*σ'^2+radiusR δ N+avgTau δ N*spacingD N/radiusR δ N)+
      p*(U/ell*(1+m)*(ell+B*D^2)))) ≤ p*D*(N:ℝ)^(-δ/24) ∧
  -- crude bounds of the exceptional colourings
  (N:ℝ)^3*(Cgg*(U/ell))*(ell+2*(B*D^2)) ≤ (N:ℝ)^5 ∧
  (N:ℝ)^2*(Bm*U*(4*C₁*((N:ℝ)*(ell+2*(B*D^2)))/ell)*BI) ≤ (N:ℝ)^10 ∧
  -- the final gain
  8*(p*D*(N:ℝ)^(-η₅))+8*(2*(N:ℝ)^(-100:ℤ)*(N:ℝ)^5)+p*D*(N:ℝ)^(-δ/24) ≤ p*D*(N:ℝ)^(-γf) ∧
  8*(p*D*(N:ℝ)^(-η₆))+8*(2*(N:ℝ)^(-100:ℤ)*(N:ℝ)^10)+p*D*(N:ℝ)^(-δ/24) ≤ p*D*(N:ℝ)^(-γf)

/-- (VA4) The numeric profile holds for all large `N` and all valid radii.  `γf := min(η₅, η₆, δ/24)/2` does not depend on `Cb, Kb, Bg, …`.
Proof: VA1 (shell ratios), VA2 (gains), `polylog_le_rpow` for `Λ ≤ N^{δ/200}` (`Λ^2` in the first four lines: `N^{δ/100}`), `shell_ell_range` (`N^{-6} ≤ ell ≤ 1`), `U ≤ q/ε ≤ 1`, `U/ell ≤ Mτ+τ² ≤ N`,
`σ'^k ≤ τ^k`; the last two lines: `N^{-η+γf} ≤ N^{-η/2}`, `16 N^{-95}`, `p D ≥ N^{-1/2}`.  [~80 lines; split per conjunct if needed] -/
theorem numeric_profile (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (Bg Bm Cgg BI B C₁ Cb : ℝ) (hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm) (hCgg : 0 ≤ Cgg) (hBI : 0 ≤ BI) (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁)
    (hCb : 0 ≤ Cb) (Kb : ℕ) (η₅ η₆ : ℝ) (hη₅ : 0 < η₅) (hη₆ : 0 < η₆) :
    ∃ γf : ℝ, 0 < γf ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (late : Bool) (r : ℝ), 0 < r → r ≤ radiusR δ N → (N:ℝ)^(-5:ℝ) ≤ r →
      NumProfile δ N (shellU δ N r) (shellEll δ N late r) (shellMass δ N late r) (lagEnd δ N late)
        Bg Bm Cgg BI B C₁ Cb Kb (δ/24) γf η₅ η₆ := by
  sorry

end SectionA


/-! ## Section B. Facts on the shell objects (library-facing)

Here `ball' = max ball 8`.  All lemmas are for the library `ShellSetting` (so `N₀` may depend on `pad`: `outer_avgTau_eventually`). -/

section SectionB

/-- (VB1) The operator norm of the shell gradient is bounded by the visit weight: `‖g z z'‖ ≤ Bg (U/ell) I z z'` for `ball ≥ 8`.
From `shell_gradient_bound` (ST9, `|g z z' e| ≤ B U (‖e‖/ell) I`) by `ContinuousLinearMap.opNorm_le_bound`; the right side is `≥ 0` (`U ≥ 0`, `ell > 0`, `I ≥ 0` by `shell_visit_and_primitive_bound`). [~25 lines] -/
theorem gradient_visit_bound (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' : Phase, ‖shellGradient δ N late sh f φ t z z'‖ ≤
        B*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' := by
  sorry

/-- (VB2) Monotonicity in `ball` of the visit weight and of the Taylor cost, for `0 < ball ≤ ball'`: `shellVisit … ball ≤ shellVisit … ball'`, and for `w ≥ 0`
`shellTaylorCost … ball … w ≤ shellTaylorCost … ball' … w`.  This is what lets VT11 (stated for every `ball > 0`) run with `ball' = max ball 8`.
Route: the lag integrands are the clamped functions `visitG`, `annG` on the lag window (`visitG_on_lag`, `annG_on_lag`), bounded and measurable in `u` (`visitG_measurable`), so `integral_mono`;
pointwise the indicators are monotone in `ball` (`‖rel‖ ≤ ball r`, `|‖rel‖-r| ≤ ball r w ∧ ‖rel‖ ≤ ball r`) and the integrand `ell + min 1 (r + ‖Δv‖) ≥ 0`;
`shellTaylorCost = U w (min w 1 · I + A (min w 1))`, `U ≥ 0`, `w ≥ 0`, `min w 1 ≥ 0`.  Uses `0 < r`, `0 ≤ ell ≤ 1` (`shell_ell_range`) and the window facts of `shell_annulus_mono`. [~70 lines] -/
theorem shell_ball_mono (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball ball' : ℝ) (h0 : 0 < ball) (hle : ball ≤ ball') :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' : Phase,
        shellVisit δ N late sh.r ball φ t z z' ≤ shellVisit δ N late sh.r ball' φ t z z' ∧
        ∀ w : ℝ, 0 ≤ w → shellTaylorCost δ N late sh ball φ t z z' w ≤
          shellTaylorCost δ N late sh ball' φ t z z' w := by
  sorry

/-- (VB3) Joint measurability of the visit weight in the two marks (needed by VT1 (`omit_rows` wants `Measurable (uncurry U)`) and by VT6).
`shellVisit = const + r⁻¹ ∫_{Icc} (clamped integrand)(u, z, z')`; the clamped integrand `visitG φ 0 (T+pad/2) t ball r ell z u z'` is a measurable (even continuous off one indicator of a closed set)
function of `(z, u, z')` since `clampFlow_continuous` gives joint continuity of `(u, z) ↦ φ (clamp (t+u)) t z`; then `StronglyMeasurable.integral_prod_right` / `Measurable.lintegral_prod_right'`-type for the real integral. [~60 lines] -/
theorem shell_visit_measurable (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) (ball : ℝ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      Measurable (fun p : Phase × Phase => shellVisit δ N late sh.r ball φ t p.1 p.2) := by
  sorry

/-- (VB4) Joint measurability of the annulus term in `(z, z', w)` (same proof as VB3 with `annG`; the dependence on `w` is through the indicator `|‖rel‖ - r| ≤ ball r w`, a measurable set in `(u,z,z',w)`);
`crossesCore = false` gives the constant `0`.  [~60 lines] -/
theorem shell_annulus_measurable (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) (ball : ℝ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      Measurable (fun q : Phase × Phase × ℝ => shellAnnulus δ N late sh ball φ t q.1 q.2.1 q.2.2) := by
  sorry

/-- (VB5) Joint measurability of the clamped cost `costClamp` in `(z, z', s)`: composition of VB3, VB4 with the measurable maps `s ↦ max s 0`, `min · 1`, products and sums
(`shellTaylorCost = U w (min w 1 · I + A (min w 1))`).  Needed for `positive_colour_tail`. [~30 lines from VB3, VB4] -/
theorem costClamp_measurable (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) (ball : ℝ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      Measurable (fun q : Phase × Phase × ℝ => costClamp δ N late sh ball φ t q.1 q.2.1 q.2.2) := by
  sorry

/-- (VB6) Facts on `costClamp` for `ball ≥ 4`: nonnegative for ALL `s` (for `s < 0` the clamp gives `s = 0`; `shellTaylorCost … 0 = 0`), monotone on `ℝ`
(`shell_cost_mono_lower` + `shell_annulus_mono`, `max` is monotone), `≤ Bm U s I` for `s ≥ 0` and slices integrable with `∫ ≤ Bm U s² m/N` (`shell_cost_bounds`, ST5).
`N₀` depends on `pad` (window `avgTau ≤ pad/2`, `outer_avgTau_eventually`).  [~60 lines] -/
theorem costClamp_facts (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 4 ≤ ball) :
    ∃ Bm : ℝ, 0 < Bm ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      (∀ z z' : Phase, Monotone (costClamp δ N late sh ball φ t z z') ∧ ∀ s, 0 ≤ costClamp δ N late sh ball φ t z z' s) ∧
      (∀ z z' (s : ℝ), 0 ≤ s → costClamp δ N late sh ball φ t z z' s ≤
        Bm*shellU δ N sh.r*s*shellVisit δ N late sh.r ball φ t z z') ∧
      (∀ (z : Phase) (s : ℝ), Integrable (fun z' => costClamp δ N late sh ball φ t z z' s) (markLaw f t)) ∧
      (∀ (z : Phase) (s : ℝ), 0 ≤ s → (∫ z', costClamp δ N late sh ball φ t z z' s ∂markLaw f t) ≤
        Bm*shellU δ N sh.r*s^2*shellMass δ N late sh.r/N) := by
  sorry

/-- (VB7) Measurability of the two-mark impulse `(z, z') ↦ impulseAtEnd δ σ N back f φ a b z z'` for `a ≤ b` in `[0,T]` (the library never needs it, VT5/VT6 events do).
Route: the integrand `u ↦ (((finish-u)/D) • v(u), v(u))`, `v(u) = q coreForce(φ u b z .1 - φ u b z' .1) - (N-1)⁻¹ E f u (φ u b z).1`, is jointly continuous in `(u, z, z')` on `Icc a b ×ˢ univ`
(joint continuity of `φ` on the padded window, continuity of `coreForce ε σ` (`σ ∈ (0,1)`: `ε^{-3}(|x|/ε)^{-σ} x → 0`), continuity of `E f` (`RepulsiveData`)); use the clamp `max a (min b u)` to get a globally measurable
integrand and `StronglyMeasurable.integral_prod_right`; the integral `∫ u in start..finish` is `±∫ over Ioc`.  [~60 lines] -/
theorem impulse_measurable (δ σ T pad Cdata cdata : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (N : ℕ) (hN : 2 ≤ N)
    (f : ℝ → Phase → ℝ) (hf : RepulsiveData T pad Cdata cdata f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : TransportsReference T pad f φ) (a b : ℝ)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc a T) (back : Bool) :
    Measurable (fun p : Phase × Phase => impulseAtEnd δ σ N back f φ a b p.1 p.2) := by
  sorry

/-- (VB8) Measurability of the coefficient and of the VT5/VT6 vectors in `(Z, i)`, from VB7: `Fin N` is a finite discrete space (`measurable_from_prod_countable`), `coefficient` is a finite sum of
`clipImpulse ell bound (impulseAtEnd (Z i) (Z k))` (measurable: `clipImpulse` is an `ite` on a measurable set), the norm is measurable.  Conclusions: for every `J`, `κ`, `K₀`:
the maps `(Z,i) ↦ coefficient … Z J i`, `classCoef … κ Z i`, `classWeight … K₀ κ Z i` are measurable. [~50 lines] -/
theorem coefficient_measurable {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ)
    (himp : Measurable (fun p : Phase × Phase => impulseAtEnd δ σ N back f φ a b p.1 p.2)) :
    (∀ J : Finset (Fin N), Measurable (fun p : Config N × Fin N => coefficient δ σ back ell bound f φ a b p.1 J p.2)) ∧
    (∀ κ : Fin N → Bool, Measurable (fun p : Config N × Fin N => classCoef δ σ back ell bound f φ a b κ p.1 p.2)) ∧
    (∀ (K₀ : ℝ) (κ : Fin N → Bool), Measurable (fun p : Config N × Fin N => classWeight δ σ back ell bound f φ a b K₀ κ p.1 p.2)) := by
  sorry

/-- (VB9) `stepLength tuning N ≤ spacingD N` for a valid tuning (`c₀, c₁ ≤ 1`): VT10 and `repeated_source_mass` ask `b - a ≤ spacingD N`. [~8 lines] -/
theorem stepLength_le_spacingD (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1 ≤ N) :
    stepLength tuning N ≤ spacingD N := by
  sorry

/-- (VB10) The clipped impulse is at most `ell + 2 bound` in norm (`‖A‖ ≤ ell + 2 bound` or `‖(0,ell)‖ = ell`); with `clip_norm_le` (`≤ ‖A‖`) both bounds are available. [~10 lines] -/
theorem clip_norm_le_cap (ell bound : ℝ) (hell : 0 ≤ ell) (hb : 0 ≤ bound) (A : Phase) :
    ‖clipImpulse ell bound A‖ ≤ ell+2*bound := by
  sorry

end SectionB


/-! ## Section C. Abstract deterministic premises of VT5 / VT6

Pure estimates on finite sums; no library objects.  `S ⊆ S₀`, the class is an arbitrary finset `Ic` (colour class `I_κ`), the target index `j` lies in `S` but not in `Ic`. -/

section SectionC

/-- (VC1) Sup premise of VT5 (column sum): if `‖g z z'‖ ≤ Bg I z z'` with `I` symmetric, nonnegative, `‖c i‖ ≤ Cm` on `S₀` and the rows of `I` on `S₀` are `≤ Rw`, then for `j ∈ S ⊆ S₀`, `j ∉ Ic`:
`|∑_{i ∈ Ic ∩ S} g (Z i) (Z j) (c i)| ≤ Bg Cm Rw`.  Route: `ContinuousLinearMap.le_opNorm`, `Finset.abs_sum_le_sum_abs`, symmetry of `I`, `Finset.sum_le_sum_of_subset_of_nonneg`
(`Ic ∩ S ⊆ S₀.filter (· ≠ j)` because `j ∉ Ic`). [~25 lines] -/
theorem signed_sup_bound {N : ℕ} (g : Phase → Phase → Phase →L[ℝ] ℝ) (I : Phase → Phase → ℝ) (Z : Config N)
    (Bg Rw Cm : ℝ) (hBg : 0 ≤ Bg) (hCm : 0 ≤ Cm) (hsym : ∀ z z', I z z' = I z' z) (hI0 : ∀ z z', 0 ≤ I z z')
    (hg : ∀ z z', ‖g z z'‖ ≤ Bg*I z z') (S₀ S Ic : Finset (Fin N)) (hS : S ⊆ S₀)
    (c : Fin N → Phase) (hc : ∀ i ∈ S₀, ‖c i‖ ≤ Cm)
    (hrows : ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j)) ≤ Rw)
    (j : Fin N) (hj : j ∈ S) (hjI : j ∉ Ic) :
    |∑ i ∈ Ic ∩ S, g (Z i) (Z j) (c i)| ≤ Bg*Cm*Rw := by
  sorry

/-- (VC2) Variance premise of VT5: `∑_{i ∈ Ic ∩ S} ‖c i‖² ∑_{i' ∈ Ic ∩ S} gradGram … (Z i) (Z i') ≤ Qs Gr` if `∑_{S₀} ‖c i‖² ≤ Qs` and the Gram rows on `S₀` (diagonal included) are `≤ Gr`.
`gradGram ≥ 0` (`N ≥ 0`, integral of a nonnegative function: `integral_nonneg`). [~25 lines] -/
theorem gram_variance_bound {N : ℕ} (μ : Measure Phase) (g : Phase → Phase → Phase →L[ℝ] ℝ) (Z : Config N)
    (S₀ S Ic : Finset (Fin N)) (hS : S ⊆ S₀) (c : Fin N → Phase) (Qs Gr : ℝ)
    (hQ : (∑ i ∈ S₀, ‖c i‖^2) ≤ Qs) (hGr : 0 ≤ Gr)
    (hG : ∀ i ∈ S₀, (∑ i' ∈ S₀, gradGram N μ g (Z i) (Z i')) ≤ Gr) :
    (∑ i ∈ Ic ∩ S, ‖c i‖^2*∑ i' ∈ Ic ∩ S, gradGram N μ g (Z i) (Z i')) ≤ Qs*Gr := by
  sorry

/-- (VC3) Sup premise of VT6: `M' z z' s ≤ Bl s I z z'` for `s ≥ 0` (here `Bl = Bm U`), weights `0 ≤ wt i ≤ Wm`, same `I`: `∑_{i ∈ Ic ∩ S} M' (Z i) (Z j) (wt i) ≤ Bl Wm Rw`.  [~25 lines] -/
theorem pos_sup_bound {N : ℕ} (M' : Phase → Phase → ℝ → ℝ) (I : Phase → Phase → ℝ) (Z : Config N)
    (Bl Rw Wm : ℝ) (hBl : 0 ≤ Bl) (hWm : 0 ≤ Wm) (hsym : ∀ z z', I z z' = I z' z) (hI0 : ∀ z z', 0 ≤ I z z')
    (hM : ∀ z z' (s : ℝ), 0 ≤ s → M' z z' s ≤ Bl*s*I z z') (hM0 : ∀ z z' s, 0 ≤ M' z z' s)
    (S₀ S Ic : Finset (Fin N)) (hS : S ⊆ S₀) (wt : Fin N → ℝ) (hwt0 : ∀ i, 0 ≤ wt i) (hwt : ∀ i ∈ S₀, wt i ≤ Wm)
    (hrows : ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j)) ≤ Rw)
    (j : Fin N) (hj : j ∈ S) (hjI : j ∉ Ic) :
    ∑ i ∈ Ic ∩ S, M' (Z i) (Z j) (wt i) ≤ Bl*Wm*Rw := by
  sorry

/-- (VC4) Mean premise of VT6: if `∫ M' z w s dμ(w) ≤ Bl s² m/N` for `s ≥ 0`, `M' ≥ 0`, weights `wt i = K₀ ‖c i‖/ell` (here `‖c i‖` stands for `x i ≥ 0`), `∑_{S₀} x i² ≤ Qs`, then
`(∑_{i ∈ Ic ∩ S} ∫ M' (Z i) w (wt i) dμ) · N ≤ Bl m (K₀/ell)² Qs`.  `N > 0`, `Finset.sum_le_sum_of_subset_of_nonneg`. [~20 lines] -/
theorem pos_mean_bound {N : ℕ} (hN : 0 < N) (μ : Measure Phase) (M' : Phase → Phase → ℝ → ℝ) (Z : Config N)
    (Bl m K₀ ell Qs : ℝ) (hBl : 0 ≤ Bl) (hm : 0 ≤ m) (hell : 0 < ell)
    (hM : ∀ z (s : ℝ), 0 ≤ s → (∫ w, M' z w s ∂μ) ≤ Bl*s^2*m/N) (hM0 : ∀ z z' s, 0 ≤ M' z z' s)
    (S₀ S Ic : Finset (Fin N)) (hS : S ⊆ S₀) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) (hK₀ : 0 ≤ K₀)
    (hQ : (∑ i ∈ S₀, (x i)^2) ≤ Qs) :
    (∑ i ∈ Ic ∩ S, ∫ w, M' (Z i) w (K₀*x i/ell) ∂μ)*(N:ℝ) ≤ Bl*m*(K₀/ell)^2*Qs := by
  sorry

end SectionC

/-! ## Section D. Algebra of colour sums (pure, no probability)

`Cv i k : Phase × ℝ` is the flagged clipped impulse `clipImpulse ell bound (impulseAtEnd (Z i) (Z k))`, `G i j = g (Z i) (Z j)`. -/

section SectionD

/-- (VD1) The colour sum of `signed_colour_average_sources` for the colouring `κ` and the list `S` is the VT5 sum: `i ∈ I_κ ∩ S`, `j ∈ J_κ ∩ S`, sources `k ∈ I_κ`, `k ≠ i`
(the source `k = j` is excluded automatically since `κ j = false`).  `map_sum`, `Finset.sum_filter`, `Finset.sum_comm`. [~40 lines] -/
theorem signed_colour_sum_eq {N : ℕ} (S : Finset (Fin N)) (G : Fin N → Fin N → Phase →L[ℝ] ℝ)
    (Cv : Fin N → Fin N → Phase × ℝ) (κ : Fin N → Bool) :
    ∑ i, ∑ j, ∑ k, (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then
        (if i ∈ S ∧ j ∈ S then G i j (Cv i k).1 else 0) else 0) =
      ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
        G i j (∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1) := by
  sorry

/-- (VD1') `(coefficient … Z J i).1 = ∑_{k ∈ J.filter (· ≠ i)} (clipImpulse … (impulseAtEnd (Z i) (Z k))).1` (unfold, `Prod.fst_sum`); hence `classCoef … κ Z i = ∑_{k ∈ I_κ.filter (· ≠ i)} (Cv i k).1` for `i ∈ I_κ`.  [~10 lines] -/
theorem classCoef_eq {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (κ : Fin N → Bool) (Z : Config N) (i : Fin N) (hi : κ i = true) :
    classCoef δ σ back ell bound f φ a b κ Z i =
      ∑ k ∈ (colourT κ).filter (fun k => k ≠ i),
        (clipImpulse ell bound (impulseAtEnd δ σ N back f φ a b (Z i) (Z k))).1 := by
  sorry

/-- (VD2) Splitting off the source `k = j` of the full coefficient (`J = univ`, so `∑_{k ≠ i}`): for `i ≠ j` the sum over `k ≠ i` is the sum over `k ∉ {i,j}` plus the term `k = j`.
`LHS = (triple sum with `i ≠ j ∧ k ≠ i ∧ k ≠ j`, the shape of `signed_colour_average_sources`) + ∑_{i ∈ S, j ∈ S, i ≠ j} G i j (Cv i j).1`. [~45 lines] -/
theorem signed_full_split {N : ℕ} (S : Finset (Fin N)) (G : Fin N → Fin N → Phase →L[ℝ] ℝ)
    (Cv : Fin N → Fin N → Phase × ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), G i j (∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k).1 =
      (∑ i, ∑ j, ∑ k, (if i ≠ j ∧ k ≠ i ∧ k ≠ j then (if i ∈ S ∧ j ∈ S then G i j (Cv i k).1 else 0) else 0)) +
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), G i j (Cv i j).1 := by
  sorry

/-- (VD3) The positive colour sum of `positive_colour_average` for the cost `Mc i j x = if i ∈ S ∧ j ∈ S then M₀ i j (K₂ x) else 0`
(`K₂ = 2 C₁/ell`; then `Mc i j (2‖cI‖) = M₀ i j (4 C₁‖cI‖/ell)`, the weight `classWeight … (4*C₁)`) is the VT6 sum.  Same manipulation as VD1. [~30 lines] -/
theorem positive_colour_sum_eq {N : ℕ} (S : Finset (Fin N)) (M₀ : Fin N → Fin N → ℝ → ℝ) (K₂ : ℝ)
    (Cv : Fin N → Fin N → Phase × ℝ) (κ : Fin N → Bool) :
    ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
        (fun i j x => if i ∈ S ∧ j ∈ S then M₀ i j (K₂*x) else 0) i j
          (2*‖∑ k, (if κ k = true ∧ k ≠ i then Cv i k else 0)‖) else 0) =
      ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
        M₀ i j (K₂*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖)) := by
  sorry

/-- (VD4) `M(a+b) ≤ M(2a) + M(2b)` and the split of the source `k = j` in the positive sum: for `M₀ i j` monotone and nonnegative,
`∑_{i ∈ S, j ∈ S, i ≠ j} M₀ i j (K₁ ‖∑_{k ≠ i} Cv i k‖) ≤ ∑_{i ≠ j} [i,j ∈ S] M₀ i j (2 K₁ ‖∑_{k ≠ i, k ≠ j} Cv i k‖) + ∑_{i ∈ S, j ∈ S, i ≠ j} M₀ i j (2 K₁ ‖Cv i j‖)`, `K₁ ≥ 0`.
Pointwise: `‖∑_{k ≠ i}‖ ≤ ‖∑_{k ∉ {i,j}}‖ + ‖Cv i j‖` (`norm_add_le`), `x + y ≤ 2 max(x,y)`, monotone, `M₀ ≥ 0`.  The shape on the right matches `positive_colour_average` with `Mc i j x = [i,j ∈ S] M₀ i j ((2K₁) x)`
(argument `‖∑_{k ≠ i ∧ k ≠ j}‖`).  [~45 lines] -/
theorem positive_full_split {N : ℕ} (S : Finset (Fin N)) (M₀ : Fin N → Fin N → ℝ → ℝ)
    (hmono : ∀ i j, Monotone (M₀ i j)) (hnn : ∀ i j x, 0 ≤ M₀ i j x) (K₁ : ℝ) (hK₁ : 0 ≤ K₁)
    (Cv : Fin N → Fin N → Phase × ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), M₀ i j (K₁*‖∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k‖) ≤
      (∑ i, ∑ j, (if i ≠ j then (fun i j x => if i ∈ S ∧ j ∈ S then M₀ i j ((2*K₁)*x) else 0) i j
        ‖∑ k, (if k ≠ i ∧ k ≠ j then Cv i k else 0)‖ else 0)) +
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), M₀ i j ((2*K₁)*‖Cv i j‖) := by
  sorry

/-- (VD5) Crude bound of a signed colour sum: `|∑_{j ∈ J∩S} ∑_{i ∈ I∩S} G i j (∑_{k ∈ I, k ≠ i} (Cv i k).1)| ≤ N³ Cg Cc` if `‖G i j‖ ≤ Cg` and `‖(Cv i k).1‖ ≤ Cc`. [~20 lines] -/
theorem signed_sum_crude {N : ℕ} (S : Finset (Fin N)) (G : Fin N → Fin N → Phase →L[ℝ] ℝ)
    (Cv : Fin N → Fin N → Phase × ℝ) (κ : Fin N → Bool) (Cg Cc : ℝ) (hCg : 0 ≤ Cg) (hCc : 0 ≤ Cc)
    (hG : ∀ i j, ‖G i j‖ ≤ Cg) (hC : ∀ i k, ‖(Cv i k).1‖ ≤ Cc) :
    |∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
        G i j (∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1)| ≤ (N:ℝ)^3*Cg*Cc := by
  sorry

/-- (VD6) Crude bound of a positive colour sum: if each term `M₀ i j x_i ≤ Y` (`Y ≥ 0`) then `∑_{j ∈ J∩S} ∑_{i ∈ I∩S} ≤ N² Y`.  [~12 lines] -/
theorem positive_sum_crude {N : ℕ} (S : Finset (Fin N)) (κ : Fin N → Bool) (T : Fin N → Fin N → ℝ) (Y : ℝ)
    (hY : ∀ i j, T i j ≤ Y) (hT : ∀ i j, 0 ≤ T i j) (hY0 : 0 ≤ Y) :
    ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, T i j ≤ (N:ℝ)^2*Y := by
  sorry

end SectionD


/-! ## Section E. Lists, colourings, probability -/

section SectionE

/-- (VE1) Number of admissible lists: `#{S | N - |S| ≤ x} ≤ (N+1)^{⌊x⌋}` (`S ↦ Sᶜ` is an injection into the subsets of size `≤ ⌊x⌋`, there are `∑_{l ≤ ⌊x⌋} C(N,l) ≤ ∑ N^l ≤ (N+1)^{⌊x⌋}`;
`Finset.card_powersetCard`, `Nat.choose_le_pow`, geometric sum). [~40 lines] -/
theorem lists_card_le (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (Finset.univ.filter (fun S : Finset (Fin N) => ((N-S.card:ℕ):ℝ) ≤ x)).card ≤ (N+1)^(⌊x⌋₊) := by
  sorry

/-- (VE2) Absorption of the union: `(N+1)^{⌊Bud⌋} N^{100} · 2 exp(-N^{θ+η}) ≤ exp(-(a₀+1) N^θ)` for `0 ≤ Bud ≤ Cb L^Kb p`, `N ≥ N₀(δ,η,a₀,Cb,Kb)`.  Exponent: `Bud log(N+1) + 100 log N + log 2 + (a₀+1) p ≤ C L^{Kb+1} p + 101 L + (a₀+1) p ≤ p N^η` since
`N^η ≥ (Cb+a₀+2) L^{Kb+1} + 101` (`polylog_le_rpow` with `a = η`) and `p ≥ 1`; `N^{θ+η} = p N^η` (`Real.rpow_add`). [~50 lines] -/
theorem union_absorb (δ η a₀ Cb : ℝ) (Kb : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hη : 0 < η) (hCb : 0 ≤ Cb) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Bud : ℝ, 0 ≤ Bud → Bud ≤ Cb*logScale N^Kb*likelihoodScale δ N →
      (((N:ℝ)+1)^(⌊Bud⌋₊))*(N:ℝ)^100*(2*Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η))) ≤
        Real.exp (-(a₀+1)*(N:ℝ)^(1/6-δ/8)) := by
  sorry

/-- (VE3) The union over colourings and lists for the tests VT5 and VT6 (abstract data `μ, g, M', c, wt`).
Choose `η₅, η₆` of VT5, VT6 for `(δ, a = 1, γ)`; for `κ` and `S` put `B κ S = sigEvent ∪ posEvent`: measurable (VT5-3, VT6-1 with the measurability of `cF κ`, `wF κ`), probability `≤ 2 exp(-N^{θ+η})` with `η = min η₅ η₆`
(VT5, VT6 with `I = colourT κ`, `J = colourF κ`, disjoint; `c = cF κ` depends on `Z|_{I}` only).  Apply `colour_lists_union` (VT7) to `lists = {S | N - |S| ≤ Bud}` (`VE1`) and `ε₁ = 2 exp(-N^{θ+η})`; `VE2` shows the failure probability is `≤ exp(-(a₀+1)p)`.
`g` bounded and centred, `M'` nonnegative and integrable in the second variable (hypotheses of VT5, VT6).  The constants: `η₅, η₆` depend on `(δ, γ)` only, `N₀` on `(a₀, Cb, Kb)`. [~60 lines] -/
theorem colour_tail_union (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (γ : ℝ) (hγ : 0 < γ) :
    ∃ η₅ η₆ : ℝ, 0 < η₅ ∧ 0 < η₆ ∧ ∀ (a₀ Cb : ℝ) (Kb : ℕ), 0 < a₀ → 0 ≤ Cb → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (g : Phase → Phase → Phase →L[ℝ] ℝ),
    Measurable (Function.uncurry g) → (∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M) → (∀ z, (∫ z', g z z' ∂μ) = 0) →
    ∀ (M' : Phase → Phase → ℝ → ℝ), Measurable (fun q : Phase × Phase × ℝ => M' q.1 q.2.1 q.2.2) →
      (∀ z z' s, 0 ≤ M' z z' s) → (∀ z s, Integrable (fun w => M' z w s) μ) →
    ∀ (cF : (Fin N → Bool) → Config N → Fin N → Phase),
      (∀ κ Z Z' i, (∀ k ∈ colourT κ, Z k = Z' k) → cF κ Z i = cF κ Z' i) →
      (∀ κ, Measurable (fun p : Config N × Fin N => cF κ p.1 p.2)) →
    ∀ (wF : (Fin N → Bool) → Config N → Fin N → ℝ),
      (∀ κ Z Z' i, (∀ k ∈ colourT κ, Z k = Z' k) → wF κ Z i = wF κ Z' i) →
      (∀ κ, Measurable (fun p : Config N × Fin N => wF κ p.1 p.2)) →
    ∀ Bud : ℝ, 0 ≤ Bud → Bud ≤ Cb*logScale N^Kb*likelihoodScale δ N →
    ∃ G : Set (Config N), SampleGood δ (a₀+1) 1 (Measure.pi fun _ : Fin N => μ) G ∧ ∀ Z ∈ G,
      ∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Bud →
        ((Finset.univ.filter (fun κ : Fin N → Bool =>
          Z ∈ sigEvent δ γ η₅ μ g (cF κ) κ S ∨ Z ∈ posEvent δ γ η₆ μ M' (wF κ) κ S)).card : ℝ) <
          (N:ℝ)^(-100:ℤ)*2^N := by
  sorry

/-- (VE4) The class events `(GJ (I_κ))ᶜ` over all colourings (no union over lists): if `∀ J, SampleGood δ (a₀+2) 1 μ (GJ J)` then `colour_lists_union` with the single list `∅` and `B κ ∅ = (GJ (colourT κ))ᶜ`
(`ε₁ = exp(-(a₀+2) p)`, factor `N^{100} ≤ e^p`) gives `G` with `SampleGood δ (a₀+1) 1` and `#{κ | Z ∉ GJ (colourT κ)} < N^{-100} 2^N` for `Z ∈ G`. [~35 lines] -/
theorem class_events_good (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a₀ : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
      (GJ : Finset (Fin N) → Set (Config N)),
      (∀ J, SampleGood δ (a₀+2) 1 (Measure.pi fun _ : Fin N => μ) (GJ J)) →
      ∃ G : Set (Config N), SampleGood δ (a₀+1) 1 (Measure.pi fun _ : Fin N => μ) G ∧ ∀ Z ∈ G,
        ((Finset.univ.filter (fun κ : Fin N → Bool => Z ∉ GJ (colourT κ))).card : ℝ) < (N:ℝ)^(-100:ℤ)*2^N := by
  sorry

/-- (VE5) Intersection of the `n ≤ 8` events of the proof: `SampleGood δ (a₀+1) 1` for each of `G₁,…,G₆` gives `SampleGood δ a₀ 1` of the intersection, `N ≥ N₀(δ,a₀)`
(`sampleGood_inter δ (a₀+1) 1 a₀ 1` with the index type `Fin 6`, `6 ≤ N^1`). [~15 lines] -/
theorem sampleGood_six (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a₀ : ℝ) (ha₀ : 0 < a₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure (Config N)) (G₁ G₂ G₃ G₄ G₅ G₆ : Set (Config N)),
      SampleGood δ (a₀+1) 1 μ G₁ → SampleGood δ (a₀+1) 1 μ G₂ → SampleGood δ (a₀+1) 1 μ G₃ →
      SampleGood δ (a₀+1) 1 μ G₄ → SampleGood δ (a₀+1) 1 μ G₅ → SampleGood δ (a₀+1) 1 μ G₆ →
      SampleGood δ a₀ 1 μ (G₁ ∩ G₂ ∩ G₃ ∩ G₄ ∩ G₅ ∩ G₆) := by
  sorry

/-- (VE6) Budget bookkeeping: if `S ⊆ S₀`, `N - |S₀| ≤ x₁` and `|S₀| - |S| ≤ x₂` (real casts of natural subtractions) then `N - |S| ≤ x₁ + x₂`.  [~10 lines: `Nat.sub_add_sub_cancel`, `Finset.card_le_card`] -/
theorem list_budget {N : ℕ} (S₀ S : Finset (Fin N)) (hS : S ⊆ S₀) (x₁ x₂ : ℝ)
    (h₁ : ((N-S₀.card:ℕ):ℝ) ≤ x₁) (h₂ : ((S₀.card-S.card:ℕ):ℝ) ≤ x₂) :
    ((N-S.card:ℕ):ℝ) ≤ x₁+x₂ := by
  sorry

end SectionE


/-! ## Section F. The events, the profile at one array, the deterministic conclusions and the assembly -/

section SectionF

/-- (VD7) `classCoef` and `classWeight` depend on `Z|_{I_κ}` only (`i ∈ I_κ`: the coefficient is a sum over sources in `I_κ` of functions of `(Z i, Z k)`, `k ∈ I_κ`; `i ∉ I_κ`: the value is `0`). [~20 lines] -/
theorem class_dep {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b K₀ : ℝ) (κ : Fin N → Bool) (Z Z' : Config N) (i : Fin N)
    (h : ∀ k ∈ colourT κ, Z k = Z' k) :
    classCoef δ σ back ell bound f φ a b κ Z i = classCoef δ σ back ell bound f φ a b κ Z' i ∧
    classWeight δ σ back ell bound f φ a b K₀ κ Z i = classWeight δ σ back ell bound f φ a b K₀ κ Z' i := by
  sorry

/-- The pointwise facts on the shell objects (all from the library, section B and `shell_gradient_gram`, ST2, ST5, `shellVisit_symm`), with `I = shellVisit … ball`, `M' = costClamp … ball`.
`Cgg` is the sup constant of `shell_gradient_gram`, `Bg` that of VB1, `Bm` that of VB6, `BI` the bound `I ≤ BI` of ST2. -/
structure VTShellFacts (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (b ball Bg Bm Cgg BI : ℝ) : Prop where
  g_meas : Measurable (Function.uncurry (shellGradient δ N late sh f φ b))
  g_cen : ∀ z, (∫ z', shellGradient δ N late sh f φ b z z' ∂markLaw f b) = 0
  g_sup : ∀ z z', ‖shellGradient δ N late sh f φ b z z'‖ ≤ Cgg*(shellU δ N sh.r/shellEll δ N late sh.r)
  g_vis : ∀ z z', ‖shellGradient δ N late sh f φ b z z'‖ ≤
    Bg*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b z z'
  I_nn : ∀ z z', 0 ≤ shellVisit δ N late sh.r ball φ b z z'
  I_bd : ∀ z z', shellVisit δ N late sh.r ball φ b z z' ≤ BI
  I_symm : ∀ z z', shellVisit δ N late sh.r ball φ b z z' = shellVisit δ N late sh.r ball φ b z' z
  M_meas : Measurable (fun q : Phase × Phase × ℝ => costClamp δ N late sh ball φ b q.1 q.2.1 q.2.2)
  M_mono : ∀ z z', Monotone (costClamp δ N late sh ball φ b z z')
  M_nn : ∀ z z' s, 0 ≤ costClamp δ N late sh ball φ b z z' s
  M_lin : ∀ z z' (s : ℝ), 0 ≤ s → costClamp δ N late sh ball φ b z z' s ≤
    Bm*shellU δ N sh.r*s*shellVisit δ N late sh.r ball φ b z z'
  M_int : ∀ (z : Phase) (s : ℝ), Integrable (fun z' => costClamp δ N late sh ball φ b z z' s) (markLaw f b)
  M_mean : ∀ (z : Phase) (s : ℝ), 0 ≤ s → (∫ z', costClamp δ N late sh ball φ b z z' s ∂markLaw f b) ≤
    Bm*shellU δ N sh.r*s^2*shellMass δ N late sh.r/N

/-- (VF0) The constants and `N₀` of `VTShellFacts` for `ball ≥ 8`: assembly of `shell_gradient_gram` (`g_meas`, `g_cen`, `g_sup`), VB1 (`g_vis`), `shell_visit_and_primitive_bound` (`I_nn`, `I_bd`), `shellVisit_symm`, VB5, VB6.
`b ∈ Icc 0 T` is part of `ShellSetting`. [~40 lines: obtain/max] -/
theorem vt_shell_facts (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ Bg Bm Cgg BI : ℝ, 0 < Bg ∧ 0 < Bm ∧ 0 < Cgg ∧ 0 < BI ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ)
      (φ : ℝ → ℝ → Phase → Phase) (b : ℝ) (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh →
      VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI := by
  sorry

/-- The part of the profile at one array which does not depend on the colourings (from `clipped_coefficient_uniform`, VT1, VT2, VT10).  Everything is stated for the list `S₀`, `ball` is the large ball `ball'`.
`Λ = Cb L^Kb`.  `coef` holds for every class `J` whose event `GJ J` holds (`clipped_coefficient_uniform`: the retained list `S Z` is common to all classes, `S₀ ⊆ S Z`; sums over `S₀ ⊆ S Z` are smaller). -/
structure VTBase (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B Cb : ℝ) (Kb : ℕ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N)) : Prop where
  card : ((N-S₀.card:ℕ):ℝ) ≤ Cb*logScale N^Kb*likelihoodScale δ N
  rows : ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), shellVisit δ N late sh.r ball φ b (Z i) (Z j)) ≤
    Cb*logScale N^Kb*(1+shellMass δ N late sh.r)
  gram : ∀ i ∈ S₀, (∑ j ∈ S₀, gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) (Z i) (Z j)) ≤
    Cb*logScale N^Kb*(coreM δ N*(lagEnd δ N late)^3+(lagEnd δ N late)^4)
  coef : ∀ J : Finset (Fin N), Z ∈ GJ J →
    (∀ i ∈ S₀, ‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z J i‖ ≤
      Cb*logScale N^Kb*(shellEll δ N late sh.r+likelihoodScale δ N*(spacingD N)^2)) ∧
    (∑ i ∈ S₀, ‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z J i‖^2) ≤
      Cb*logScale N^Kb*spacingD N
  rep : (∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i),
      (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*
        ‖clipImpulse (shellEll δ N late sh.r) (B*(spacingD N)^2) (impulseAtEnd δ σ N back f φ a b (Z i) (Z j))‖) ≤
    Cb*logScale N^Kb*((spacingD N*(lagEnd δ N late)^2+radiusR δ N+avgTau δ N*spacingD N/radiusR δ N)+
      likelihoodScale δ N*(shellU δ N sh.r/shellEll δ N late sh.r*(1+shellMass δ N late sh.r)*
        (shellEll δ N late sh.r+B*(spacingD N)^2)))

/-- (VF1) The retained list and the colouring-independent events.  `ball' ≥ 8`.  Constants: `B` of `clipped_coefficient_uniform`; `Cb = Cc + C₁(VT1) + C₂(VT2) + C(VT10)` (`≥` each, `L ≥ 1`), `Kb = max` of the exponents of CU, VT1, VT2, VT10 (all `K ≤ Kb`);
VT10 is applied with `Cr = C(VT1), Kr = K(VT1)` and `ball'`, `b - a ≤ stepLength ≤ spacingD` (VB9).  Events: CU's `G₀` and `GJ J` (confidence `a₀+2`), the events of VT1, VT2, VT10 (confidence `a₀+2`);
`G₀' = G₀ ∩ G(VT1) ∩ G(VT2) ∩ G(VT10)` is `SampleGood δ (a₀+1) 1` by `sampleGood_inter` (`Fin 4`).  `S₀ Z = S Z ∩ S₁ Z ∩ S₂ Z` with `S₁, S₂` the lists of VT1, VT2: `card` by `N - |A ∩ B| ≤ (N-|A|) + (N-|B|)` (`Finset.card_union_add_card_inter`);
`rows`, `gram` by monotonicity in the list (nonnegative terms; `gradGram ≥ 0`); `coef` from CU on `S Z ⊇ S₀`; `rep` from VT10 applied to `S₀` (its row hypothesis is `rows` for the constants `Cr, Kr` of VT1, `≤ Cb L^Kb` by `L ≥ 1`).
`B, Cb, Kb` do NOT depend on `Cdel, Kdel`. [~80 lines] -/
theorem vt11_base_events (δ σ T pad Cdata cdata a₀ Csh ball' : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) (hCsh : 0 < Csh) (hball : 8 ≤ ball') :
    ∃ B Cb : ℝ, 0 < B ∧ 0 < Cb ∧ ∃ (Kb N₀ : ℕ), ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ)
      (back late : Bool) (sh : RestartShell), N₀ ≤ N →
      VTSetting δ σ T pad Cdata cdata Csh tuning N f φ a b sh →
      ∃ (G₀ : Set (Config N)) (GJ : Finset (Fin N) → Set (Config N)) (S₀ : Config N → Finset (Fin N)),
        SampleGood δ (a₀+1) 1 (productLaw f b N) G₀ ∧
        (∀ J, SampleGood δ (a₀+2) 1 (productLaw f b N) (GJ J)) ∧
        ∀ Z ∈ G₀, VTBase δ σ f φ a b back late sh ball' B Cb Kb GJ Z (S₀ Z) := by
  sorry

set_option maxRecDepth 10000 in
/-- The profile at one array `Z`: `VTBase` plus the two colour statements, for the concrete objects `g = shellGradient`, `M' = costClamp … ball'`, `c_κ = classCoef`, `w_κ = classWeight (4 C₁)`, confidence/gain `γ₀`, `η₅, η₆`, budget `Bud`. -/
structure VTProfile (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ η₅ η₆ Bud : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N)) : Prop where
  base : VTBase δ σ f φ a b back late sh ball B Cb Kb GJ Z S₀
  gj : ((Finset.univ.filter (fun κ : Fin N → Bool => Z ∉ GJ (colourT κ))).card : ℝ) < (N:ℝ)^(-100:ℤ)*2^N
  cols : ∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Bud →
    ((Finset.univ.filter (fun κ : Fin N → Bool =>
      Z ∈ sigEvent δ γ₀ η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
          (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S ∨
      Z ∈ posEvent δ γ₀ η₆ (markLaw f b) (costClamp δ N late sh ball φ b)
          (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S)).card : ℝ) <
      (N:ℝ)^(-100:ℤ)*2^N

/-- (VF2) The colouring events for the concrete objects: instantiate `colour_tail_union` (VE3) with `μ = markLaw f b`, `g = shellGradient` (`g_meas, g_cen, g_sup` of `VTShellFacts`), `M' = costClamp` (`M_meas, M_nn, M_int`),
`cF κ = classCoef …` (measurable by VB8 + VB7, `class_dep`), `wF κ = classWeight … (4*C₁)`, `γ = δ/24`; and `class_events_good` (VE4) for the family `GJ`.  The two events are intersected (`outer_sampleGood_inter`, `a₀+1` each → `min`, constant `2`; or return them separately as here).
`Bud = Cb L^Kb p + Cdel L^Kdel p ≤ (Cb+Cdel) L^{max Kb Kdel} p` (`L ≥ 1`).  Returns TWO events of confidence `a₀+1`.  [~60 lines] -/
theorem vt11_colour_events (δ σ T pad Cdata cdata a₀ Csh ball' B C₁ Cb Cdel : ℝ) (Kb Kdel : ℕ) (tuning : StepTuning)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) (hCsh : 0 < Csh) (hball : 8 ≤ ball')
    (hB : 0 < B) (hC₁ : 0 < C₁) (hCb : 0 < Cb) (hCdel : 0 < Cdel) :
    ∃ η₅ η₆ : ℝ, 0 < η₅ ∧ 0 < η₆ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ)
      (back late : Bool) (sh : RestartShell), N₀ ≤ N →
      VTSetting δ σ T pad Cdata cdata Csh tuning N f φ a b sh →
      ∀ GJ : Finset (Fin N) → Set (Config N), (∀ J, SampleGood δ (a₀+2) 1 (productLaw f b N) (GJ J)) →
      ∃ G G' : Set (Config N), SampleGood δ (a₀+1) 1 (productLaw f b N) G ∧ SampleGood δ (a₀+1) 1 (productLaw f b N) G' ∧
        (∀ Z ∈ G, ((Finset.univ.filter (fun κ : Fin N → Bool => Z ∉ GJ (colourT κ))).card : ℝ) < (N:ℝ)^(-100:ℤ)*2^N) ∧
        ∀ Z ∈ G', ∀ S : Finset (Fin N),
          ((N-S.card:ℕ):ℝ) ≤ Cb*logScale N^Kb*likelihoodScale δ N+Cdel*logScale N^Kdel*likelihoodScale δ N →
          ((Finset.univ.filter (fun κ : Fin N → Bool =>
            Z ∈ sigEvent δ (δ/24) η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
                (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S ∨
            Z ∈ posEvent δ (δ/24) η₆ (markLaw f b) (costClamp δ N late sh ball' φ b)
                (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S)).card : ℝ) <
            (N:ℝ)^(-100:ℤ)*2^N := by
  sorry

/-- (VF3) Events of the whole statement: `G = G₀' ∩ G ∩ G'` (three events of confidence `a₀+1` and the two of `VF1`/`VF2`; `sampleGood_six` with the sixth event taken equal to the third, or a version for five events) is `SampleGood δ a₀ 1`;
for `Z ∈ G` the profile holds with `S₀ = S₀ Z`.  Order of constants: `B, Cb, Kb` first (`vt11_base_events`, independent of `Cdel, Kdel`), then `Cdel, Kdel`, then `η₅, η₆, N₀`. [~40 lines] -/
theorem vt11_events (δ σ T pad Cdata cdata a₀ Csh ball' C₁ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) (hCsh : 0 < Csh) (hball : 8 ≤ ball')
    (hC₁ : 0 < C₁) :
    ∃ B Cb : ℝ, 0 < B ∧ 0 < Cb ∧ ∃ Kb : ℕ, ∀ (Cdel : ℝ) (Kdel : ℕ), 0 < Cdel →
      ∃ η₅ η₆ : ℝ, 0 < η₅ ∧ 0 < η₆ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ)
      (back late : Bool) (sh : RestartShell), N₀ ≤ N →
      VTSetting δ σ T pad Cdata cdata Csh tuning N f φ a b sh →
      ∃ (G : Set (Config N)) (GJ : Finset (Fin N) → Set (Config N)), SampleGood δ a₀ 1 (productLaw f b N) G ∧
        ∀ Z ∈ G, ∃ S₀ : Finset (Fin N),
          VTProfile δ σ f φ a b back late sh ball' B C₁ Cb Kb (δ/24) η₅ η₆
            (Cb*logScale N^Kb*likelihoodScale δ N+Cdel*logScale N^Kdel*likelihoodScale δ N) GJ Z S₀ := by
  sorry

end SectionF


/-! ## Section G. Deterministic conclusions at one array and the assembly -/

section SectionG

/-- (VG1) A colouring `κ` with `Z ∈ GJ (I_κ)` and `Z ∉ sigEvent κ S` has a small signed colour sum.  The first two conjuncts of `sigEvent` hold: (1) `signed_sup_bound` (VC1) with `Bg' = Bg U/ell`, `Cm = Λ(ell+pD²)`, `Rw = Λ(1+m)`
(`hF.g_vis`, `hF.I_symm`, `hF.I_nn`, `VTBase.rows`, `VTBase.coef` for `J = I_κ`; `j ∈ colourF κ ∩ S` so `j ∉ colourT κ`; `‖classCoef‖ ≤ ‖coefficient‖`, `norm_fst_le`; for `i ∉ I_κ` the vector is `0`), compared with `D N^{-γ₀}` by `NumProfile` line 1;
(2) `gram_variance_bound` (VC2) with `Qs = Λ D`, `Gr = Λ(Mσ'³+σ'⁴)` (`VTBase.gram`, `VTBase.coef`), `NumProfile` line 3.  Hence `Z ∉ sigEvent` gives the failure of the third conjunct. [~45 lines] -/
theorem signed_good_colour (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ Bg Bm Cgg BI : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI)
    (hP : VTBase δ σ f φ a b back late sh ball B Cb Kb GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 0 < N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBg : 0 ≤ Bg) (hCb : 0 ≤ Cb)
    (hLb : 0 ≤ Cb*logScale N^Kb) (κ : Fin N → Bool) (hκ : Z ∈ GJ (colourT κ)) (S : Finset (Fin N)) (hS : S ⊆ S₀)
    (hZ : Z ∉ sigEvent δ γ₀ η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
      (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S) :
    |∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, shellGradient δ N late sh f φ b (Z i) (Z j)
        (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i)| <
      spacingD N*(N:ℝ)^((1/6-δ/8)-η₅) := by
  sorry

/-- (VG2) (CORRECTED 2026-12-24: hypotheses `0 ≤ Bm`, `0 ≤ C₁` added, needed for `NumProfile` line 5.) The signed conjunct of VT11 at one array (`back` arbitrary).  Let `Cv i k = clipImpulse ell (B D²) (impulseAtEnd (Z i) (Z k))`, `G i j = g (Z i) (Z j)`, `X i j k = [i,j ∈ S] G i j (Cv i k).1`.
(a) `(coefficient … univ i).1 = ∑_{k ≠ i} (Cv i k).1` (`Prod.fst_sum`), hence by `signed_full_split` (VD2) the target is `T₃ + T₂`, `T₃` the triple sum over `i≠j, k∉{i,j}`, `T₂ = ∑_{i≠j∈S} G i j (Cv i j).1`.
(b) `|T₃| ≤ 8 (b + ε N⁵)` by `signed_colour_average_sources` (VT8a') with `good κ := Z ∈ GJ(I_κ) ∧ Z ∉ sigEvent κ S ∧ Z ∉ posEvent κ S`: for good `κ`, VD1 + `classCoef_eq` turn the hypothesis colour sum into the VT5 sum, which is `< D N^{θ-η₅}` by VG1 (and `D N^{θ-η₅} = p D N^{-η₅}`, `Real.rpow_sub`);
all `κ`: `signed_sum_crude` (VD5) with `Cg = Cgg U/ell` (`hF.g_sup`), `Cc = ell + 2B D²` (VB10), `≤ N⁵` by `NumProfile` line 6; the bad colourings: `#{¬ good} ≤ #{Z ∉ GJ} + #{sig ∨ pos} < 2 N^{-100} 2^N` (`hP.gj`, `hP.cols S`, `Finset.card_union_le`; `S` is a list of the family because of `hlist`); `ε = 2N^{-100}`.
(c) `|T₂| ≤ Bg ∑_{S₀ pairs} (U/ell) I ‖clip‖` (`hF.g_vis`, `norm_fst_le`, sums over `S ⊆ S₀` of nonnegative terms, `Finset.sum_le_sum_of_subset_of_nonneg`) `≤ Bg · VTBase.rep`.
(d) `NumProfile` lines 5 and 8 give `8 (pDN^{-η₅}) + 8·2N^{-95} + Bg · rep ≤ p D N^{-γf}`.  [~80 lines; (b) can be a separate lemma] -/
theorem vt11_signed (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ Bud Bg Bm Cgg BI : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI)
    (hP : VTProfile δ σ f φ a b back late sh ball B C₁ Cb Kb γ₀ η₅ η₆ Bud GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 2 ≤ N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm) (hC₁ : 0 ≤ C₁) (hCb : 0 ≤ Cb)
    (hB : 0 ≤ B) (hLb : 0 ≤ Cb*logScale N^Kb) (S : Finset (Fin N)) (hS : S ⊆ S₀) (hlist : ((N-S.card:ℕ):ℝ) ≤ Bud) :
    |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), shellGradient δ N late sh f φ b (Z i) (Z j)
        (coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i).1| ≤
      likelihoodScale δ N*spacingD N*(N:ℝ)^(-γf) := by
  sorry

/-- (VG3) A colouring with `Z ∈ GJ (I_κ)`, `Z ∉ posEvent κ S` has a small positive colour sum: as VG1 with `pos_sup_bound` (VC3, `Bl = Bm U`, `Wm = 4 C₁ Λ(ell+pD²)/ell`, `wt i = classWeight … (4 C₁)`, `‖coefficient‖ ≤ Λ(ell+pD²)` on `S₀`),
`NumProfile` line 2, and `pos_mean_bound` (VC4) with `Bl = Bm U`, `x i = ‖coefficient … I_κ i‖`, `Qs = Λ D`, `K₀ = 4C₁`, `NumProfile` line 4 (`hF.M_mean`, `hF.M_nn`, `hF.M_int` for the integrals).  [~45 lines] -/
theorem pos_good_colour (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ Bg Bm Cgg BI : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI)
    (hP : VTBase δ σ f φ a b back late sh ball B Cb Kb GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 0 < N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBm : 0 ≤ Bm) (hCb : 0 ≤ Cb)
    (hC₁ : 0 ≤ C₁) (hLb : 0 ≤ Cb*logScale N^Kb) (κ : Fin N → Bool) (hκ : Z ∈ GJ (colourT κ)) (S : Finset (Fin N)) (hS : S ⊆ S₀)
    (hZ : Z ∉ posEvent δ γ₀ η₆ (markLaw f b) (costClamp δ N late sh ball φ b)
      (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S) :
    ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, costClamp δ N late sh ball φ b (Z i) (Z j)
        (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i) <
      spacingD N*(N:ℝ)^((1/6-δ/8)-η₆) := by
  sorry

/-- (VG4) (CORRECTED 2026-12-24: hypothesis `0 ≤ Bg` added, needed for `NumProfile` line 5.) The positive conjunct at one array, in terms of `costClamp … ball'` (for `w ≥ 0` it is `shellTaylorCost … ball' … w`).  With `Cv`, `M₀ i j = costClamp (Z i) (Z j)`, `K₁ = C₁/ell`:
(a) `positive_full_split` (VD4): the target is `≤ P₃ + P₂` with `P₂ = ∑_{i≠j∈S} M₀ i j (2 C₁ ‖Cv i j‖/ell)` and `P₃` of the shape of `positive_colour_average` (VT8b) for `Mc i j x = [i,j ∈ S] M₀ i j ((2 C₁/ell) x)`
(monotone, nonnegative by `hF.M_mono`, `hF.M_nn`, `K ≥ 0`);
(b) `P₃ ≤ 8 (b + ε N^{10})`, `b = D N^{θ-η₆}`: `good κ` as in VG2, VD3 + `classCoef`-style unfolding `classWeight`, VG3; all `κ`: `positive_sum_crude` (VD6) with `Y = Bm U (4C₁ N (ell+2B D²)/ell) BI` (`hF.M_lin`, `hF.M_mono`, VB10, `NumProfile` line 7);
(c) `P₂ ≤ 2 C₁ Bm ∑_{S₀ pairs} (U/ell) I ‖clip‖ ≤ 2C₁ Bm · VTBase.rep` (`hF.M_lin`: linear growth);  (d) `NumProfile` lines 5 and 9.  [~80 lines] -/
theorem vt11_positive (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ Bud Bg Bm Cgg BI : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI)
    (hP : VTProfile δ σ f φ a b back late sh ball B C₁ Cb Kb γ₀ η₅ η₆ Bud GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 2 ≤ N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm) (hCb : 0 ≤ Cb)
    (hB : 0 ≤ B) (hC₁ : 0 < C₁) (hLb : 0 ≤ Cb*logScale N^Kb) (S : Finset (Fin N)) (hS : S ⊆ S₀)
    (hlist : ((N-S.card:ℕ):ℝ) ≤ Bud) :
    (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), costClamp δ N late sh ball φ b (Z i) (Z j)
        (C₁*‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i‖/
          shellEll δ N late sh.r)) ≤
      likelihoodScale δ N*spacingD N*(N:ℝ)^(-γf) := by
  sorry

/-- (VG5) The last conjunct: if `U(1+m)/ell ≤ Mτ+τ²` (VA1) and the rows of `I` on `S₀` are `≤ Λ (1+m)`, then `∑_{j ∈ S₀, j ≠ i} U I/ell ≤ Λ (Mτ+τ²)` for `i ∈ S₀`.  Pure: `U I/ell = (U/ell) I`, `Finset.mul_sum`,
`mul_le_mul_of_nonneg_left`; `Λ ≥ 0`.  [~15 lines] -/
theorem vt11_last {N' : ℕ} (S₀ : Finset (Fin N')) (Z : Config N') (I : Phase → Phase → ℝ) (U ell m Λ X : ℝ) (hell : 0 < ell) (hU : 0 ≤ U) (hΛ : 0 ≤ Λ)
    (hrows : ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j)) ≤ Λ*(1+m))
    (hI : ∀ z z', 0 ≤ I z z') (hm : 0 ≤ m) (hratio : U*(1+m)/ell ≤ X) :
    ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), U*I (Z i) (Z j)/ell) ≤ Λ*X := by
  sorry

end SectionG


/-! ## Section H. One array, then the final assembly -/

section SectionH

/-- (VH1) The conclusion of VT11 at one array `Z` (for the ORIGINAL `ball > 0`) from the profile for `ball' = max ball 8`.  Hypotheses: `hmonoI : I_ball ≤ I_ball'`, `hmonoM : M_ball ≤ costClamp ball'` on `w ≥ 0` (both from VB2 and the definition of `costClamp`),
`hF` (facts for `ball'`), `hP : VTProfile` with `Bud = Cb L^Kb p + Cdel L^Kdel p`, `hnum : NumProfile`, and `hS : |S₀|-|S| ≤ Cdel L^Kdel p`.  The conclusion is the body of VT11 after `∃ S₀`, with `C := Cb` and `K := Kb`:
* card: `VTBase.card` (`C = Cb`);  rows: `VTBase.rows` for `ball'` and `Finset.sum_le_sum` with `hmonoI` (`I ≥ 0`);
* `S ⊆ S₀` with `|S₀|-|S| ≤ Cdel L^{Kdel} p`: `list_budget` (VE6) gives `N-|S| ≤ Bud` (hlist);
* signed conjunct (`back = false`): `vt11_signed` (VG2) with `γ := γf`;
* positive conjunct: `vt11_positive` (VG4) with the same `γf`; passage from `shellTaylorCost ball` to `costClamp ball'` termwise: the argument `C₁‖coef‖/ell ≥ 0` (`hell : 0 < ell`), so `M_ball ≤ costClamp ball'` by `hmonoM`; all terms of the sum are `≥ 0`;
* last conjunct: `vt11_last` (VG5) with `I_ball ≤ I_ball'` (rows for `ball` are smaller than rows for `ball'`), `Λ = Cb L^Kb` and `X = Mτ+τ²` (VA1 (ii): `U(1+m)/ell ≤ Mτ+τ²`; `coreM δ N * avgTau δ N + avgTau δ N ^2`).  [~60 lines] -/
theorem vt11_at_array (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball ball' B C₁ Cb Cdel : ℝ) (Kb Kdel : ℕ) (γ₀ γf η₅ η₆ Bg Bm Cgg BI : ℝ)
    (GJ : Finset (Fin N) → Set (Config N)) (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball' Bg Bm Cgg BI)
    (hP : VTProfile δ σ f φ a b back late sh ball' B C₁ Cb Kb γ₀ η₅ η₆
      (Cb*logScale N^Kb*likelihoodScale δ N+Cdel*logScale N^Kdel*likelihoodScale δ N) GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 2 ≤ N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm)
    (hCb : 0 ≤ Cb) (hB : 0 ≤ B) (hC₁ : 0 < C₁) (hLb : 0 ≤ Cb*logScale N^Kb)
    (hmonoI : ∀ z z', shellVisit δ N late sh.r ball φ b z z' ≤ shellVisit δ N late sh.r ball' φ b z z')
    (hmonoM : ∀ z z' (w : ℝ), 0 ≤ w → shellTaylorCost δ N late sh ball φ b z z' w ≤ costClamp δ N late sh ball' φ b z z' w)
    (hratio : shellU δ N sh.r*(1+shellMass δ N late sh.r)/shellEll δ N late sh.r ≤
      coreM δ N*avgTau δ N+(avgTau δ N)^2) :
    ((N-S₀.card:ℕ):ℝ) ≤ Cb*logScale N^Kb*likelihoodScale δ N ∧
    (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), shellVisit δ N late sh.r ball φ b (Z i) (Z j)) ≤
        Cb*logScale N^Kb*(1+shellMass δ N late sh.r)) ∧
    ∀ S ⊆ S₀, ((S₀.card-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
      ((back = false) →
        |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), shellGradient δ N late sh f φ b (Z i) (Z j)
          (coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i).1| ≤
          likelihoodScale δ N*spacingD N*(N:ℝ)^(-γf)) ∧
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), shellTaylorCost δ N late sh ball φ b (Z i) (Z j)
          (C₁*‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i‖/
            shellEll δ N late sh.r)) ≤ likelihoodScale δ N*spacingD N*(N:ℝ)^(-γf) ∧
      (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i),
        shellU δ N sh.r*shellVisit δ N late sh.r ball φ b (Z i) (Z j)/shellEll δ N late sh.r) ≤
        Cb*logScale N^Kb*(coreM δ N*avgTau δ N+(avgTau δ N)^2)) := by
  sorry

/-- (FINAL) `shell_variation_test_assembly`, statement identical to `RestartProofs.lean` / `shell_variation_test`.  Proof (about 70 lines):
1. `ball' := max ball 8`; `Bg, Bm, Cgg, BI` from `vt_shell_facts` (VF0) for `ball'`, `N₁`; `B, Cb, Kb, N₂` from `vt11_base_events`/`vt11_events` (VF1, VF3) with `C₁`; take `C := Cb`, `K := Kb`, and `B` of the statement := that `B`.
   These do not depend on `Cdel, Kdel`.
2. Given `Cdel, Kdel`: `η₅, η₆, N₃` of `vt11_events`; `γ := γf` of `numeric_profile` (VA4) for `(Bg, Bm, Cgg, BI, B, C₁, Cb, Kb, η₅, η₆)`, `N₄`.  `γ` depends on `Cdel, Kdel` only through nothing (a fortiori allowed).
3. `N₀ := max N₁ … N₄` and `N₀ ≥ 2`.  For `f, φ, N, a, b, back, late, sh`: `ShellSetting` from `hf, hφ, N ≥ 2, ⟨ha, hb⟩, sh.Valid`; `VTSetting` adds `hlen`.
   `sh.Valid` gives `0 < r ≤ R`, `N^{-5} ≤ r` (as `Valid` is a conjunction of these; see `RestartShell.Valid`), so `numeric_profile` applies; `shell_scale_ratios` (VA1) gives `hratio`; `shell_ell_range` gives `hell`; `shellU ≥ 0` by definition.
4. The event is `G` of `vt11_events`; for `Z ∈ G`, `S₀` and `VTProfile` are given; `vt11_at_array` (VH1) with `hmonoI, hmonoM` from `shell_ball_mono` (VB2) concludes (`ball ≤ ball'` since `ball' = max ball 8`). -/
theorem shell_variation_test_assembly (δ σ T pad Cdata cdata a₀ Csh ball C₁ : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a₀) (hCsh : 0 < Csh) (hball : 0 < ball) (hC₁ : 0 < C₁) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ K : ℕ, ∀ (Cdel : ℝ) (Kdel : ℕ), 0 < Cdel → ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
    ∀ back late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let ell := shellEll δ N late sh.r
      let U := shellU δ N sh.r
      let m := shellMass δ N late sh.r
      let g := shellGradient δ N late sh f φ b
      let I := shellVisit δ N late sh.r ball φ b
      let M := shellTaylorCost δ N late sh ball φ b
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧
      ∀ Z ∈ G, ∃ S₀ : Finset (Fin N),
        ((N-S₀.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j)) ≤ C*logScale N^K*(1+m)) ∧
        ∀ S ⊆ S₀, ((S₀.card-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
          let coef := coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z Finset.univ
          ((back = false) →
            |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), g (Z i) (Z j) (coef i).1| ≤
              likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), M (Z i) (Z j) (C₁*‖coef i‖/ell)) ≤
            likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ) ∧
          (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i),
            U*I (Z i) (Z j)/ell) ≤ C*logScale N^K*(coreM δ N*avgTau δ N+(avgTau δ N)^2)) := by
  sorry

end SectionH

end RepulsiveChaos.VariationAssembly
