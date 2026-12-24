import RepulsiveChaos.Restart.Assembly

/-!
# RestartTailSplit: splits of the open [R] items of `RestartProofs.lean` (statements with `sorry`)

Part VT: `signed_colour_tail` (VT5) and `positive_colour_tail` (VT6), with the check of `shell_variation_test_assembly` (VT11) against VT5-VT10.
Part IP: `step_remaining_pairs` (IP3), `B_integral_small` (IP4).
Part RT: `pair_remainder_deterministic` (RT4).

Every lemma is stated with its route, size and library names; names without a library reference are new lemmas of this file.
The last lemma of each part is the parent (statement as in `RestartProofs.lean` unless a STATEMENT_ISSUE is listed in its docstring).
Library names used (all exist, `#check`ed): `conditional_signed_test`, `conditional_nonnegative_test` (Infra/Product), `gradGram` (Restart/Defs), `MeasureTheory.Measure.pi_eq`, `Measure.prod_apply`, `MeasurePreserving.measure_preimage`,
`Measurable.apply_continuousLinearMap`, `markLaw_facts`, `shellVisit_symm`.
-/

namespace RepulsiveChaos.RestartTailSplit

open MeasureTheory Set
open Classical
open scoped ENNReal

/-! ## Part VT. `signed_colour_tail`, `positive_colour_tail` and the check of VT11 -/

section PartVT

/-! ### Check of `shell_variation_test_assembly` (VT11) against VT5-VT10 (auditor, 2026-12-24)

OK: (1) order of constants: `η, N₀` of VT5/VT6 depend on `(δ, a, γ)` only; with `a = 1` the absorption `a N^{θ+η} ≥ (m log N + 100 log N + a₀ p)` for `m = Cdel L^Kdel p` lists-deletions needs only `N^η ≥ L^{Kdel+2}`, true for `N ≥ N₀`; `γ` is chosen AFTER `Cdel, Kdel` as in the corrected statement.
(2) Sources `k = j`: the coefficient of VT11 uses `J = univ`, so `k = j` occurs; VT8a' treats distinct `i,j,k`, VT10 the pairs `k = j` for every list `S₀` that satisfies the row bound (universal on `G`), as in the statement.  (3) The column bound in the sup premise of VT5 (`∑_{i ∈ I ∩ S} ‖g (Z i) (Z j)‖`) is a COLUMN sum; VT1 gives rows; use `shellVisit_symm` (exists, `Restart/Shell/Symm.lean`).
(4) Crude bounds of the exceptional colourings (`hall` of VT8a', VT8b): `‖g‖ ≤ B U I ≤ B² U` (`I ≤ B`, ST2) and `‖c Z i‖ ≤ N (ell + 2 B D²)`, so every colour sum is `≤ N^4` for `N ≥ N₀`, and `ε = N^{-100}`: `ε · crude ≤ N^{-96}`, which is `≪ p D N^{-γ}`.
(5) VT6 needs integrability and joint measurability of `M'` (STATEMENT_ISSUE in the docstring of `positive_colour_tail`).

TWO POINTS OF THE ROUTE THAT ARE NOT AS SKETCHED IN THE DOCSTRING OF VT11 (no statement changes, but writers must not follow the docstring literally):
(A) The retained list of `clipped_coefficient_test` for the class `I_κ` (`J = I_κ`) depends on `κ` AND `Z`.  A union over `lists` OUTSIDE the event `B κ S` (as in `colour_lists_union`) is not enough: the list used for the colouring `κ` is `S' = S ∩ S₀ ∩ S_κ(Z)`, chosen after `κ`.
Fix: put the union over ALL lists with `≤ m'` deletions INSIDE the event: `B κ := ⋃_{S ∈ lists} B κ S` (finite union of measurable sets, probability `≤ #lists · exp(-a N^{θ+η})`), apply `colour_lists_union` to the single list `{univ}` (or `bad_colour_fraction`), and for `Z ∈ G` and good `κ` use `Z ∉ B κ`.
Also the coefficient events of `clipped_coefficient_test` for the class `I_κ` are `2^N` different events: use `bad_colour_fraction` on them too (confidence `a₀ + 1`), Markov over colourings.
(B) RESOLVED (chief, 2026-12-24): the retained list for the coefficients is COMMON to all classes `I_κ`, exactly as in the paper.  `I:ext` bounds the exterior row of EVERY label (no omission; `reference_exterior_integrals`:
`∀ i`), and the omissions (`local_degree`, `encounter_prices`) do not involve the class.  Use `clipped_coefficient_uniform` (`Restart/Rest/Coefficient/Uniform.lean`, proved): one event `G₀` and one list `S Z`, valid for all classes `J` and all `ell`;
only the event `GJ` depends on the class: treat `(GJ I_κ)ᶜ` by `bad_colour_fraction` (confidence `a₀+1`), together with the bad events of VT5/VT6.  Then point (A) also disappears: `S₀ = S Z ∩ (lists of VT1, VT2)` does not depend on `κ`;
the union over the lists `S ⊆ S₀` (all `Finset`s with at most `m'` omitted labels) is the one of `colour_lists_union`.  For a class the coefficients satisfy the bounds on `I_κ ∩ S₀`, restricted from `S Z`.
-/


/-- Mix of two configurations: the coordinates in `I` from `Y`, the others from `Z'`. -/
def mixCopies {N : ℕ} (I : Finset (Fin N)) (Y Z' : Config N) : Config N :=
  fun k => if k ∈ I then Y k else Z' k

/-- (VT5-1) `(Y, Z') ↦ mixCopies I Y Z'` is measure preserving from `pi μ ⊗ pi μ` to `pi μ` (and measurable).
Route: `Measure.pi_eq` on boxes `∏ k, s k` (measurable rectangles generate): the preimage of the box is `{Y | ∀ k ∈ I, Y k ∈ s k} ×ˢ {Z' | ∀ k ∉ I, Z' k ∈ s k}`; its measure is
`(∏_{k ∈ I} μ (s k)) (∏_{k ∉ I} μ (s k))` by `Measure.prod_prod`, `Measure.pi_pi` for the sets `Set.pi (↑I) s`-type with `s' k = if k ∈ I then s k else univ` (`Finset.prod_ite`, `measure_univ`), and `Finset.prod_mul_prod_compl`.  [~45 lines]
Edge: `I = ∅` and `I = univ` (the formula covers them). -/
theorem mixCopies_measurePreserving {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (I : Finset (Fin N)) :
    Measurable (fun p : Config N × Config N => mixCopies I p.1 p.2) ∧
    MeasurePreserving (fun p : Config N × Config N => mixCopies I p.1 p.2)
      ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ)) (Measure.pi fun _ : Fin N => μ) := by
  sorry

/-- (VT5-2) Fibre principle: for a MEASURABLE set `E ⊆ Config N`, if every fibre `{Z' | mixCopies I Y Z' ∈ E}` (`Y` fixed) has measure `≤ ε` then `E` has measure `≤ ε`.
Route: `(MeasurePreserving.measure_preimage)` for `E` (measurable), `Measure.prod_apply` (measurable preimage), `lintegral_mono` with the constant bound, `IsProbabilityMeasure`.  [~25 lines] -/
theorem fibre_principle {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (I : Finset (Fin N)) (E : Set (Config N)) (hE : MeasurableSet E) (ε : ℝ≥0∞)
    (h : ∀ Y : Config N, (Measure.pi fun _ : Fin N => μ) {Z' | mixCopies I Y Z' ∈ E} ≤ ε) :
    (Measure.pi fun _ : Fin N => μ) E ≤ ε := by
  sorry

/-- (VT5-3) Measurability of the event of `signed_colour_tail`: `{Z | (∀ j ∈ J ∩ S, |∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)| ≤ b1) ∧ (∑ i ∈ I ∩ S, ‖c Z i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Z i) (Z i')) ≤ b2 ∧ b3 ≤ |∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)|}` is measurable.
Route: finite intersections of measurable sets (`Finset.measurableSet_biInter`); the map `Z ↦ g (Z i) (Z j) (c Z i)` is measurable: `(Function.uncurry g)` measurable into `Phase →L[ℝ] ℝ`, evaluation at the measurable vector `c Z i` is `Measurable.apply_continuousLinearMap`-type
(the evaluation map `(A, v) ↦ A v` is continuous, hence measurable on the product of Borel spaces; second countability of `Phase →L[ℝ] ℝ`, finite dimensional); `Z ↦ gradGram N μ g (Z i) (Z i')` is measurable (`MeasureTheory.StronglyMeasurable.integral_prod_right'`, the integrand `(z,z',w) ↦ ‖g z w‖ ‖g z' w‖` is jointly measurable).  [~60 lines] -/
theorem signed_event_measurable {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (g : Phase → Phase → Phase →L[ℝ] ℝ)
    (hg : Measurable (Function.uncurry g)) (hgb : ∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M)
    (I J S : Finset (Fin N)) (c : Config N → Fin N → Phase) (hc : Measurable (fun p : Config N × Fin N => c p.1 p.2)) (b1 b2 b3 : ℝ) :
    MeasurableSet {Z : Config N | (∀ j ∈ J ∩ S, |∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)| ≤ b1) ∧
      (∑ i ∈ I ∩ S, ‖c Z i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Z i) (Z i')) ≤ b2 ∧
      b3 ≤ |∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)|} := by
  sorry

/-- (VT5-4) The fibre variables of the signed test: for FIXED parameters `Y` (values on `I`), put `X j w = if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) w (c Y i) else 0`.  Then every `X j` is measurable, bounded, integrable, square integrable, and `∫ X j dμ = 0`
(`ContinuousLinearMap.integral_comp_comm`/`integral_apply` for the evaluation at the vector `c Y i` of the integral `∫ g (Y i) w dμ`; here the centring hypothesis is in the SECOND mark: `∫ z', g z z' ∂μ = 0` with `g z z' : Phase →L ℝ`, so it is `X j` as a function of the second argument `z'`; careful with the order of arguments:
`X j` evaluates `g (Y i) w`, the integral is in `w`).  Integrability of `w ↦ g z w` as a `Phase →L[ℝ] ℝ`-valued function: bounded and strongly measurable (`Measurable.stronglyMeasurable`, second countable target).  [~45 lines] -/
theorem signed_fibre_variable {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (g : Phase → Phase → Phase →L[ℝ] ℝ)
    (hg : Measurable (Function.uncurry g)) (hgb : ∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M) (hcen : ∀ z, (∫ z', g z z' ∂μ) = 0)
    (I J S : Finset (Fin N)) (Y : Config N) (cY : Fin N → Phase) (j : Fin N) :
    let X : Phase → ℝ := fun w => if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) w (cY i) else 0
    Measurable X ∧ Integrable X μ ∧ Integrable (fun w => (X w)^2) μ ∧ (∫ w, X w ∂μ) = 0 := by
  sorry

/-- (VT5-5) Fibre variance: with `X` as in VT5-4 and `gradGram N μ g z z' = N ∫ ‖g z w‖ ‖g z' w‖ dμ(w)`,
`∑_{j} ∫ (X j w)^2 dμ ≤ ∑_{i ∈ I ∩ S} ‖cY i‖^2 * ∑_{i' ∈ I ∩ S} gradGram N μ g (Y i) (Y i')`.
Route: `|X j w| ≤ ∑_i ‖g (Y i) w‖ ‖cY i‖` (`ContinuousLinearMap.le_opNorm`), square, `(∑ a_i)² ≤ ∑_{i,i'} a_i a_{i'}` and `‖cY i‖ ‖cY i'‖ ≤ (‖cY i‖²+‖cY i'‖²)/2` with the SYMMETRY `gradGram z z' = gradGram z' z` (`mul_comm`) so that
`∑_{i,i'} ‖c_i‖‖c_{i'}‖ G_{ii'} ≤ ∑_i ‖c_i‖² ∑_{i'} G_{ii'}`; integrate (`integral_finset_sum`, integrability of the products from boundedness); the sum over `j ∈ J ∩ S` has at most `N` terms, each `≤ (1/N)` times the right side.  [~55 lines]
Edge: `I ∩ S = ∅` (both sides `0`). -/
theorem signed_fibre_variance {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ] (g : Phase → Phase → Phase →L[ℝ] ℝ)
    (hg : Measurable (Function.uncurry g)) (hgb : ∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M)
    (I J S : Finset (Fin N)) (Y : Config N) (cY : Fin N → Phase) :
    (∑ j : Fin N, ∫ w, (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) w (cY i) else 0)^2 ∂μ) ≤
      ∑ i ∈ I ∩ S, ‖cY i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Y i) (Y i') := by
  sorry

/-- (VT5-6) Fibre bound = the P5 instantiation.  There is `η > 0` and `N₀` (depending on `δ, a, γ` only) such that, for fixed `Y` and all data as in `signed_colour_tail` (`Disjoint I J`, `c` depending on `Z|_I` only),
`pi μ {Z' | mixCopies I Y Z' ∈ E} ≤ exp(-a N^{θ+η})`, where `E` is the event of VT5-3 (`b1 = spacingD N * N^(-γ)`, `b2 = N^(θ-γ) * spacingD N^2`, `b3 = spacingD N * N^(θ-η)`), `θ = 1/6 - δ/8`.
Route: if the variance premise (event conjunct 2, which depends on `Y|_I` only: `Z = mixCopies I Y Z'` has `Z i = Y i` for `i ∈ I` and `c Z i = c Y i` by the hypothesis) fails, the fibre is empty.  Otherwise apply `conditional_signed_test a γ θ` (`θ > 0` since `δ ≤ 1/100`)
with `α = Phase`, `μ j = μ`, `X j` of VT5-4 (`b = spacingD N > 0`), the variance premise is VT5-5 `≤ N^(θ-γ) b²`; the event of the fibre is contained in `{∀ j, |X j (Z' j)| ≤ b N^{-γ}} ∩ {b N^{θ-η} ≤ |∑ j X j (Z' j)|}`:
`X j (Z' j) = ∑ i ∈ I ∩ S, g (Y i) (Z' j) (c Y i)` for `j ∈ J ∩ S` and `Z' j = Z j` for `j ∈ J` (as `J ∩ I = ∅`), `X j = 0 ≤ b N^{-γ}` otherwise, `∑_j X j (Z' j) = ∑_{j ∈ J ∩ S} ∑_{i ∈ I ∩ S} …`.  [~60 lines]
Edge: `N^(−γ) b > 0`; the `η` of `conditional_signed_test` is the same `η` here. -/
theorem signed_fibre_bound (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (g : Phase → Phase → Phase →L[ℝ] ℝ),
    Measurable (Function.uncurry g) → (∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M) →
    (∀ z, (∫ z', g z z' ∂μ) = 0) →
    ∀ (I J S : Finset (Fin N)), Disjoint I J → ∀ (c : Config N → Fin N → Phase),
    (∀ Z Z' i, (∀ k ∈ I, Z k = Z' k) → c Z i = c Z' i) → ∀ Y : Config N,
      (Measure.pi (fun _ : Fin N => μ))
        {Z' | (∀ j ∈ J ∩ S, |∑ i ∈ I ∩ S, g (mixCopies I Y Z' i) (mixCopies I Y Z' j) (c (mixCopies I Y Z') i)| ≤ spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ I ∩ S, ‖c (mixCopies I Y Z') i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (mixCopies I Y Z' i) (mixCopies I Y Z' i')) ≤
            (N:ℝ)^((1/6-δ/8)-γ)*(spacingD N)^2 ∧
          spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤
            |∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, g (mixCopies I Y Z' i) (mixCopies I Y Z' j) (c (mixCopies I Y Z') i)|} ≤
        ENNReal.ofReal (Real.exp (-a*(N:ℝ)^((1/6-δ/8)+η))) := by
  sorry

/-- (VT5) `signed_colour_tail` (statement unchanged from `RestartProofs.lean`, no statement issue found).  Proof: `E` = the event; `signed_event_measurable` (VT5-3), `fibre_principle` (VT5-2, with `mixCopies_measurePreserving` VT5-1) and `signed_fibre_bound` (VT5-6).
`η, N₀` are those of VT5-6 (they do not depend on `μ, g, I, J, S, c`).  [~15 lines] -/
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

/-- (VT6-1) Measurability of the event of `positive_colour_tail` (needs the JOINT measurability of `M'` in `(z, z', s)`, see the STATEMENT_ISSUE of VT6).  [~45 lines] -/
theorem positive_event_measurable {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (M' : Phase → Phase → ℝ → ℝ)
    (hM : Measurable (fun q : Phase × Phase × ℝ => M' q.1 q.2.1 q.2.2))
    (I J S : Finset (Fin N)) (wt : Config N → Fin N → ℝ) (hwt : Measurable (fun p : Config N × Fin N => wt p.1 p.2)) (b1 b2 b3 : ℝ) :
    MeasurableSet {Z : Config N | (∀ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i) ≤ b1) ∧
      (∑ i ∈ I ∩ S, ∫ w, M' (Z i) w (wt Z i) ∂μ)*(N:ℝ) ≤ b2 ∧
      b3 ≤ ∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i)} := by
  sorry

/-- (VT6-2) Fibre bound = the P5 instantiation (`conditional_nonnegative_test a γ θ`): `X j w = if j ∈ J ∩ S then ∑ i ∈ I ∩ S, M' (Y i) w (wt Y i) else 0`, measurable (fix the first argument and the third), nonnegative, integrable (HYPOTHESIS `hint`, see STATEMENT_ISSUE);
mean premise: `∑_j ∫ X j ≤ ∑_{i ∈ I ∩ S} ∫ M' (Y i) w (wt Y i) dμ · N`-type: `|J ∩ S| ≤ N` and `∫ X j = ∑_i ∫ M' …` (`integral_finset_sum`); with `b = spacingD N`, `∑_j ∫ X j ≤ N^{θ-γ} b` is the second event conjunct (the event's second conjunct is `(∑_i ∫ …) * N ≤ N^{θ-γ} b`, and `∑_{j ∈ J ∩ S} ∫ X j = |J ∩ S| ∑_i ∫ … ≤ N ∑_i ∫ …`).  [~55 lines] -/
theorem positive_fibre_bound (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (M' : Phase → Phase → ℝ → ℝ),
    (∀ z s, Measurable (fun w => M' z w s)) → (∀ z z' s, 0 ≤ M' z z' s) → (∀ z s, Integrable (fun w => M' z w s) μ) →
    ∀ (I J S : Finset (Fin N)), Disjoint I J → ∀ (wt : Config N → Fin N → ℝ),
    (∀ Z Z' i, (∀ k ∈ I, Z k = Z' k) → wt Z i = wt Z' i) → ∀ Y : Config N,
      (Measure.pi (fun _ : Fin N => μ))
        {Z' | (∀ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (mixCopies I Y Z' i) (mixCopies I Y Z' j) (wt (mixCopies I Y Z') i) ≤ spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ I ∩ S, ∫ w, M' (mixCopies I Y Z' i) w (wt (mixCopies I Y Z') i) ∂μ)*(N:ℝ) ≤ (N:ℝ)^((1/6-δ/8)-γ)*spacingD N ∧
          spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤ ∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (mixCopies I Y Z' i) (mixCopies I Y Z' j) (wt (mixCopies I Y Z') i)} ≤
        ENNReal.ofReal (Real.exp (-a*(N:ℝ)^((1/6-δ/8)+η))) := by
  sorry

/-- (VT6) `positive_colour_tail`, CORRECTED statement.  STATEMENT_ISSUE found (two points, both are only hypotheses):
(1) INTEGRABILITY is missing: `∫ w, M' z w s ∂μ` is the Bochner integral, which is `0` for a non-integrable function, so the mean premise is VACUOUS for non-integrable `M'`.  Counterexample: `μ` = law with bounded density on `Phase`, `M' z w s = min(‖w‖^(-3.5), K)`-type are integrable, but `M' z w s = ‖w - w₀‖^(-4)` is not;
then the premise `0 ≤ N^{θ-γ} b` holds, the sup premise holds on the event (truncate), and the sum `∑_j X_j(Z_j) ≈ N · E min(X, bN^{-γ}) ≫ b N^θ` with probability near `1`.  Fix: `∀ z s, Integrable (fun w => M' z w s) μ` (true for the application: `M ≤ B U w I` with `I ≤ B` bounded and the weights `w = C₁‖coef i‖/ell` bounded by the crude bound).
(2) JOINT MEASURABILITY: the hypothesis `∀ w, Measurable (fun p => M' p.1 p.2 w)` (for each fixed real `w`) does not make `Z ↦ M' (Z i) (Z j) (wt Z i)` measurable (the weight is random), so the event is not known to be measurable and the Fubini step fails.  Fix: `Measurable (fun q : Phase × Phase × ℝ => M' q.1 q.2.1 q.2.2)` (true for the application: `shellTaylorCost` is a measurable function of all its arguments).
Proof: VT6-1 measurability, `fibre_principle`, `mixCopies_measurePreserving`, `positive_fibre_bound`.  [~15 lines] -/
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

end PartVT

/-! ## Part IP. `step_remaining_pairs` (IP3) and `B_integral_small` (IP4) -/

section PartIP

/-- Excluded pairs of IP3: both labels in the retained list, or `i` large with `j` in its component. -/
def excludedPair {N : ℕ} (tuning : StepTuning) (s : PhysicalStep N) (S : Finset (Fin N)) (i j : Fin N) : Prop :=
  (i ∈ S ∧ j ∈ S) ∨ (i ∈ largeLabels tuning (physical s) s.a s.b ∧ j ∈ componentLabels (physical s) s.a s.b (stepSide tuning N) i)

/-- The time slice (without the charge) of the remaining pairs, the integrand of `step_remaining_pairs`. -/
noncomputable def remSlice {N : ℕ} (χ : ℝ → ℝ) (tuning : StepTuning) (s : PhysicalStep N) (S : Finset (Fin N)) (u : ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (if excludedPair tuning s S i j then 0 else centredScore s.f (nearForce χ s.δ s.σ N) u (physical s u i) (physical s u j))

/-- (IP3-1) Centring algebra: for a SYMMETRIC `U` (`pairScore` is symmetric: both factors change sign under the swap, `K` odd),
`|centreKernel μ U z z'| ≤ |U z z'| + |∫ U z a dμ| + |∫ U z' a dμ| + |∫∫ U|`.  (`centreKernel` unfolds; `∫ U a z' = ∫ U z' a` by symmetry.)  [~12 lines] -/
theorem centre_kernel_split (μ : Measure Phase) (U : Phase → Phase → ℝ) (hU : ∀ z z', U z z' = U z' z) (z z' : Phase) :
    |centreKernel μ U z z'| ≤ |U z z'| + |∫ a, U z a ∂μ| + |∫ a, U z' a ∂μ| + |∫ a, ∫ b, U a b ∂μ ∂μ| := by
  sorry

/-- (IP3-2) Size of the near kernel `K = nearForce χ δ σ N` (from `coreForce_bound_proof`/`coreForce_norm_away` and `RadialCutoff`: `0 ≤ χ ≤ 1`, `χ = 1` on `[0,1]`, `χ = 0` on `[2,∞)`):
`‖K x‖ ≤ ‖x‖⁻²` for `x ≠ 0` (`‖coreForce x‖ = ‖x‖⁻²` for `‖x‖ ≥ core`; for `‖x‖ < core` it is `core⁻³ (‖x‖/core)^{-σ} ‖x‖ ≤ core⁻² (‖x‖/core)^{1-σ} ≤ ‖x‖⁻²`),
`K x = 0` for `‖x‖ > 2R`, `K x = coreForce x` for `‖x‖ ≤ R`, `K` odd and bounded by `core⁻²`.  [~30 lines] -/
theorem nearForce_facts (δ σ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hσ : 0 < σ) (hσ' : σ < 1) (N : ℕ) (hN : 1 ≤ N) :
    (∀ x : Pos, x ≠ 0 → ‖nearForce χ δ σ N x‖ ≤ (‖x‖^2)⁻¹) ∧ (∀ x : Pos, 2*radiusR δ N < ‖x‖ → nearForce χ δ σ N x = 0) ∧
    (∀ x : Pos, ‖x‖ ≤ radiusR δ N → nearForce χ δ σ N x = coreForce (coreRadius δ N) σ x) ∧
    (∀ x : Pos, ‖nearForce χ δ σ N x‖ ≤ (coreRadius δ N)⁻¹^2) := by
  sorry

/-- (IP3-3) Centring means of the pair score: with `μ = markLaw f t`, `t ∈ [0,T]` (so `t` is in the padded window), `K = nearForce`, `|score z - score z'| ≤ 2 Cs` (`field_score_derivatives`, `j = 0`):
`|∫ pairScore f K t z a dμ(a)| ≤ C R` for every `z`, and `|∫∫ pairScore| ≤ C R`, `R = radiusR δ N`.
Route: `|pairScore| ≤ 2 Cs ‖K(z.1 - a.1)‖ ≤ 2 Cs ‖z.1 - a.1‖⁻² 1[‖z.1-a.1‖ ≤ 2R]` (IP3-2); `∫ g(a.1) dμ(a) ≤ ‖ρ‖_∞ ∫ g` where `ρ` is the position marginal of `f t` (`repulsive_density_bounds`) and `∫_{‖y‖ ≤ 2R} ‖y‖⁻² dy = 8πR` (polar coordinates, or the dyadic bound `∫_{‖y‖≤r} ‖y‖⁻² ≤ C r`; library: `integral_rpow_...`/ball volume `ball_real_volume`);
the double mean follows from the single one (`|∫∫| ≤ sup_z |∫ U z a|`).  [~60 lines]
Edge: the integrand is not integrable in general only if `K` were singular: here it is bounded by `core⁻²`, so integrable. -/
theorem centring_means_bound (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) t z a ∂markLaw f t| ≤ C*radiusR δ N) ∧
      |∫ a, ∫ b, pairScore f (nearForce χ δ σ N) t a b ∂markLaw f t ∂markLaw f t| ≤ C*radiusR δ N := by
  sorry

/-- (IP3-4) NEW library lemma `exterior_row_short` (to be added to `Step/Exterior/Count.lean`; chief's decision 2): at ONE time `t`, for the product law, with `d = c₀ D`, `R = radiusR`,
for every label `i`: `charge N * ∑_{j ≠ i, d ≤ ‖x_i - x_j‖ ≤ 2R} ‖x_i - x_j‖⁻² ≤ C L^K (R + p D)`, with failure probability `≤ C exp(-a p)`.
Route (`ball_count_event`/`count_good_event`: at most `C (N r³ + p L^K)` labels in each ball of radius `r` around any `x_i`, uniformly in `i`): dyadic shells `r_k = 2^k d ≤ 2R`, `k ≤ log₂(2R/d) ≤ C L`;
shell `k` contributes `≤ q r_k⁻² · C (N r_k³ + p) = C (r_k + p/(N r_k²)) ≤ C (r_k + pD)` (`N⁻¹ d⁻² = D/c₀²`), sum `≤ C (R + L p D)`.  Use `pointwise_dyadic`, `neighbour_sum_bound` (library).  [~80 lines] -/
theorem exterior_row_short (δ σ T pad Cdata cdata a c₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ha : 0 < a) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ i : Fin N,
        charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ c₀*spacingD N ≤ ‖(Z i).1-(Z j).1‖ ∧ ‖(Z i).1-(Z j).1‖ ≤ 2*radiusR δ N),
          (‖(Z i).1-(Z j).1‖^2)⁻¹ ≤ C*logScale N^K*(radiusR δ N+likelihoodScale δ N*spacingD N) := by
  sorry

/-- (IP3-5) Correction 2026-12-24: ABSOLUTE form (sum of absolute values, needed by `slice_good_bad` on all times), hypothesis `1 ≤ N` added. Far pairs at ONE time: let `W : Config N` (the actual array at time `u`), `O ⊆ Fin N`, `d = c₀ D`, with the row property of IP3-4 for `W` (constant `Rrow`), `|score z - score z'| ≤ 2 Cs`, and the centring means `≤ Cc R`.
Then `|charge N * ∑_{i<j, (i ∈ O ∨ j ∈ O), d ≤ ‖x_ij‖} centredScore … (W i) (W j)| ≤ |O| (4 Cs Rrow + 8 Cc R)`.
Route: pairs with `i ∈ O` or `j ∈ O` (`i<j`) are at most pairs `(i', j')` with `i' ∈ O`, `j' ≠ i'` (each counted at most once from each side: factor `2` for `i ∈ O` and `j ∈ O`); `|centredScore| ≤ |pairScore| + 2 Cc R + Cc R` (IP3-1, IP3-3), `|pairScore| ≤ 2 Cs ‖K x‖ ≤ 2 Cs ‖x‖⁻² 1[‖x‖ ≤ 2R]` (IP3-2);
`charge N * ∑_j (…)` over `j` with `d ≤ ‖x_ij‖ ≤ 2R` is the row (IP3-4); the centring terms: `charge N * (N-1) ≤ 1`.  [~50 lines] -/
theorem far_slice_bound {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (u : ℝ) (W : Config N) (O : Finset (Fin N)) (d Cs Cc Rrow : ℝ)
    (hN : 1 ≤ N)
    (hCs : ∀ z z', ‖score f u z - score f u z'‖ ≤ 2*Cs) (hCs0 : 0 ≤ Cs)
    (hcent : (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) u z a ∂markLaw f u| ≤ Cc*radiusR δ N) ∧
      |∫ a, ∫ b, pairScore f (nearForce χ δ σ N) u a b ∂markLaw f u ∂markLaw f u| ≤ Cc*radiusR δ N)
    (hker : (∀ x : Pos, x ≠ 0 → ‖nearForce χ δ σ N x‖ ≤ (‖x‖^2)⁻¹) ∧
      (∀ x : Pos, 2*radiusR δ N < ‖x‖ → nearForce χ δ σ N x = 0))
    (hrow : ∀ i : Fin N, charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ d ≤ ‖(W i).1-(W j).1‖ ∧ ‖(W i).1-(W j).1‖ ≤ 2*radiusR δ N),
          (‖(W i).1-(W j).1‖^2)⁻¹ ≤ Rrow) (hd : 0 < d) :
    charge N * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if (i ∈ O ∨ j ∈ O) ∧ d ≤ ‖(W i).1-(W j).1‖ then |centredScore f (nearForce χ δ σ N) u (W i) (W j)| else 0) ≤
      (O.card:ℝ)*(4*Cs*Rrow+8*Cc*radiusR δ N) := by
  sorry

/-- (IP3-6) Near pairs of the remaining set, integrated over the step: for `s` with `GeometricStepOutput s S C₃ K₃` (last clause: for `i ∉ largeLabels`, with `J = componentLabels (physical s) a b d i`, `∫ ∑_{j<k ∈ J} F_jk (scatterS + pairSpeed) ≤ C₃ L^{K₃} (s² + sD)`),
`|charge N * ∫_{Icc a b} ∑_{i<j, ¬excluded, ‖x_ij‖ < d} centredScore …| ≤ (N - |S|) * C L^K (s² + sD)` (up to the centring terms, which are in IP3-5/IP3-7 when treated with all pairs; here the centring is ALSO needed for near pairs: `|centredScore| ≤ |pairScore| + 3 Cc R`, and the near pairs number `≤ |O| · (C L)` by the component size `≤ sizeC L` for small components, so their centring costs `|O| (C L)(q)(3 Cc R) D` which is `≪ p D R`).
Route: a near pair `(i,j)` (`‖x_ij‖ < d`) is in one component (`near_same_component`, as in BlockTestSplit LW2-2); if it is not excluded then `i ∉ largeLabels` (else `j ∈ componentLabels i` and it IS excluded), and `i ∈ O` or `j ∈ O`; the component `J = componentLabels i` is small
(`i ∉ largeLabels`: `componentSize ≤ sizeC L`) and meets `O`; at most `|O|` such components; `|charge N * pairScore| ≤ C F_ij (r + w) ≤ C (F_ij r + F_ij w) ≤ C (s² + F_ij w)` as in BlockTestSplit LW2-5(b) (`score` Lipschitz, `F r ≤ s²`);
`∑_{pairs of J} s²` is `≤ (sizeC L)² s² (b - a) ≤ C L² s² D`; the clause bounds `∫ ∑ F w`.  [~90 lines] -/
theorem near_slice_integral (δ σ T pad Cdata cdata Cc C₃ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (tuning : StepTuning) (ht : tuning.Valid) (K₃ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ → s.tuning = tuning → s.f = f →
      ∀ S : Finset (Fin N), GeometricStepOutput s S C₃ K₃ → s.b ≤ T → s.a ≤ s.b → s.b - s.a ≤ stepLength tuning N →
      (∀ t ∈ Icc s.a s.b, (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) t z a ∂markLaw f t| ≤ Cc*radiusR δ N)) →
        charge N * ∫ u in Icc s.a s.b, ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (if ¬ excludedPair tuning s S i j ∧ ‖(physical s u i).1-(physical s u j).1‖ < stepSide tuning N then
            |centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)| else 0) ≤
        ((N-S.card:ℕ):ℝ)*C*logScale N^K*((scatterS δ N)^2+scatterS δ N*spacingD N+spacingD N*radiusR δ N) := by
  sorry

/-- (IP3-7) Correction 2026-12-24 (haikuC45): the threshold `Rrow : ℕ → ℝ` depends on `N` (it tends to `0` in the application). Good times and exceptional times (library `transferred_tests` with `times = ∅`, the conclusion on the VOLUME of bad times): the test `A = {(t,Z) | ¬(row property of IP3-4 at (t,Z) with constant Rrow)}` is measurable (the row sum is a finite sum of
measurable functions of `Z`) and has probability `≤ exp(-a p)` at each deterministic `t ∈ [0,T]` (`exterior_row_short`, `a = B + 4`).  Conclusion: there is `G` with `SampleGood δ c C (productLaw f 0 N) G`, `G ⊆ goodInitial` and for `Z ∈ G`,
`volume {t ∈ Icc 0 (stopTime δ σ T B f Z) | ¬ rowGood t (physicalFlow t Z)} ≤ exp(-p)`.  [~40 lines; mainly the measurability of the row event] -/
theorem bad_row_times (δ σ T pad Cdata cdata B c₀ : ℝ) (Rrow : ℕ → ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      (∀ t ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood δ (B+4) 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ i : Fin N,
        charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ c₀*spacingD N ≤ ‖(Z i).1-(Z j).1‖ ∧ ‖(Z i).1-(Z j).1‖ ≤ 2*radiusR δ N),
          (‖(Z i).1-(Z j).1‖^2)⁻¹ ≤ Rrow N) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G,
        MeasureTheory.volume {t ∈ Icc 0 (stopTime δ σ T B f Z) | ¬ ∀ i : Fin N,
          charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ c₀*spacingD N ≤ ‖(particleFlow δ σ t Z i).1-(particleFlow δ σ t Z j).1‖ ∧
            ‖(particleFlow δ σ t Z i).1-(particleFlow δ σ t Z j).1‖ ≤ 2*radiusR δ N),
            (‖(particleFlow δ σ t Z i).1-(particleFlow δ σ t Z j).1‖^2)⁻¹ ≤ Rrow N} ≤ ENNReal.ofReal (Real.exp (-likelihoodScale δ N)) := by
  sorry

/-- (IP3-8) Crude bound (all arrays): `|charge N * remSlice| ≤ C N^2 q core⁻² ... `: precisely `|centredScore f K u z z'| ≤ 4 · 2 Cs core⁻²` (`‖K‖ ≤ core⁻²`, `|score| ≤ Cs`, centring terms are averages of `|pairScore|`),
so `|charge N * remSlice χ tuning s S u| ≤ N² q · 8 Cs core⁻² = 8 Cs N core⁻²`, polynomial in `N`: `≤ N^4` for `N ≥ N₀` (`core⁻² = N^{4/3 - 2δ}`).  [~25 lines] -/
theorem crude_slice_bound (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (tuning : StepTuning) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ s : PhysicalStep N, s.f = f → s.δ = δ → s.σ = σ → ∀ S : Finset (Fin N), ∀ u ∈ Icc 0 T,
      |charge N * remSlice χ tuning s S u| ≤ (N:ℝ)^4 := by
  sorry

/-- (IP3-9a) Good/bad split of a time integral (abstract real analysis, no estimate): let `g = gfar + gnear` on `Icc a b`, all three integrable on `Icc a b`, `Bd` measurable with `volume (Bd ∩ Icc a b) ≤ ofReal ε`,
`|gfar u| ≤ F` for `u ∉ Bd`, `|gfar u| ≤ Cr` for all `u` (crude bound).  Then `|∫_{Icc a b} g| ≤ (b - a) F + ε Cr + ∫_{Icc a b} |gnear|`.
Route: `∫ g = ∫ gfar + ∫ gnear` (`integral_add`, `setIntegral_congr_fun`), `|∫ gnear| ≤ ∫ |gnear|` (`abs_integral_le_integral_abs`), `∫ gfar = ∫_{Icc \\ Bd} gfar + ∫_{Icc ∩ Bd} gfar` (`integral_add_compl`-type split of the set), the first `≤ F (b-a)`, the second `≤ Cr * ε`.
The last term is the ABSOLUTE near integrand: IP3-6 bounds `∑ |centredScore|` pair by pair, which is how it is proved.  [~30 lines] -/
theorem slice_good_bad (a b : ℝ) (hab : a ≤ b) (g gfar gnear : ℝ → ℝ) (hsum : ∀ u ∈ Icc a b, g u = gfar u + gnear u)
    (hg : IntegrableOn g (Icc a b)) (hfar : IntegrableOn gfar (Icc a b)) (hnear : IntegrableOn gnear (Icc a b))
    (Bd : Set ℝ) (hBd : MeasurableSet Bd) (ε : ℝ) (hε : volume (Bd ∩ Icc a b) ≤ ENNReal.ofReal ε) (F Cr : ℝ) (hF : 0 ≤ F) (hCr : 0 ≤ Cr)
    (hε0 : 0 ≤ ε) (hgood : ∀ u ∈ Icc a b, u ∉ Bd → |gfar u| ≤ F) (hcrude : ∀ u ∈ Icc a b, |gfar u| ≤ Cr) :
    |∫ u in Icc a b, g u| ≤ (b-a)*F + ε*Cr + ∫ u in Icc a b, |gnear u| := by
  sorry

/-- (IP3-9b) Final exponents (real arithmetic): for all constants `Cadm, Cfar, Cn, Ccr ≥ 0`, `K : ℕ` there are `γ > 0` and `N₀` with, for `N ≥ N₀` (`D = N^{-1/3}`, `p = N^{1/6-δ/8}`, `R = N^{-1/6-δ/4}`, `s² = N^{-1/3-δ}`, `L = logScale N`):
`D (Cadm L^K p)(4 Cs Cfar L^K (R + p D) + 8 Cc R) + exp(-p) D N^4 + (N - |S|)-bounded near part`, written with `m = Cadm L^K p`:
`D*m*(Cfar*L^K*(R+p*D)) + exp(-p)*N^4 + m*(Cn*L^K*(s²+s*D+D*R)) ≤ D*p*N^{-γ}`.  Each term is `≤ D p N^{-γ'}` for `γ' < min(1/6 + δ/8 + ..., δ)`: `m(R+pD) = p L^{2K} N^{-1/6-δ/8}`, `m s² = p L^K D N^{-δ}`, `m s D = p L^K D N^{-1/6-δ/2}`, `m D R`, `exp(-p) N^4 ≤ D p N^{-1}` as `p = N^{1/6-δ/8} ≥ N^{1/12}` and `exp(-N^{1/12}) N^5 → 0` (`Real.exp` vs polynomial).  [~50 lines] -/
theorem remaining_exponents (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (Cadm Cfar Cn : ℝ) (hC : 0 ≤ Cadm ∧ 0 ≤ Cfar ∧ 0 ≤ Cn) (K : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      spacingD N*(Cadm*logScale N^K*likelihoodScale δ N)*(Cfar*logScale N^K*(radiusR δ N+likelihoodScale δ N*spacingD N)) +
        Real.exp (-likelihoodScale δ N)*(N:ℝ)^4 +
        (Cadm*logScale N^K*likelihoodScale δ N)*(Cn*logScale N^K*((scatterS δ N)^2+scatterS δ N*spacingD N+spacingD N*radiusR δ N)) ≤
      spacingD N*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  sorry

/-- (IP3) `step_remaining_pairs` (statement unchanged, no statement issue).  Proof: constants `(c₀, C₃, K₃)` given; `exterior_row_short` (IP3-4) with `a = B+4+meshPower`; `bad_row_times` (IP3-7) gives `G` (union over `≤ N^meshPower` steps is not needed: the exceptional-time conclusion is uniform in `t`);
`centring_means_bound` (IP3-3); then `remaining_pairs_assembly` (IP3-9) for each `Z ∈ G`, `ab ∈ steps`, `S`.  Order of constants: `Rrow` and `Cc, Cs` first, then `C, c, γ, K, N₀`.  [~20 lines] -/
theorem step_remaining_pairs (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (tuning : StepTuning) (ht : tuning.Valid) (B : ℝ) (hB : 0 < B) (meshPower : ℕ) (C₃ : ℝ) (K₃ : ℕ) :
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
      (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1 ≤ stepLength tuning N) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
        ∀ S : Finset (Fin N), GeometricStepOutput s S C₃ K₃ →
          |charge N * ∫ u in Icc s.a s.b, (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (if (i ∈ S ∧ j ∈ S) ∨ (i ∈ largeLabels tuning (physical s) s.a s.b ∧
                  j ∈ componentLabels (physical s) s.a s.b (stepSide tuning N) i) then 0 else
                centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)))| ≤
            spacingD N*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  sorry


/-- Good arrays for the `B`-sum at time `u`: every list `S` with at most `Cdel L^Kdel p` deletions has `|pairSum S B_u Y| ≤ p N^{-γ}`. -/
def goodB {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (γ Cdel : ℝ) (Kdel : ℕ) (u : ℝ) (Y : Config N) : Prop :=
  ∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
    |pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u) Y| ≤ likelihoodScale δ N*(N:ℝ)^(-γ)

/-- (IP4-1) Joint measurability of `(u, z, z') ↦ primitiveB f φ K N τ u z z'` and of `(u, Y) ↦ pairSum S (primitiveB … u) Y` (`K = nearForce χ δ σ N` continuous bounded): the integrand `(u, s, z, z') ↦ τ⁻¹ centredScore f K (u+s) (φ (u+s) u z) (φ (u+s) u z')` is jointly measurable
(`ReferenceFlow.joint_continuous`; `centredScore` is built from `score` (continuous on the window), `K` continuous and the `markLaw f t` integrals `∫ a, U z a` which are jointly measurable in `(t,z)` by `Measurable.lintegral_prod_right`/`StronglyMeasurable.integral_prod_right'` since `markLaw f t` has a density continuous in `(t,z)`);
integrate over `s ∈ Icc 0 τ` (`StronglyMeasurable.integral_prod_right`).  Only the window `u + τ ∈ paddedWindow` matters; extend by `0` outside.  [~70 lines] -/
theorem primitiveB_measurable (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Measurable (fun q : ℝ × Phase × Phase => primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) q.1 q.2.1 q.2.2) := by
  sorry

/-- (IP4-2) Law of the shifted array: for `a, u ∈ paddedWindow`, `(productLaw f a N).map (fun Y => fun i => φ u a (Y i)) = productLaw f u N`
(`TransportsReference.2 : (markLaw f a).map (φ u a) = markLaw f u`, `Measure.pi_map_pi` for the product of the coordinatewise maps, measurability of `φ u a` by continuity: `flow_slice_continuous`).  [~25 lines] -/
theorem shifted_array_law (T pad Cdata cdata : ℝ) (f : ℝ → Phase → ℝ) (hf : RepulsiveData T pad Cdata cdata f) (φ : ℝ → ℝ → Phase → Phase) (hφ : TransportsReference T pad f φ)
    (N : ℕ) (a u : ℝ) (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) :
    (productLaw f a N).map (fun Y : Config N => fun i => φ u a (Y i)) = productLaw f u N := by
  sorry

/-- (IP4-3) Fibre probability at one lag: for `u ∈ [0,T]`, the set `{Z' | ¬ goodB … u (φ u a ∘ Z')}` has `productLaw f a`-measure `≤ ofReal (C exp(-a' p))` where `(C, γ)` come from `canonical_primitive_test` (confidence `a'`, `Cdel`, `Kdel`: its `G` at time `u`
satisfies the last conclusion, i.e. `G ⊆ {Y | goodB … u Y}`) and `shifted_array_law` (the complement of `G` has `productLaw f u`-measure `≤ 1 * exp(-a' p)`, `SampleGood` with constant `1`).  [~30 lines] -/
theorem shifted_bad_prob (δ σ T pad Cdata cdata a' Cdel : ℝ) (Kdel : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha' : 0 < a') (hCdel : 0 < Cdel) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
        productLaw f a N {Z' | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))} ≤ ENNReal.ofReal (Real.exp (-a'*likelihoodScale δ N)) := by
  sorry

/-- (IP4-4) Fubini and Markov in the lag: for `a ∈ [0,T]` and `ℓ ≥ 0`, the set `Bad_a = {Z' | volume {u ∈ Icc a (min T (a+ℓ)) | ¬ goodB … u (φ u a ∘ Z')} > ofReal (ℓ exp(-p))}` is measurable and has
`productLaw f a`-measure `≤ ofReal (exp(-(a'-1) p))` provided every fibre has measure `≤ ofReal (exp(-a' p))` (IP4-3).
Route: the set `E = {(u,Z') | ¬ goodB … u (φ u a ∘ Z')}` is measurable (IP4-1 and the finitely many lists `S`: `goodB` is a finite intersection over `S ∈ Finset.univ`, each condition is measurable in `(u,Z')` through `(u,Y) ↦ pairSum S B_u Y`, `Y = φ u a ∘ Z'` jointly continuous);
`(volume.restrict I).prod (productLaw f a)` of `E` is `≤ ℓ exp(-a' p)` by `Measure.prod_apply`/Tonelli (`lintegral_prod_symm`); Markov (`meas_ge_le_lintegral_div` or `mul_meas_ge_le_lintegral`) for the section volume.  [~60 lines] -/
theorem bad_time_markov (δ σ T pad Cdata cdata a' Cdel γ ℓ : ℝ) (Kdel : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hℓ : 0 ≤ ℓ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a ∈ Icc 0 T,
        (∀ u ∈ Icc 0 T, productLaw f a N {Z' | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))} ≤ ENNReal.ofReal (Real.exp (-a'*likelihoodScale δ N))) →
        MeasurableSet {Z' : Config N | ENNReal.ofReal (ℓ*Real.exp (-likelihoodScale δ N)) <
            volume {u ∈ Icc a (min T (a+ℓ)) | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))}} ∧
        productLaw f a N {Z' : Config N | ENNReal.ofReal (ℓ*Real.exp (-likelihoodScale δ N)) <
            volume {u ∈ Icc a (min T (a+ℓ)) | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))}} ≤
          ENNReal.ofReal (Real.exp (-(a'-1)*likelihoodScale δ N)) := by
  sorry

/-- (IP4-5) Transfer to the actual array at the step starts: `transferred_tests` (`B`, confidence `a'-1 > B+3`, `K = meshPower`, `times = steps.image Prod.fst`, `A = {(t,Z') | t ∈ times ∧ Z' ∈ Bad_t}`; measurable as a finite union of products of a singleton and the measurable `Bad_t`;
its slice at `t ∈ Icc 0 T` has `productLaw f t`-measure `≤ exp(-(a'-1) p)` by IP4-4, and is empty for `t ∉ times`).  Conclusion: `G` with `SampleGood δ c C (productLaw f 0 N) G`, `G ⊆ goodInitial`, and for `Z ∈ G`, every step with `ab.1 ≤ stopTime`
(`ab.2 ≤ stopTime` implies it) has `particleFlow δ σ ab.1 Z ∉ Bad_{ab.1}`, i.e. the lag-volume of non-good `u` is `≤ ℓ exp(-p)`.  `ℓ = stepLength` serves for every step since `ab.2 - ab.1 ≤ stepLength` and `ab.2 ≤ T`.  [~50 lines] -/
theorem steps_bad_time_transfer (δ σ T pad Cdata cdata B a' Cdel γ : ℝ) (Kdel : ℕ) (meshPower : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) (ha' : B+4+meshPower < a') :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1 ≤ stepLength tuning N) →
      (∀ a ∈ Icc 0 T, ∀ u ∈ Icc 0 T, productLaw f a N {Z' | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))} ≤ ENNReal.ofReal (Real.exp (-a'*likelihoodScale δ N))) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        volume {u ∈ Icc ab.1 ab.2 | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u ab.1 (particleFlow δ σ ab.1 Z i))} ≤
          ENNReal.ofReal (stepLength tuning N*Real.exp (-likelihoodScale δ N)) := by
  sorry

/-- (IP4-6) Crude bound for every array and every list: for `N ≥ N₀`, `u ∈ [0,T]`, all `Y`, `S`: `|pairSum S (primitiveB … u) Y| ≤ N^2 * C logScale N * charge N /(coreRadius δ N * avgTau δ N) ≤ N^5`
(`near_primitive_crude`: `τ |B| ≤ C L q/core`; `S` has at most `N²` pairs; `core⁻¹ τ⁻¹ q L = N^{1+2/3-δ+1/6-δ/6-1}·L ≤ N^2`).  [~20 lines] -/
theorem crude_B_bound (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ u ∈ Icc 0 T, ∀ (Y : Config N) (S : Finset (Fin N)), |pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u) Y| ≤ (N:ℝ)^5 := by
  sorry

/-- (IP4-7) Per-step deterministic bound (no probability): for a step `ab` with `ℓ = ab.2 - ab.1 ≤ stepLength ≤ D` such that the volume of `{u ∈ Icc ab.1 ab.2 | ¬ goodB … u (…)}` is `≤ ofReal (ℓmax exp(-p))`, and `S` with at most `Cdel L^Kdel p` deletions,
`|∫_{ab.1}^{ab.2} pairSum S B_u (φ u ab.1 ∘ particleFlow ab.1 Z) du| ≤ D (p N^{-γ} + exp(-p) N^5)`.
Route: `intervalIntegral` of a bounded measurable function (IP4-1, `Y_u = φ u a ∘ flow a Z` continuous in `u`), split `Icc` into good and bad `u`; good: `≤ p N^{-γ} ℓ`; bad: `≤ N^5 · volume ≤ N^5 ℓmax e^{-p}` (IP4-6).  [~40 lines]
Edge: `ℓ = 0`. -/
theorem step_B_integral (δ σ T pad Cdata cdata γ Cdel ℓmax : ℝ) (Kdel : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hℓ : 0 ≤ ℓmax) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ ab : ℝ × ℝ, ab.1 ∈ Icc 0 T → ab.2 ∈ Icc ab.1 T → ab.2-ab.1 ≤ ℓmax →
      volume {u ∈ Icc ab.1 ab.2 | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u ab.1 (particleFlow δ σ ab.1 Z i))} ≤ ENNReal.ofReal (ℓmax*Real.exp (-likelihoodScale δ N)) →
      ∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
        |∫ u in ab.1..ab.2, pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u) (fun i => φ u ab.1 (particleFlow δ σ ab.1 Z i))| ≤
          ℓmax*(likelihoodScale δ N*(N:ℝ)^(-γ)+Real.exp (-likelihoodScale δ N)*(N:ℝ)^5) := by
  sorry

/-- (IP4) `B_integral_small` (statement unchanged, no statement issue).  CIRCULARITY CHECK of the constants: the deletion budget of the statement is `C L^1 p` where `C` is the SampleGood constant of the output; `canonical_primitive_test` needs `Cdel` first and returns `γ`.
Order: `C_tr, c` of `steps_bad_time_transfer` do NOT depend on `Cdel` (they depend on `δ σ T pad B a'` only), so put `C := max C_tr 1`, `Cdel := C`, `Kdel := 1`, then `γ` from `shifted_bad_prob`, then `N₀`.  Proof: `shifted_bad_prob`, `steps_bad_time_transfer` (`a' = B+5+meshPower`),
`step_B_integral` with `ℓmax = stepLength ≤ D`, and `exp(-p) N^5 ≤ p N^{-γ}` for large `N`.  [~30 lines] -/
theorem B_integral_small (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (tuning : StepTuning) (ht : tuning.Valid) (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
      (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1 ≤ stepLength tuning N) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        ∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ C*logScale N^1*likelihoodScale δ N →
          |∫ u in ab.1..ab.2, pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u)
            (fun i => φ u ab.1 (particleFlow δ σ ab.1 Z i))| ≤
              spacingD N*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  sorry

end PartIP

/-! ## Part RT. `pair_remainder_deterministic` (RT4): STATEMENT_ISSUE and the true part -/

section PartRT

/-- (RT4-1) Elementary properties of the Taylor cost `M w = U w (min w 1 * I + ann (min w 1))` (`shellTaylorCost`; `U ≥ 0`, `I = shellVisit ≥ 0`, `ann = shellAnnulus ≥ 0` monotone in its `w` argument because the indicator `|‖rel‖ - r| ≤ ball r w` grows with `w`, and `ann w ≤ I`:
the annulus integrand is the visit integrand times an indicator, `crossesCore` false gives `0`; the `mass/N` term of `I` is `≥ 0`): for `0 ≤ w ≤ w'`, `0 ≤ a, b`:
(a) `0 ≤ M w`; (b) `M w ≤ M w'`; (c) `M (a + b) ≤ M (2a) + M (2b)`; (d) `U w min(w,1) I ≤ M w`; (e) `M w ≤ 2 U w I`.
Route: unfold; integrals of nonnegative bounded measurable functions (`integral_mono`, integrability as in `visit_set_mass`); `(b) ⇒ (c)`: `M(a+b) ≤ M(2 max(a,b)) ≤ M(2a) + M(2b)` by (a).  [~50 lines] -/
theorem taylorCost_props (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (ball : ℝ) (hball : 0 ≤ ball) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase)
    (hU : 0 ≤ shellU δ N sh.r) (hI : 0 ≤ shellVisit δ N late sh.r ball φ t z z') (hr : 0 < sh.r) (hell : 0 < shellEll δ N late sh.r) :
    (∀ w, 0 ≤ w → 0 ≤ shellTaylorCost δ N late sh ball φ t z z' w) ∧
    (∀ w w', 0 ≤ w → w ≤ w' → shellTaylorCost δ N late sh ball φ t z z' w ≤ shellTaylorCost δ N late sh ball φ t z z' w') ∧
    (∀ a b, 0 ≤ a → 0 ≤ b → shellTaylorCost δ N late sh ball φ t z z' (a+b) ≤
      shellTaylorCost δ N late sh ball φ t z z' (2*a)+shellTaylorCost δ N late sh ball φ t z z' (2*b)) ∧
    (∀ w, 0 ≤ w → shellU δ N sh.r*w*min w 1*shellVisit δ N late sh.r ball φ t z z' ≤ shellTaylorCost δ N late sh ball φ t z z' w) ∧
    (∀ w, 0 ≤ w → shellTaylorCost δ N late sh ball φ t z z' w ≤ 2*shellU δ N sh.r*w*shellVisit δ N late sh.r ball φ t z z') := by
  sorry

/-- (RT4-2) The SMALL-increment case of `pair_remainder_deterministic` (this part of the paper statement is true and is a pure estimate): under the hypotheses of RT4 (`hbound`, `hgrad`, `hsmallTaylor`, `hell`, `hU`), if `(‖e‖+‖e'‖)/ell ≤ small`, `c.2 = 0 = c'.2`, `‖e - c.1‖ ≤ Rr`, `‖e' - c'.1‖ ≤ Rr'`, then
`|P(Y + Ue, Y' + Ue') - P(Y,Y') - g(Y,Y') c - g(Y',Y) c'| ≤ B (M(4‖c‖/ell) + M(4‖c'‖/ell)) + 5B (U/ell) I (Rr + Rr')` (`M = shellTaylorCost` of the pair `(Y,Y')`; the parent's `M` of `(Y',Y)` equals it by the symmetry of visit and annulus, `shellVisit_symm`):
Taylor (`hsmallTaylor`) gives `≤ B M(w₀)` with `w₀ = (‖e‖+‖e'‖)/ell ≤ (‖c‖+‖c'‖)/ell + (Rr+Rr')/ell`; `hgrad` and `‖g c‖` replaced: `|g (e - c.1)| ≤ ‖g‖ Rr ≤ B (U/ell) I Rr`; `M(a+b) ≤ M(2a) + M(2b)` and `M(2x) ≤ 4 U x I` (RT4-1 (e)) for the `Rr` part (this gives the factor `4B`), `M(2(‖c‖+‖c'‖)/ell) ≤ M(4‖c‖/ell) + M(4‖c'‖/ell)` by monotonicity (`2(x+y) ≤ 4 max`) and nonnegativity (RT4-1 (a),(b)).  [~50 lines] -/
theorem pair_remainder_small (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (ball B small : ℝ)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (hB : 0 < B) (hsmall : 0 < small) (hball : 0 ≤ ball) (hr : 0 < sh.r)
    (Y Y' : Phase)
    (hbound : 0 ≤ shellVisit δ N late sh.r ball φ t Y Y')
    (hgrad : ‖shellGradient δ N late sh f φ t Y Y'‖ ≤ B*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t Y Y' ∧
      ‖shellGradient δ N late sh f φ t Y' Y‖ ≤ B*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t Y Y')
    (hsmallTaylor : ∀ e e' : Phase, (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
      |shellPrimitive δ N late sh f φ t (Y+stepUnscale N e) (Y'+stepUnscale N e') - shellPrimitive δ N late sh f φ t Y Y' -
          shellGradient δ N late sh f φ t Y Y' e - shellGradient δ N late sh f φ t Y' Y e'| ≤
        B*shellTaylorCost δ N late sh ball φ t Y Y' ((‖e‖+‖e'‖)/shellEll δ N late sh.r))
    (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) :
    ∀ (e e' c c' : Phase) (Rr Rr' : ℝ), 0 ≤ Rr → 0 ≤ Rr' → ‖e-c‖ ≤ Rr → ‖e'-c'‖ ≤ Rr' → (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
      |shellPrimitive δ N late sh f φ t (Y+stepUnscale N e) (Y'+stepUnscale N e') - shellPrimitive δ N late sh f φ t Y Y' -
          shellGradient δ N late sh f φ t Y Y' c - shellGradient δ N late sh f φ t Y' Y c'| ≤
        B*(shellTaylorCost δ N late sh ball φ t Y Y' (4*‖c‖/shellEll δ N late sh.r)+shellTaylorCost δ N late sh ball φ t Y Y' (4*‖c'‖/shellEll δ N late sh.r))+
          (B+4*B)*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t Y Y'*(Rr+Rr') := by
  sorry

/- (RT4) The single-array `pair_remainder_deterministic` is false for large increments (dot P, auditor) and is withdrawn.  It is replaced by the two-array inequality
`pair_remainder_two_arrays` (`Restart/Rest/Step/PairRemainder.lean`, dot P), which follows the paper: forward test at `y`, backward test at `Z(b)`, errors compared by the bi-Lipschitz flow.
No question for the author is left. -/

end PartRT

end RepulsiveChaos.RestartTailSplit
