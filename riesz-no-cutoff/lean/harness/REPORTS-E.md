# Team E — disjoint blocks

## 2026-12-30 21:23 UTC

Started at main `168271cfa`. For Team B, import
`RieszChaos.ProofsB.SignCore.SglPath` for `RieszChaos.ProofsB.SgcPath α T g`.
It uses nonnegativity, mass, the classical equation, Schwartz bounds, positive
time and the field bounds. The base-profile constructor `sgl_path_of_base`
compiled and printed only propext, Classical.choice, Quot.sound. No heartbeat overrides.

| Job | Status |
| --- | --- |
| E-1 | Open, endpoint slices drafted |
| E-2 | Open, mixed derivative support drafted |
| E-3 | Open, local inverse cutoff |
| E-4 | Open, component counting |
| E-5 | Open, forest estimates |
| E-6 | Open, path interface and base constructor closed, trial conversion pending |

The skeleton is in progress. All six job hypotheses remain. The six writers
are Sol 6.2 medium in rotating groups of three due to the live thread cap.

## 21:26 UTC

E-3 closed the smooth scalar reciprocal and the cofactor inverse in
`SgdCutoff` and `SgdInverse`. The agreement is local on the open determinant
interval (1/2, 3/2), sufficient for derivatives. All ten axiom checks passed
in the isolated slot build. No heartbeat overrides. Weighted adjoints and
iteration are open. The audit identified that 200 labels alone do not
cover arbitrary fixed n. A connecting chain between two blocks can have
more intermediate vertices than the eight slots left by 64 triples. The
forest estimate will quantify over each fixed size before N.

## 21:32 UTC

E-2 closed initial external and omitted-partner mixed derivative vanishing
under the stated smoothness hypotheses in SgbSupport. E-4 closed G4 for a
finite family of components including singletons with extra labels in
SgpCounting. E-5 closed the lower bound and determinant for the reduced
incidence matrix in SgfIncidence. SgcNormalize proves the rescaling, using
max 1 (KΘ δ) to include zero or negative input bounds and δ = η/(r+1).
All axiom checks passed. No heartbeat overrides.

The auditor checked the six proposed interfaces. The mixed-offset case
retains the affine zero rows. Only positive-order path jets are bounded.
An order-64 derivative of a determinant uses order 65 of the map.
The velocity integral is essential to the visit price. On the Coulomb row
even W = 0 has spatial visit volume of order B(0)^3, larger than M.
The skeleton still needs all six inputs, SgcEndpointInput, SgcExternalInput,
SgcIBPInput, SgcAccountingInput, SgcForestInput, and SgcLawInput.

## 21:34 UTC

Merged main `0c3ab4cec` into the team branch. E-1 closed the scaled
endpoint map, diagonal differential on each slice, and the affine
zero-offset formula in SgaEndpoint. E-6 closed boundedness and Lipschitz
continuity of the generating field directly from classical and Schwartz
hypotheses in SglField, splitting the convolution into an integrable near
kernel and a Lipschitz far kernel. No positivity or score was used.
No heartbeat overrides, all axiom checks passed. Job status otherwise unchanged.

## 2026-12-31 06:01 UTC — J3a first report

The chief reports the sign lemma closed. This entry follows the 05:23 reassignment.
Here are the proposed signatures, pending compilation. All new modules are in
`RieszChaos.ProofsB.PolySymbol`, namespace `RieszChaos.ProofsB`. Take the law from
a mixture trial D. The estimates up to radius selection are independent of
D.a and work on an initial score trial, before constructing the truncated trial.
Uniformity in the outer estimate requires a common polynomial difference bound
for the symbol family. The scalar phase cutoff preserves such a bound for
every radius. The telescope requires only measurability and growth at its own N.

The law-free helper lemmas remain unchanged, including `cut_symbol_diagonal`,
`cut_symbol_center_sub`, `cut_symbol_pair_L1` and `cut_symbol_reg_point`.
The auditor confirmed that the existing small-scale witness already takes any
trial. Its hypotheses are E8a for D and E8b, plus the Coulomb row equality.
We reuse this exact declaration from `OrdMicro/OrdSymbolSmall`.

```lean
-- OrdSymbolSmall
theorem ord_symbol_small_witness (D : CutTrial)
    (hr : D.row = scalesRowCoulomb) (ha : ord_E8a_at D) (h8b : cut_E8b) :
    ∃ P, cut_symbol_small_data D P

-- PseWeight
theorem pse_polynomial_weight (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ s ∈ profileTimeInterval D.T, ∀ z : Phase,
      ENNReal.ofReal (D.F N s z * japaneseBracket z ^ k) ≤ cut_chart_weight C (velocity z)

-- PseRows
theorem pse_symbol_meas {a : ℝ → Phase → Pos} {s : ℝ} (ha : Measurable (a s)) :
    Measurable (Function.uncurry (symbolKernel 2 a s))

theorem pse_symbol_rows (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hN : 1 ≤ N)
    {a : ℝ → Phase → Pos} {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ t ∈ profileTimeInterval D.T, Measurable (a t))
    (hSym : ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖a t z - a t w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k)
    {s : ℝ} (hs : s ∈ profileTimeInterval D.T) :
    let μ := vlasovMeasure (D.F N) s
    (∀ z, Integrable (symbolKernel 2 a s z) μ) ∧
    Integrable (Function.uncurry (symbolKernel 2 a s)) (μ.prod μ)

-- PseReg
theorem pse_symbol_reg_meas {a : ℝ → Phase → Pos} {s : ℝ} (ha : Measurable (a s))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    Measurable (Function.uncurry (cut_symbol_reg a χ R s))

theorem pse_symbol_reg_rows (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hN : 1 ≤ N)
    {a : ℝ → Phase → Pos} {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ t ∈ profileTimeInterval D.T, Measurable (a t))
    (hSym : ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖a t z - a t w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {s : ℝ} (hs : s ∈ profileTimeInterval D.T) :
    let μ := vlasovMeasure (D.F N) s
    (∀ z, Integrable (cut_symbol_reg a χ R s z) μ) ∧
    Integrable (Function.uncurry (cut_symbol_reg a χ R s)) (μ.prod μ)

-- PseSecond
theorem pse_symbol_reg_second (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {k : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ a : ℝ → Phase → Pos,
      (∀ s ∈ profileTimeInterval D.T, ∀ z w : Phase,
        ‖a s z - a s w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k) →
      ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ s ∈ profileTimeInterval D.T, ∀ z,
        (∫⁻ w, ENNReal.ofReal (cut_symbol_reg a χ R s z w ^ 2)
          ∂vlasovMeasure (D.F N) s) ≤
          ENNReal.ofReal ((A * R ^ (-(1 : ℝ) / 2)) ^ 2 * (japaneseBracket z ^ k) ^ 2)

-- PseProduct
theorem pse_symbol_product (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval D.T, ∀ N : ℕ, 1 ≤ N →
    [IsProbabilityMeasure (vlasovMeasure (D.F N) s)] → ∀ K : Phase → Phase → ℝ,
      (∀ z w, K z w = K w z) → Measurable (Function.uncurry K) →
      ∀ B : ℝ, 0 ≤ B → (∀ z w, |K z w| ≤ B * japaneseBracket z ^ k * japaneseBracket w ^ k) →
      let μ := vlasovMeasure (D.F N) s
      let Q := pairKernelAverage (N := N) (separatelyCentredKernel μ K)
      ((∀ z, Integrable (K z) μ) ∧ Integrable (Function.uncurry K) (μ.prod μ)) ∧
      Integrable Q (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s Q ≤ C*B

-- PseTailPair
theorem pse_symbol_tail_pair (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ : ℝ} (hτ : 0 < τ) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T,
    [IsProbabilityMeasure (vlasovMeasure (D.F N) s)] → ∀ q ∈ cut_coul_midpoint_window,
      let R := (expScalesCoulomb q).r N
      let b := mthree_truncated_symbol χ ((N:ℝ)^τ) a
      let L := fun Z : Config N => pairKernelAverage (cut_mid_Q D.T (D.F N) a χ R s) Z -
        pairKernelAverage (cut_mid_Q D.T (D.F N) b χ R s) Z
      Integrable L (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s L ≤ C*(N:ℝ)^(-A)

-- PseDiagonal
theorem pse_symbol_precision_eventually (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (m : ℕ) :
    ∀ᶠ N in atTop, ∃ R, cut_symbol_precision D.T (D.F N) a χ m N R

-- PseRadius
theorem pse_symbol_radius (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ R : ℕ → ℝ, (∀ N, 1 ≤ R N) ∧
    (∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j (mthree_truncated_symbol χ (R N) a t) z‖ ≤ (N:ℝ)^ε) ∧
    (∀ A : ℝ, ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      [IsProbabilityMeasure (vlasovMeasure (D.F N) t)] → ∀ q ∈ cut_coul_midpoint_window,
      let r := (expScalesCoulomb q).r N
      let b := mthree_truncated_symbol χ (R N) a
      let L := fun Z : Config N => pairKernelAverage (cut_mid_Q D.T (D.F N) a χ r t) Z -
        pairKernelAverage (cut_mid_Q D.T (D.F N) b χ r t) Z
      Integrable L (productLaw (D.F N) t N) ∧ configL1Norm (D.F N) t L ≤ (N:ℝ)^(-A))

-- PseTelescope
theorem pse_symbol_telescope (D : CutTrial) (hα : D.α = 2) (hr : D.row = scalesRowCoulomb)
    {N : ℕ} (hN : 1 ≤ N) (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ t ∈ profileTimeInterval D.T, Measurable (D.a N t))
    (hSym : ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖D.a N t z - D.a N t w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k)
    {s : ℝ} (hs : s ∈ profileTimeInterval D.T)
    (z w : Phase) :
    cut_symbol_full D N s z w =
      cut_symbol_shell_kernel D N s z w + cut_small D N s z w + cut_symbol_outer D N s z w

-- PseOuter
theorem pse_symbol_outer_bound (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, Measurable (D.a N t))
    (hSym : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖D.a N t z - D.a N t w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k) :
    cut_symbol_outer_data D
```

We are also checking the error from undoing the truncation in the full
centred kernel, so the law transfer can use the original polynomial symbol.

## 06:04 UTC — J3a centring and cutoff

The first norm of a centred symmetric kernel is at most four times its
raw first norm (`pse_center_first`). The polynomial difference bound for
the truncated symbol is uniform in every radius (`pse_difference_bound`,
`pse_truncated_growth`). These three proofs passed an isolated slot check
using the original definitions and centring lemma. Only propext,
Classical.choice and Quot.sound appeared, with no heartbeat overrides.
Full module verification is queued behind the cold dependency build.

## 06:08 UTC — J3a proofs and joint radius

All announced proofs are written. In a temporary Lean test the 20 new
theorems passed with the original definitions and explicit hypotheses for
the library lemmas. All 20 axiom checks there returned only propext,
Classical.choice and Quot.sound. This is a preliminary check. The cold
build against the actual imports is still running.

| Job | Status |
| --- | --- |
| Rows, Reg, Second, Outer, Telescope | Proofs supplied for the varying law and symbol |
| Product, TailPair, Diagonal, Radius | Proofs supplied for the varying law |
| OrdSymbolSmall | Reuse `ord_symbol_small_witness` with `ord_E8a_at D` and `cut_E8b` |
| Full singular tail | Added `pse_symbol_first`, `pse_full_tail`, `pse_joint_precision`, `pse_joint_radius` |
| Truncated symbol | `pse_truncated_trial` gives outer data and the three-term identity at every positive N |

For J2 use `pse_joint_radius D hmix ha D.hχ` on a seed mixture trial.
It gives one R with R ≥ 1, the jet part of `cut_symbol_slow`, the shell
estimate, and also the same arbitrary-power first-norm estimate for
`pse_full_error` (full centred kernels, original minus truncated).
Preserve the law, cutoff and time interval in the trial using that R.
The singular first-moment bound costs a factor N for the pair average
and a factor four for centring. The tail with exponent A+1 absorbs N.
There is no positive lower bound on the profile in these arguments.

Local heartbeat caps are Rows 630000, Second 680000, Outer 540000,
Telescope 520000, Product 490000, TailPair 670000 and FullTail 640000.

## 06:11 UTC — J3a assembly for J3b

`PseAssemble.lean` exports `pse_symbol_assemble`. Given the mixture trial
with the truncation identity, pass the full tail bound at exponent 0
from `pse_joint_radius`, the trial midpoint data, and the two projections
`hU.regular`, `hU.error` of the existing small-scale witness. The result
`pse_symbol_at D.T D.F a D.S` uses the original symbol a and the varying
sampling law. It includes measurability, transport differentiability,
boundedness and MicroIntegrable at every N (including zero), and the
eventual error estimate. `pse_restore` costs at most one in the scaled
error. The midpoint and small-scale data remain explicit inputs.
This does not require changing the history or locality statements.

Preliminary Lean checks against explicit library hypotheses passed for
all 23 theorems, with the three allowed axioms only. Additional local
heartbeat cap 780000 for assembly. The cold build is still running.

## 2026-12-31 06:57 UTC — J3a closed against actual imports

Verified the Team E tree at `dfc57b0f2`, based on `97cc94517`. The full
build through `bash harness/leanslot.sh lake build RieszChaos.ProofsB.PolySymbol.PseAssemble`
completed successfully (20280 Lake jobs). All 16 Pse modules built.
The five requested theorem statements are unchanged. No repair was needed.
The only Team E linter finding is redundant tactic sequencing at
`PseFullTail.lean:79`. The clash checker and git diff checks passed.

All 23 new theorems have a corresponding `#print axioms` result in the
actual build. Each result is exactly `[propext, Classical.choice, Quot.sound]`.
The following table lists all 23 by module, omitting the common `pse_` prefix.

| Module | Checked theorems | Status |
| --- | --- | --- |
| PseWeight | polynomial_weight | Closed |
| PseRows | symbol_meas, symbol_first, symbol_rows | Closed |
| PseReg | symbol_reg_meas, symbol_reg_rows | Closed |
| PseSecond | symbol_reg_second | Closed |
| PseProduct | symbol_product | Closed |
| PseTailPair | symbol_tail_pair | Closed |
| PseCenter | center_first | Closed |
| PseGrowth | difference_bound, truncated_growth | Closed |
| PseFullTail | full_tail | Closed |
| PseDiagonal | joint_precision, symbol_precision_eventually | Closed |
| PseRadius | joint_radius, symbol_radius | Closed |
| PseTelescope | symbol_telescope | Closed |
| PseOuter | symbol_outer_bound | Closed |
| PseTruncated | truncated_trial | Closed |
| PseRestore | bare, restore | Closed |
| PseAssemble | symbol_assemble | Proved from the stated trial, truncation, midpoint and small-scale inputs |

The existing `ord_symbol_small_witness` takes arbitrary trials with the
Coulomb row, `ord_E8a_at D` and `cut_E8b`. Its two output projections
provide the small-scale arguments to the assembly. The midpoint argument
is `cut_symbol_mid_data D M`. The error hypothesis comes from
`pse_joint_radius` at zero. No open J3a job remains. Per the 06:21 order,
J3b and final application of these results belong to the chief's writers.

The old sign skeleton is superseded. Main's `SgmClosed.lean` supplies
`cut_signed_all D` and `cut_sign_input_closed` with no remaining sign
inputs. No mathematical contradiction was found in J3a.
