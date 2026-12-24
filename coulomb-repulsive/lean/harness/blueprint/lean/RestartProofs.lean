import RepulsiveChaos.Restart.Assembly

/-!
# Blueprint statements for `Restart/Shells.lean`, `Restart/Variations.lean`, `Restart/Assembly.lean`

Statements only (`sorry` proofs).  Proof routes, sizes, truth check and the order of coding are in
`harness/blueprint/RESTART-PROOFS.md`.  The file imports the library, so every definition is the library one.
A lemma named `*_assembly` restates a library theorem exactly (proved from the pieces in the md); all other lemmas are new.

Library results used (all proved unless noted): `shell_Q_sup`, `shell_centred_pt`, `shell_row_bound'` (ShellProof), `characteristic_visit`,
`primitive_transport`, `primitive_product_test` (Average), `pcCut/pcW/pcPiece/pc_decomp/pcW_zero_small/pcW_zero_large` (ProductTestProof),
`omit_rows`, `disjoint_tuple_test`, `two_time_mass`, `conditional_signed_test`, `conditional_nonnegative_test`, `bad_colour_fraction`,
`repulsive_position_mass`, `outer_global_joint_C1`, `outer_global_velocity_derivatives`, `transferred_tests`, `likelihood_transfer` (Stop),
`coreForce_secant_proof` (Infra.Flow.Core), `kernelConv_C2_holder` (CoulombCutoff, Part A).
Still open in the library and used: `geometric_step_tests`, `short_step_comparison`, `relative_pair_comparison` (task STEP-REST).

Quantifier convention: all constants `∃ C γ K N₀ ...` precede `f φ N t a b sh Z S ...`.  `ShellSetting` is a blueprint abbreviation.
-/

namespace RepulsiveChaos.RestartProofs

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- Standing data of the shell lemmas (a blueprint abbreviation, unfold it). -/
structure ShellSetting (δ σ T pad Cdata cdata Csh : ℝ) (N : ℕ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (sh : RestartShell) : Prop where
  two_le : 2 ≤ N
  data : RepulsiveData T pad Cdata cdata f
  flow : TransportsReference T pad f φ
  time : t ∈ Icc 0 T
  valid : sh.Valid δ σ N Csh

/-- Output of RD1: the dyadic radii `2^j ε`, `0 ≤ j ≤ M`, with `2^M ε = 2R`, `ε ∈ [N^{-5}, 2N^{-5})` and the core radius in
`[2^m ε, 2^{m+1} ε)`. -/
structure DyadicData (δ : ℝ) (N M m : ℕ) (ε : ℝ) : Prop where
  m_pos : 1 ≤ m
  gap : m + 2 ≤ M
  eps_pos : 0 < ε
  eps_low : (N:ℝ)^(-5:ℝ) ≤ ε
  eps_high : ε < 2*(N:ℝ)^(-5:ℝ)
  top : (2:ℝ)^M * ε = 2*radiusR δ N
  core_low : (2:ℝ)^m*ε ≤ coreRadius δ N
  core_high : coreRadius δ N < (2:ℝ)^(m+1)*ε

/-- The `j`-th dyadic piece of `nearForce`: `pcW j · χ(|x|/R) · coreForce`. -/
noncomputable def nearPiece (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ) (ε : ℝ) (j : ℕ) : Pos → Pos :=
  pcPiece χ ε (fun x => χ (‖x‖/radiusR δ N)) (coreForce (coreRadius δ N) σ) j

/-! ## Part RD. `restart_shell_decompose` -/

section PartRD

/-- (RD1) Arithmetic of the dyadic radii.  `M = ⌊log₂(2 R N⁵)⌋`, `ε = 2R/2^M`, `m = ⌊log₂(core/ε)⌋`;
`1 ≤ m`, `m+2 ≤ M` since `core ≤ R/2` and `core ≥ 4 N^{-5}` for `N ≥ N₀`; `M ≤ 9 log(2N)` since `2 R N⁵ ≤ 2 N^5`
and `5 log₂ N + 1 ≤ 9 log(2N)`.  Use `Nat.floor_le`, `Nat.lt_floor_add_one`, `Real.rpow_natCast`, `Real.logb`. -/
theorem restart_dyadic_params (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∃ (M m : ℕ) (ε : ℝ),
      DyadicData δ N M m ε ∧ (M:ℝ) ≤ 9*logScale N := by
  sorry

/-- (RD2) The radial plateau profile `x ↦ χ(|x|/ρ)` is smooth (constant near `0`) with `ρ^{-n}` derivative bounds, `n ≤ 2`.
Chain rule for `‖·‖` away from `0` (`contDiffAt_norm`, `norm_iteratedFDeriv_comp_le` or the explicit formulas for `n = 1,2`);
the derivatives vanish for `|x| ≤ ρ`, and for `|x| ≥ ρ` one has `|x|^{-k} ≤ ρ^{-k}`. -/
theorem radial_profile_bounds {χ : ℝ → ℝ} (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ContDiff ℝ 2 (fun x : Pos => χ (‖x‖/ρ)) ∧
      ∀ n : ℕ, n ≤ 2 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ n (fun x : Pos => χ (‖x‖/ρ)) x‖ ≤ C/ρ^n := by
  sorry

/-- (RD3) Homogeneity: `coreForce ε σ x = ε^{-2} coreForce 1 σ (x/ε)` (unfold the three branches; `Real.rpow_neg`, `rpow_natCast`). -/
theorem coreForce_scaling (ε σ : ℝ) (hε : 0 < ε) (x : Pos) :
    coreForce ε σ x = (ε^(-2:ℝ)) • coreForce 1 σ (ε⁻¹ • x) := by
  sorry

/-- (RD4a) Unit-scale inner branch: smooth on `0 < |x| < 1` with `|∂ⁿ| ≤ C |x|^{1-σ-n}`, `n ≤ 2`
(`radial_deriv`-type formula of `core_inner_derivative_proof`: `x ↦ c |x|^{-σ} x`; differentiate twice by `HasFDerivAt` of `‖x‖^p`). -/
theorem coreForce_unit_inner_bounds (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ContDiffOn ℝ 2 (coreForce 1 σ) {x : Pos | 0 < ‖x‖ ∧ ‖x‖ < 1} ∧
      ∀ n : ℕ, n ≤ 2 → ∀ x : Pos, 0 < ‖x‖ → ‖x‖ < 1 →
        ‖iteratedFDeriv ℝ n (coreForce 1 σ) x‖ ≤ C*‖x‖^((1:ℝ)-σ-n) := by
  sorry

/-- (RD4b) Unit-scale outer branch: `x ↦ x/|x|³` is smooth on `|x| > 1` with `|∂ⁿ| ≤ C |x|^{-2-n}`. -/
theorem coreForce_unit_outer_bounds (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ContDiffOn ℝ 2 (coreForce 1 σ) {x : Pos | 1 < ‖x‖} ∧
      ∀ n : ℕ, n ≤ 2 → ∀ x : Pos, 1 < ‖x‖ →
        ‖iteratedFDeriv ℝ n (coreForce 1 σ) x‖ ≤ C*‖x‖^(-(2:ℝ)-n) := by
  sorry

/-- (RD5) A continuous map that is `C¹` off the sphere `|x| = c` with `‖Dk‖ ≤ B` there is `B`-Lipschitz.
Density: for `x,y` with the open segment avoiding the sphere use `Convex`-mean value on the segment; in general perturb `x` by a small
generic vector (the set of directions whose segment meets the sphere in a tangency is null) and pass to the limit by continuity. [R: 120 lines] -/
theorem lipschitz_off_sphere {k : Pos → Pos} {c B : ℝ} (hk : Continuous k)
    (hd : ∀ x : Pos, ‖x‖ ≠ c → DifferentiableAt ℝ k x) (hB : ∀ x : Pos, ‖x‖ ≠ c → ‖fderiv ℝ k x‖ ≤ B) :
    ∀ x y : Pos, ‖k x - k y‖ ≤ B*‖x-y‖ := by
  sorry

/-- (RD6) Exact identity `nearForce = Σ_{j ≤ M} nearPiece j` (`pc_decomp` with `τ = R`, `2R = 2^M ε`; `χ(|x|/R) = 0` for `|x| ≥ 2R`). -/
theorem nearForce_pieces {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {δ σ : ℝ} {N M m : ℕ} {ε : ℝ}
    (hd : DyadicData δ N M m ε) (x : Pos) :
    nearForce χ δ σ N x = ∑ j ∈ Finset.range (M+1), nearPiece χ δ σ N ε j x := by
  sorry

/-- (RD7) The pieces below the interface (`1 ≤ j ≤ m-1`, radius `r_j = 2^{j-1} ε`) are valid non-crossing shells.
`nearPiece j = pcW j · χ(|x|/R) · F_in` everywhere, with `F_in = coreForce` inner branch extended off the ball
(`pcW j = 0` for `|x| ≥ 2^j ε ≤ core`), hence smooth on `Pos` (zero for `|x| ≤ r_j`); derivatives by Leibniz
(`ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear`) from RD2, RD4a, `coreForce_scaling`; global Lipschitz from the derivative bound. -/
theorem lower_piece_valid {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (δ σ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (M m : ℕ) (ε : ℝ), DyadicData δ N M m ε →
      ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
        (⟨(2:ℝ)^(j-1)*ε, nearPiece χ δ σ N ε j, false⟩ : RestartShell).Valid δ σ N C := by
  sorry

/-- (RD8) The pieces above the interface (`m+2 ≤ j ≤ M`) are valid non-crossing shells (`F_out = x/|x|³`, `pcW j = 0` for `|x| ≤ 2^{j-1} ε ≥ 2^{m+1} ε > core`;
`max r core = r` since `r_j ≥ 2^{m+1} ε > core`); the top piece has `r_M = R`. -/
theorem upper_piece_valid {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (δ σ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (M m : ℕ) (ε : ℝ), DyadicData δ N M m ε →
      ∀ j : ℕ, m + 2 ≤ j → j ≤ M →
        (⟨(2:ℝ)^(j-1)*ε, nearPiece χ δ σ N ε j, false⟩ : RestartShell).Valid δ σ N C := by
  sorry

/-- (RD9) The merged interface shell `nearPiece m + nearPiece (m+1)` with `r = core`, `crossesCore = true`: support in `(core/4, 4 core)` since
`core ∈ [2^m ε, 2^{m+1} ε)`; `ContDiffOn` off the sphere; derivative bounds both sides; global Lipschitz by RD5 (`‖Dk‖ ≤ C/(core·core²)`). -/
theorem interface_shell_valid {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (δ σ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (M m : ℕ) (ε : ℝ), DyadicData δ N M m ε →
      (⟨coreRadius δ N, fun x => nearPiece χ δ σ N ε m x + nearPiece χ δ σ N ε (m+1) x, true⟩ :
        RestartShell).Valid δ σ N C := by
  sorry

/-- (RD10) The residual piece `nearPiece 0 = χ(|x|/ε) · χ(|x|/R) coreForce` is continuous, odd, supported in `|x| ≤ 2ε < 4 N^{-5}`
and bounded by `core^{-2}` (`‖coreForce core σ x‖ ≤ core^{-2}`: `coreForce_bound_proof`). -/
theorem residual_piece_props {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (δ σ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (M m : ℕ) (ε : ℝ), DyadicData δ N M m ε →
      Continuous (nearPiece χ δ σ N ε 0) ∧ (∀ x, nearPiece χ δ σ N ε 0 (-x) = -nearPiece χ δ σ N ε 0 x) ∧
      (∀ x : Pos, 4*(N:ℝ)^(-5:ℝ) < ‖x‖ → nearPiece χ δ σ N ε 0 x = 0) ∧
      (∀ x : Pos, ‖nearPiece χ δ σ N ε 0 x‖ ≤ C*(coreRadius δ N)^(-2:ℝ)) := by
  sorry

/-- (RD11) Assembly of `restart_shell_decompose`: `m_shells = M - 1`, enumerate the shells `j ∈ {1..M} \ {m+1}` with `j = m` replaced by the interface shell
(`Fin (M-1)` re-indexing with `Finset.sum` over `range`, `Finset.sum_range_succ`), `K₀ = nearPiece 0`, `(M-1) ≤ 9 logScale N`;
take `C` the maximum of RD7–RD10 and `1`. -/
theorem restart_shell_decompose_assembly (δ σ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ m : ℕ, (m:ℝ) ≤ C*logScale N ∧
      ∃ sh : Fin m → RestartShell, (∀ k, (sh k).Valid δ σ N C) ∧
        ∃ K₀ : Pos → Pos, Continuous K₀ ∧
          (∀ x, K₀ (-x) = -K₀ x) ∧
          (∀ x, 4*(N:ℝ)^(-5:ℝ) < ‖x‖ → K₀ x=0) ∧
          (∀ x, ‖K₀ x‖ ≤ C*(coreRadius δ N)^(-2:ℝ)) ∧
          (∀ x, nearForce χ δ σ N x = K₀ x+∑ k, (sh k).kernel x) := by
  sorry

end PartRD

/-! ## Part TB. `primitive_tiny_ball` -/

section PartTB

/-- (TB1) Pointwise bound of the primitive for ANY odd kernel supported in the ball `4r` and bounded by `κ` (`shell_Q_sup` with `Cball = 4`,
`CK = κ r²`, `w u = 1 - u/τ`, the visit bound of `characteristic_visit`; the row term `3 shellD τ = O(κ r³ τ) ≤ O(κ r)` since `r² τ ≤ 1`).
No `+1` slack: do NOT use `primitive_shell_bounds` (its constant contains `+ 1`, which gives `q/r` instead of `q κ r`). -/
theorem tiny_ball_pair_sup (T pad Cdata cdata : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t τ r : ℝ, averagingWindow T pad τ t → τ ≤ τ₀ → 0 < r → r ≤ τ →
      ∀ κ : ℝ, 0 ≤ κ → ∀ K : Pos → Pos, (∀ x, K (-x) = -K x) → (∀ x : Pos, 4*r < ‖x‖ → K x = 0) →
      (∀ x, ‖K x‖ ≤ κ) → ∀ N : ℕ, 1 ≤ N → ∀ z z' : Phase,
        |primitiveP f φ K N τ t z z'| ≤ C*charge N*κ*r := by
  sorry

/-- (TB2) Exponent arithmetic: `N² · q · core^{-2} · N^{-5} ≤ p D N^{-1}` for `N ≥ N₀`
(`N^{2-1+4/3-2δ-5} = N^{-8/3-2δ}` against `N^{1/6-δ/8-1/3-1}`; `Real.rpow_add`, `Real.rpow_le_rpow_of_exponent_le`). -/
theorem tiny_ball_arith (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N:ℝ)^2*(charge N*(coreRadius δ N)^(-2:ℝ)*(N:ℝ)^(-5:ℝ)) ≤
        likelihoodScale δ N*spacingD N*(N:ℝ)^(-1:ℝ) := by
  sorry

/-- (TB3) Averaging window and size: for `N ≥ N₀`, `0 < N^{-5} ≤ avgTau ≤ τ₀`, and `averagingWindow T pad (avgTau δ N) t` for `t ∈ [0,T]`
(already inside `primitive_product_test`; extract as a lemma). -/
theorem avgTau_window (δ T pad τ₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hpad : 0 < pad) (hτ : 0 < τ₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → avgTau δ N ≤ τ₀ ∧ (N:ℝ)^(-5:ℝ) ≤ avgTau δ N ∧
      ∀ t ∈ Icc (0:ℝ) T, averagingWindow T pad (avgTau δ N) t := by
  sorry

/-- (TB4) Assembly of `primitive_tiny_ball`: `r = N^{-5}`, `κ = Csh core^{-2}`, TB1 for each ordered pair, at most `N²/2` pairs of `S`,
TB2 with `γ = 1`, `C` the TB1 constant times `Csh`. -/
theorem primitive_tiny_ball_assembly (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∀ K₀ : Pos → Pos,
    Continuous K₀ → (∀ x, K₀ (-x) = -K₀ x) →
    (∀ x, 4*(N:ℝ)^(-5:ℝ) < ‖x‖ → K₀ x=0) →
    (∀ x, ‖K₀ x‖ ≤ Csh*(coreRadius δ N)^(-2:ℝ)) →
    ∀ Z : Config N, ∀ S : Finset (Fin N),
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
        |primitiveP f φ K₀ N (avgTau δ N) t (Z i) (Z j)|) ≤
          C*likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ) := by
  sorry

end PartTB

/-! ## Part ST. `shell_taylor` -/

section PartST

/-- (ST0) PREREQUISITE (missing from the library): the reference field is `C²`.  `RepulsiveData.field_score_derivatives` only bounds
`iteratedFDeriv ℝ j (E f t)`, which is the junk value `0` for non-differentiable `E`; so `‖D²E‖ ≤ C` is meaningful only after this lemma.
Route: `E f t = kernelConv 1 (spatialDensity f t)` (`selfField_eq_kernelConv`); `spatialDensity f t ∈ C²` with bounded integrable
first/second derivatives by differentiation under `∫ dv` (envelope `C e^{-c|v|}` of `density_derivatives`, `hasFDerivAt_integral_of_dominated_of_fderiv_le`);
then `kernelConv_C2_holder` (CoulombCutoff `FieldTools`) with `ρ ∈ C^{1,α}`. [R: ~250 lines, split density smoothness / envelopes / C²] -/
theorem field_contDiff_two {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : ContDiff ℝ 2 (E f t) := by
  sorry

/-- (ST1) PROVED in `Restart/Infra/FlowC11.lean`: the reference flow is `C^{1,1}` in the initial phase with the scaled bounds used by D25.
`φ u t` solves the ODE with the `C²` field `E` (ST0, `‖D²E‖ ≤ C`) and the flow of `TransportsReference` is the unique one (`reference_local_unique`).
First derivative: `outer_global_joint_C1`, `outer_global_velocity_derivatives` (time factor on the velocity derivative of the position);
second order: Gronwall on the variational equation `Ẏ = DE(x) Y`, difference of two variational solutions bounded by `‖D²E‖ · ‖x - x'‖ · ‖Y‖`.
The position component carries the factor `|u-t|` on the velocity increment, matching `D ≤ lagEnd`, `u ≤ lagEnd`. [R: 200 lines, split first/second order] -/
theorem reference_flow_C11 (T pad C c : ℝ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t ∈ paddedWindow T pad, ∀ u ∈ paddedWindow T pad, |u-t| ≤ 1 →
        (∀ z, DifferentiableAt ℝ (φ u t) z) ∧
        (∀ (z e : Phase), ‖(fderiv ℝ (φ u t) z e).1‖ ≤ Λ*(‖e.1‖+(|u-t|)*‖e.2‖) ∧
          ‖(fderiv ℝ (φ u t) z e).2‖ ≤ Λ*‖e‖) ∧
        ∀ z h : Phase, ‖φ u t (z+h) - φ u t z - fderiv ℝ (φ u t) z h‖ ≤
          Λ*(‖h.1‖+(|u-t|)*‖h.2‖)^2 := by
  sorry

/-- (ST2) `0 ≤ I ≤ B` and `|P| ≤ B U I` (conjunct 1 of `shell_taylor`).  `I ≤ lagEnd r² + r⁻¹ (ell + 1) ∫ 1[…] ≤ 1 + 2 Cvis` from `characteristic_visit`
(`min 1 (r+|Δv|) ≥ r` so time-in-ball `≤ Cvis`; `ell ≤ 1` since `r ≤ R ≤ lagEnd`); `|P|`: `shell_centred_pt` with `Cball = 4`, `CK = Csh r²/max²`
(kernel sup is `Csh/max²`), pair term `≤ U r⁻¹ ∫ 1[…] min(1, r+|Δv|) ≤ U I`; the three row terms are each `≤ shellD = O(Csh r³/max²)`,
times `lagEnd` gives `U · lagEnd r² = U · m/N ≤ U I`. -/
theorem shell_visit_and_primitive_bound (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 4 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' : Phase,
        0 ≤ shellVisit δ N late sh.r ball φ t z z' ∧ shellVisit δ N late sh.r ball φ t z z' ≤ B ∧
        |shellPrimitive δ N late sh f φ t z z'| ≤
          B*shellU δ N sh.r*shellVisit δ N late sh.r ball φ t z z' := by
  sorry

/-- (ST3) Mean of the visit weight over the second mark: `∫ I(z,·) dμ ≤ B m/N`, `m/N = lagEnd r²`.
For each lag `u`, `z' ↦ φ(t+u) z'` pushes `markLaw f t` to `markLaw f (t+u)` (`TransportsReference.2`); then `repulsive_position_mass` gives `r³`;
`ell ≤ 1`, `min ≤ 1`; Fubini on `Icc` × Phase, measurability from `ReferenceFlow.joint_continuous`.  Integrability from the bound. -/
theorem shell_visit_mean (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 0 < ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z : Phase, Integrable (shellVisit δ N late sh.r ball φ t z) (markLaw f t) ∧
        (∫ z', shellVisit δ N late sh.r ball φ t z z' ∂markLaw f t) ≤
          B*shellMass δ N late sh.r/N := by
  sorry

/-- (ST4) Mean of the annulus term: `≤ B w m/N` (position annulus of width `ball r w` and radius `≤ ball r`: volume `≤ C r³ w` for `w ≤ 1`;
for `w = 0` the sphere is null).  Same proof as ST3 with `spatial_ball_bound` applied to the difference of two concentric balls. -/
theorem shell_annulus_mean (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 1 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ w ∈ Icc (0:ℝ) 1, ∀ z : Phase,
        Integrable (fun z' => shellAnnulus δ N late sh ball φ t z z' w) (markLaw f t) ∧
        (∫ z', shellAnnulus δ N late sh ball φ t z z' w ∂markLaw f t) ≤
          B*w*shellMass δ N late sh.r/N := by
  sorry

/-- (ST5) Conjuncts 5 and 6 of `shell_taylor` (the Taylor cost `M`): pointwise `0 ≤ M ≤ B U w I` (annulus term `≤ I - lagEnd r² ≤ I`, `min w 1 ≤ 1`)
and `∫ M ≤ B U w² m/N` (ST3, ST4, `min w 1 · w ≤ w²`).  Pure algebra on top of ST2–ST4. -/
theorem shell_cost_bounds (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 4 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      (∀ (z z' : Phase) (w : ℝ), 0 ≤ w →
        0 ≤ shellTaylorCost δ N late sh ball φ t z z' w ∧
        shellTaylorCost δ N late sh ball φ t z z' w ≤
          B*shellU δ N sh.r*w*shellVisit δ N late sh.r ball φ t z z') ∧
      (∀ (z : Phase) (w : ℝ), 0 ≤ w →
        Integrable (fun z' => shellTaylorCost δ N late sh ball φ t z z' w) (markLaw f t) ∧
        (∫ z', shellTaylorCost δ N late sh ball φ t z z' w ∂markLaw f t) ≤
          B*shellU δ N sh.r*w^2*shellMass δ N late sh.r/N) := by
  sorry

/-- (ST6) Pointwise one-variable Taylor estimate for a valid shell kernel (no probability): for `|h| ≤ r/4` and `x` not on the core sphere
(when the shell crosses it) the remainder is `≤ B (|h|²/(r² max²) 1[|x| ≤ 5r] + 1[crossing, ||x|-r| ≤ |h|] |h|/(r max²))`.
Segment avoiding the sphere: Taylor along `s ↦ k(x+sh)`, `C²` there, second derivative `≤ C/(r² max²)` (`taylor_mean_remainder_lagrange` or the integral form);
segment meeting the sphere: both `|k(x+h)-k(x)|` and `|Dk(x)h|` are `≤ Lip |h|` with `Lip ≤ C/(r max²)` (Valid clause 12 and the derivative bound clause);
for `|x| > 5r` everything vanishes (support in `|x| ≤ 4r`). -/
theorem shell_kernel_taylor (δ σ Csh : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (sh : RestartShell), sh.Valid δ σ N Csh →
      ∀ x h : Pos, (sh.crossesCore = true → ‖x‖ ≠ sh.r) → ‖h‖ ≤ sh.r/4 →
        ‖sh.kernel (x+h) - sh.kernel x - fderiv ℝ sh.kernel x h‖ ≤
          B*(‖h‖^2/(sh.r^2*(max sh.r (coreRadius δ N))^2)*(if ‖x‖ ≤ 5*sh.r then 1 else 0) +
            (if sh.crossesCore = true ∧ |‖x‖-sh.r| ≤ ‖h‖ then 1 else 0)*‖h‖/
              (sh.r*(max sh.r (coreRadius δ N))^2)) := by
  sorry

/-- (ST7) The three centring terms of `centredScore f K s` (row means in either slot and the double mean) are `C²` in the free mark with bounds
`≤ B Csh r³/max²` for `n = 0,1,2` WITHOUT negative powers of `r`: substitute `y = x - ζ` in `∫ ⟨s(z) - s(w), K(x - y)⟩ ρ_s(w) dw`, so that all derivatives fall on the smooth
score and density (`f ∈ C⁴`, envelopes of `density_derivatives`, bounds on `score` of `field_score_derivatives`) and `‖K‖_{L¹} ≤ Csh r³/max²`. [R: 150 lines] -/
theorem shell_row_terms_C2 (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (sh : RestartShell), N₀ ≤ N → ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ s ∈ paddedWindow T pad,
        ContDiff ℝ 2 (fun z : Phase => ∫ w, pairScore f sh.kernel s z w ∂markLaw f s) ∧
        ∀ n : ℕ, n ≤ 2 → ∀ z : Phase,
          ‖iteratedFDeriv ℝ n (fun z : Phase => ∫ w, pairScore f sh.kernel s z w ∂markLaw f s) z‖ ≤
            B*sh.r^3/(max sh.r (coreRadius δ N))^2 := by
  sorry

/-- (ST8) First-order Lipschitz bound of the shell primitive in the first mark for increments `‖e‖/ell ≤ small`.
Pair term: `|⟨Δs, K⟩|` changes by `Lip(K) |shift| |Δs| + |K| Lip(s) |shift|`, shift of the relative reference position `≤ Λ lagEnd ‖e‖` (ST1, `D ≤ lagEnd`),
the indicator radius grows from `4r` to `4r + small·Λ r ≤ ball r` (`ball ≥ 8`); `Lip(K) ≤ Csh/(r max²)` (Valid clause 12);
`time in ball ≤ ell⁻¹·r·I` accounts for the `ell` term of `I` (this is why `I` carries `ell`).  Row terms: ST7 (`n = 1`).  [R] -/
theorem shell_primitive_lipschitz (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B small : ℝ, 0 < B ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' e e' : Phase, (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
        |shellPrimitive δ N late sh f φ t (z+stepUnscale N e) z' -
            shellPrimitive δ N late sh f φ t (z+stepUnscale N e') z'| ≤
          B*shellU δ N sh.r*(‖e-e'‖/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' := by
  sorry

/-- (ST9) Conjunct 2 of `shell_taylor`: `|g z z' e| ≤ B U (‖e‖/ell) I`, for ALL `z z'` (where `g` is the junk value `0` the bound is trivial; where differentiable take
the difference quotient in ST8 along `s e`, `s → 0`).  Also `‖g z z'‖ ≤ B (U/ell) I` (conjunct of the a.e. clause) by `ContinuousLinearMap.opNorm_le_bound`. -/
theorem shell_gradient_bound (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' e : Phase,
        |shellGradient δ N late sh f φ t z z' e| ≤
          B*shellU δ N sh.r*(‖e‖/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' := by
  sorry

/-- (ST10) For EVERY `z`, for `markLaw f t`-a.e. `z'` the first variation is genuine.  (This slice version is stronger than the `μ ⊗ μ`-a.e. clause of
`shell_taylor` and is what `shell_gradient_gram` needs: `∀ z, ∫ g z z' = 0`.)  For fixed `z` and each lag `u`, `{z' : |rel(u)| = core}` is null
(`z' ↦ φ(t+u) z'` is measure preserving and the position sphere is null); Fubini on `Icc × Phase` gives a null set of lags for a.e. `z'`;
for such `z'` the integrand `u ↦ centredScore` is differentiable in `e` at `0` for a.e. `u` (kernel `C²` off the sphere, row terms ST7, flow ST1),
and dominated by the Lipschitz bound ST8; conclude with `hasFDerivAt_integral_of_dominated_loc_of_lip`.  [R: 150 lines] -/
theorem shell_gradient_ae_slice (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z : Phase, ∀ᵐ z' ∂markLaw f t,
        HasFDerivAt (fun e : Phase => shellPrimitive δ N late sh f φ t (z+stepUnscale N e) z')
          (shellGradient δ N late sh f φ t z z') 0 := by
  sorry

/-- (ST11) Second-order Taylor remainder, a.e. in `μ ⊗ μ` (last conjunct of `shell_taylor`).  Write `P(z+Ue, z'+Ue') - P(z,z')` as `charge ∫ (1-u/τ)` of the four-term centred score at the
moved reference points; the moved relative reference position is `rel + (D(e₁-e₁'), u(e₂-e₂')) + O(Λ lagEnd² ‖·‖²)` (ST1); apply ST6 to the pair term
(first-order term gives `g` by ST10 plus symmetry `P z z' = P z' z`), ST7 to the three row terms (second order `≤ B Csh r³/max² · lagEnd² w²/…`, which is `≤ M` since
`lagEnd r² ≤ I`), integrate the indicators `1[|x| ≤ 5r]`, `1[||x|-r| ≤ |h|]` in `u` to get `I` and the annulus term `shellAnnulus (min w 1)`; exceptional pairs are the union of the null
sets of ST10 and of its swap.  [R: needs a split into pair term / row terms / bookkeeping] -/
theorem shell_taylor_remainder_ae (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B small : ℝ, 0 < B ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ᵐ zz : Phase × Phase ∂((markLaw f t).prod (markLaw f t)),
        ∀ e e' : Phase, (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
          |shellPrimitive δ N late sh f φ t (zz.1+stepUnscale N e) (zz.2+stepUnscale N e') -
              shellPrimitive δ N late sh f φ t zz.1 zz.2 -
              shellGradient δ N late sh f φ t zz.1 zz.2 e -
              shellGradient δ N late sh f φ t zz.2 zz.1 e'| ≤
            B*shellTaylorCost δ N late sh ball φ t zz.1 zz.2
              ((‖e‖+‖e'‖)/shellEll δ N late sh.r) := by
  sorry

/-- (ST12) Assembly of `shell_taylor`: `ball = 8`; `B` the maximum of ST2, ST3, ST4, ST5, ST9, ST11 (and `1`); `small` of ST11;
`N₀` the maximum.  The `HasFDerivAt` clause: from ST10 by Fubini (`MeasureTheory.Measure.ae_prod_iff_ae_ae`-type: slice a.e. for every `z` ⇒ product a.e.; the set where `HasFDerivAt` holds is
measurable, or use `Measure.ae_ae_of_ae_prod` in the other direction with the null set contained in a measurable null set);
the norm clause `‖g‖ ≤ B (U/ell) I` from ST9. -/
theorem shell_taylor_assembly (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) :
    ∃ B ball small : ℝ, 0 < B ∧ 1 ≤ ball ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∀ late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let U := shellU δ N sh.r
      let ell := shellEll δ N late sh.r
      let m := shellMass δ N late sh.r
      let P := shellPrimitive δ N late sh f φ t
      let I := shellVisit δ N late sh.r ball φ t
      let M := shellTaylorCost δ N late sh ball φ t
      let g := shellGradient δ N late sh f φ t
      (∀ z z', 0 ≤ I z z' ∧ I z z' ≤ B ∧ |P z z'| ≤ B*U*I z z') ∧
      (∀ z z' e : Phase, |g z z' e| ≤ B*U*(‖e‖/ell)*I z z') ∧
      (∀ z, Integrable (I z) (markLaw f t) ∧
        (∫ z', I z z' ∂markLaw f t) ≤ B*m/N) ∧
      (∀ w ∈ Icc 0 1, ∀ z,
        Integrable (fun z' => shellAnnulus δ N late sh ball φ t z z' w) (markLaw f t) ∧
        (∫ z', shellAnnulus δ N late sh ball φ t z z' w ∂markLaw f t) ≤ B*w*m/N) ∧
      (∀ z z' w, 0 ≤ w → 0 ≤ M z z' w ∧ M z z' w ≤ B*U*w*I z z') ∧
      (∀ z w, 0 ≤ w → Integrable (fun z' => M z z' w) (markLaw f t) ∧
        (∫ z', M z z' w ∂markLaw f t) ≤ B*U*w^2*m/N) ∧
      (∀ᵐ zz : Phase × Phase ∂((markLaw f t).prod (markLaw f t)),
        HasFDerivAt (fun e : Phase => P (zz.1+stepUnscale N e) zz.2)
          (g zz.1 zz.2) 0 ∧
        ‖g zz.1 zz.2‖ ≤ B*(U/ell)*I zz.1 zz.2 ∧
        ∀ e e' : Phase, (‖e‖+‖e'‖)/ell ≤ small →
          |P (zz.1+stepUnscale N e) (zz.2+stepUnscale N e') - P zz.1 zz.2 -
              g zz.1 zz.2 e - g zz.2 zz.1 e'| ≤
            B*M zz.1 zz.2 ((‖e‖+‖e'‖)/ell)) := by
  sorry

end PartST

/-! ## Part GG. `shell_gradient_gram` -/

section PartGG

/-- (GG0) The visit weight is symmetric in the two marks (only the norms of the relative reference position and velocity enter). -/
theorem shellVisit_symm (δ : ℝ) (N : ℕ) (late : Bool) (r ball : ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (t : ℝ) (z z' : Phase) :
    shellVisit δ N late r ball φ t z z' = shellVisit δ N late r ball φ t z' z := by
  sorry

/-- (GG1) `(z,z') ↦ shellGradient … z z'` is measurable: `shellPrimitive` is jointly continuous in `(z, z')` (`tp_G_continuousOn`, continuity of `sh.kernel`, flow continuity),
so `e ↦ P(z+Ue, z')` is jointly continuous in `(e,z,z')` and `measurable_fderiv_with_param` applies; evaluate at `e = 0`. -/
theorem shellGradient_measurable (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      Measurable (Function.uncurry (shellGradient δ N late sh f φ t)) := by
  sorry

/-- (GG2) `P(z, ·)` is integrable and centred for every `z`: Fubini in `(u, z')`, `markLaw f t` is carried to `markLaw f (t+u)` by `φ (t+u) t`
and `centred_zero_mean` (the centring is against the time-`(t+u)` law); bounded by ST2. -/
theorem shellPrimitive_centred (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z : Phase, Integrable (shellPrimitive δ N late sh f φ t z) (markLaw f t) ∧
        (∫ z', shellPrimitive δ N late sh f φ t z z' ∂markLaw f t) = 0 := by
  sorry

/-- (GG3) `∀ z, ∫ g z z' dμ(z') = 0` and `g z` is Bochner integrable (values in `Phase →L[ℝ] ℝ`).
`∫ P(z+Ue, z') dμ(z') = 0` for all `e` (GG2), differentiate under the integral at `e = 0`: domination by the Lipschitz bound ST8 with `I(z,·)` integrable (ST3),
genuine derivative a.e. `z'` by ST10 (this needs the SLICE version for every `z`, not the product a.e. clause of `shell_taylor`);
`hasFDerivAt_integral_of_dominated_loc_of_lip`, then uniqueness of the derivative of the zero function. -/
theorem shellGradient_mean_zero (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z : Phase, Integrable (shellGradient δ N late sh f φ t z) (markLaw f t) ∧
        (∫ z', shellGradient δ N late sh f φ t z z' ∂markLaw f t) = 0 := by
  sorry

/-- (GG4) Conjuncts 3 to 6 of `shell_gradient_gram`: sup bound `C U/ell` (ST9 and `I ≤ B`), row integrals `N (∫‖g z z'‖ + ∫‖g z' z‖) ≤ C lagEnd²`
(ST9, ST3, GG0 symmetry of `I`; `N (U/ell) m/N = lagEnd² r² /max² · (1/…) ≤ lagEnd²`), Gram sup `≤ C coreM lagEnd³` (`N (U/ell)² m/N`, `r ≤ max`, `coreM = q/core²`),
Gram row integral `≤ C lagEnd⁴` (`(U/ell)² m² = lagEnd⁴ r⁴/max⁴ ≤ lagEnd⁴`).  Integrability from measurability (GG1) and the sup bound. -/
theorem shell_gradient_gram_bounds (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      (∀ z z', ‖shellGradient δ N late sh f φ t z z'‖ ≤ C*shellU δ N sh.r/shellEll δ N late sh.r) ∧
      (∀ z, Integrable (fun z' => ‖shellGradient δ N late sh f φ t z z'‖) (markLaw f t) ∧
        Integrable (fun z' => ‖shellGradient δ N late sh f φ t z' z‖) (markLaw f t) ∧
        (N:ℝ)*((∫ z', ‖shellGradient δ N late sh f φ t z z'‖ ∂markLaw f t)+
          (∫ z', ‖shellGradient δ N late sh f φ t z' z‖ ∂markLaw f t)) ≤
          C*(lagEnd δ N late)^2) ∧
      (∀ z z', gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z z' ≤
        C*coreM δ N*(lagEnd δ N late)^3) ∧
      ∀ z, Integrable (gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z) (markLaw f t) ∧
        (N:ℝ)*(∫ z', gradGram N (markLaw f t) (shellGradient δ N late sh f φ t) z z' ∂markLaw f t) ≤
          C*(lagEnd δ N late)^4 := by
  sorry

/-- (GG5) Assembly of `shell_gradient_gram` (GG1, GG3, GG4). -/
theorem shell_gradient_gram_assembly (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ late : Bool,
    ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let g := shellGradient δ N late sh f φ t
      let μ := markLaw f t
      Measurable (Function.uncurry g) ∧
      (∀ z, Integrable (g z) μ ∧ (∫ z', g z z' ∂μ) = 0) ∧
      (∀ z z', ‖g z z'‖ ≤ C*shellU δ N sh.r/shellEll δ N late sh.r) ∧
      (∀ z, Integrable (fun z' => ‖g z' z‖) μ ∧
        (N:ℝ)*((∫ z', ‖g z z'‖ ∂μ)+(∫ z', ‖g z' z‖ ∂μ)) ≤
          C*(lagEnd δ N late)^2) ∧
      (∀ z z', gradGram N μ g z z' ≤ C*coreM δ N*(lagEnd δ N late)^3) ∧
      ∀ z, Integrable (gradGram N μ g z) μ ∧
        (N:ℝ)*(∫ z', gradGram N μ g z z' ∂μ) ≤ C*(lagEnd δ N late)^4 := by
  sorry

end PartGG

/-! ## Part SC. scales shared by the shell lemmas -/

section PartSC

/-- (SC1) Order of the scales, `N ≥ N₀`: `D ≤ R ≤ τ`, `core ≤ R`, `N^{-5} ≤ core`, `lagStart ≤ lagEnd`, `lagEnd ≤ τ`, `D ≤ lagEnd`, `τ ≤ 1`, `τ² ≤ D^{1/2}`-type facts are NOT needed.
All by `Real.rpow_le_rpow_of_exponent_le` (exponents `-1/3 < -1/6-δ/4 < -1/6+δ/6`, `-2/3+δ < -1/6-δ/4`). -/
theorem shell_scale_facts (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ late : Bool,
      spacingD N ≤ radiusR δ N ∧ radiusR δ N ≤ avgTau δ N ∧ coreRadius δ N ≤ radiusR δ N ∧
      avgTau δ N ≤ 1 ∧ (N:ℝ)^(-5:ℝ) ≤ coreRadius δ N ∧
      lagStart δ N late ≤ lagEnd δ N late ∧ radiusR δ N ≤ lagEnd δ N late ∧
      lagEnd δ N late ≤ avgTau δ N ∧ spacingD N ≤ lagEnd δ N late := by
  sorry

/-- (SC2) For a valid shell, `ell = r/lagEnd ∈ [N^{-6}, 1]` (so `clipped_coefficient_test` applies to every shell) and `lagEnd r² = m/N`. -/
theorem shell_ell_range (δ σ Csh : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (late : Bool) (sh : RestartShell), sh.Valid δ σ N Csh →
      (N:ℝ)^(-6:ℝ) ≤ shellEll δ N late sh.r ∧ shellEll δ N late sh.r ≤ 1 ∧
      shellMass δ N late sh.r/N = lagEnd δ N late*sh.r^2 := by
  sorry

end PartSC

/-! ## Part RS. `repeated_source_mass` -/

section PartRS

/-- (RS1) Size of one pair impulse: `‖A_ij‖ ≤ C (q (b-a) + q ∫_a^b (core + |rel_u|)^{-2} du)`.  The weight `(finish-u)/D ≤ 1`
(`b-a ≤ D`) and the Phase norm is the sup norm, so `‖A‖ ≤ ∫ ‖v_u‖ du`; `‖coreForce core σ x‖ ≤ 2 (core + |x|)^{-2}`-type bound (`coreForce_bound_proof` and the Coulomb branch);
the mean-field part `(N-1)^{-1} ‖E‖ ≤ 2 q C` (`reference_field_lip`/`outer_force_rows` bound `‖E‖ ≤ C`). -/
theorem impulse_norm_le (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ spacingD N → ∀ back : Bool, ∀ z z' : Phase,
      ‖impulseAtEnd δ σ N back f φ a b z z'‖ ≤
        C*(charge N*(b-a) + charge N*∫ u in a..b,
          (coreRadius δ N + ‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ)) := by
  sorry

/-- (RS2) Clipping never increases the norm (`‖(0,ell)‖ = ell < ‖A‖` in the discarded case). -/
theorem clip_norm_le (ell bound : ℝ) (hell : 0 ≤ ell) (hb : 0 ≤ bound) (A : Phase) :
    ‖clipImpulse ell bound A‖ ≤ ‖A‖ := by
  sorry

/-- (RS3) Two-time mass of the singular weight: for the past time `u ∈ [a,b]` and the future lag `u'`,
`∫∫ 1[|rel_{b+u'}| ≤ ρ] (ε + |rel_u|)^{-2} dμ_b dμ_b ≤ C ρ³/(ρ + u' + (b-u))²`.  By `φ u b` measure preservation reduce to base time `u`, gap `g = u' + (b-u)`;
dyadic decomposition of `|rel_u| ∈ (y, 2y]`, `y ≥ ε`, with `two_time_mass` (`min (y³, ρ³, y³ρ³/g³)`) and the sum `Σ y^{-2} min(…) ≲ ρ³/(ρ+g)²`
(geometric below `max(ρ,g)`, and at `y = ε` the same term; the sum over `y ≥ max(ρ,g)` is `ρ³/y²`).  No logarithm appears. [R: 150 lines, split dyadic sum / measure] -/
theorem past_future_pair_mass (T pad Cdata cdata : ℝ) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ u₀/2 →
    ∀ u ∈ Icc a b, ∀ u' : ℝ, 0 < u' → u' ≤ u₀/2 → b+u' ∈ paddedWindow T pad →
    ∀ ε ρ : ℝ, 0 < ε → 0 < ρ →
      ∫ z, ∫ z', (if ‖(φ (b+u') b z).1-(φ (b+u') b z').1‖ ≤ ρ then
          (ε+‖(φ u b z).1-(φ u b z').1‖)^(-2:ℝ) else 0) ∂markLaw f b ∂markLaw f b ≤
        C*ρ^3/(ρ+u'+(b-u))^2 := by
  sorry

/-- (RS4) Calculus: `∫_0^D ∫_{s0}^{s1} (ρ+u'+v)^{-2} du' dv ≤ log (1 + D/(ρ+s0))` (inner integral `≤ (ρ+s0+v)^{-1}`, then `∫_0^D (ρ+s0+v)^{-1} dv`). -/
theorem double_time_integral {ρ s0 s1 D : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s0) (hs1 : s0 ≤ s1) (hD : 0 ≤ D) :
    ∫ v in (0:ℝ)..D, ∫ u' in s0..s1, (ρ+u'+v)^(-2:ℝ) ≤ Real.log (1 + D/(ρ+s0)) := by
  sorry

/-- (RS5) The main term of `repeated_source_mass`, split off from the assembly: with `ρ = ball r` combine RS1, RS2, the bound `I ≤ lagEnd r² + 2 r⁻¹ ∫ 1[|rel| ≤ ball r]`
(`ell ≤ 1`, `min ≤ 1`), RS3 (Fubini on `(u,u')`), RS4, `U/ell = q lagEnd/max²`, `r ≤ max`, `log(1 + D/ρ) ≤ C logScale N` since `ρ ≥ N^{-5}`;
the `q (b-a)` part of RS1 is `N² (U/ell) q D ∫∫ I ≤ D lagEnd²` by ST3.  The case `late` has `s0 = R`: `log (1 + D/(ρ+R)) ≤ D/R`, times `τ`. -/
theorem repeated_source_main_term (δ σ T pad Cdata cdata Csh ball B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (hball : 0 < ball) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (b : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh →
      ∀ a : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ spacingD N → ∀ back : Bool,
      (N:ℝ)^2*(∫ z, ∫ z', (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b z z' *
        ‖impulseAtEnd δ σ N back f φ a b z z'‖ ∂markLaw f b ∂markLaw f b) ≤
        C*logScale N^K*(spacingD N*(lagEnd δ N late)^2+radiusR δ N+
          avgTau δ N*spacingD N/radiusR δ N) := by
  sorry

/-- (RS6) Assembly of `repeated_source_mass`: pointwise `‖clip‖ ≤ ‖A‖` (RS2) and `U/ell I ≥ 0` give the integrand bound, then RS5.  (`B` of the statement is unused: the clip bound only matters through `‖clip‖ ≤ ‖A‖`.) -/
theorem repeated_source_mass_assembly (δ σ T pad Cdata cdata Csh ball B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) (hball : 0 < ball) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ spacingD N →
    ∀ back late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let ell := shellEll δ N late sh.r
      let U := shellU δ N sh.r
      let I := shellVisit δ N late sh.r ball φ b
      let μ := markLaw f b
      (N:ℝ)^2*(∫ z, ∫ z', (U/ell)*I z z' *
        ‖clipImpulse ell (B*(spacingD N)^2) (impulseAtEnd δ σ N back f φ a b z z')‖ ∂μ ∂μ) ≤
        C*logScale N^K*(spacingD N*(lagEnd δ N late)^2+radiusR δ N+
          avgTau δ N*spacingD N/radiusR δ N) := by
  sorry

end PartRS

/-! ## Part VT. `shell_variation_test` and the product-test lemmas it needs -/

section PartVT

/-- (VT1) Visit rows on a retained list `S₀` (`omit_rows` for `U = I/(B(1+m))`: `I ≤ B` by ST2, `N ∫ I ≤ B m ≤ B(1+m)` by ST3, `θ = 1/6 - δ/8`
so that `N^θ = likelihoodScale`; `S₀ = univ \ removed`).  The bound is for ALL centres of `S₀`, including after further deletion. -/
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

/-- (VT2) Gram rows on a retained list, diagonal included (`omit_rows` for `U = Γ/(coreM σ³ + σ⁴)`; `Γ ≤ C coreM σ³`, `N ∫ Γ ≤ C σ⁴` by GG4, `σ = lagEnd`). -/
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

/-- (VT3) Colour averaging: each ordered pair `(i,j)`, `i ≠ j`, has `i` in the first and `j` in the second class for exactly `2^{N-2}` colourings. -/
theorem colour_average_identity {N : ℕ} (hN : 2 ≤ N) (X : Fin N → Fin N → ℝ) :
    ∑ κ : (Fin N → Bool), ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0) =
      (2:ℝ)^(N-2) * ∑ i, ∑ j, (if i ≠ j then X i j else 0) := by
  sorry

/-- (VT4) A random subset carries at least half of the norm of a sum: pairing `T` with its complement, `‖Σ_T‖ + ‖Σ_{Tᶜ}‖ ≥ ‖Σ‖`. -/
theorem half_sum_dominates {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] (a : ι → E) :
    (2:ℝ)^(Fintype.card ι) ≤
      2*((Finset.univ.filter (fun T : Finset ι => ‖∑ k, a k‖/2 ≤ ‖∑ k ∈ T, a k‖)).card : ℝ) := by
  sorry

/-- (VT5) Abstract conditional signed test (the P5 application of the paper).  Marks of the class `I` are fixed; the vectors `c Z i` depend only on `Z|_I`;
`g` is centred in its second mark.  The event "sup, variance premise and large signed sum" has probability `≤ exp(-a N^{θ+η})`, `θ = 1/6 - δ/8`, `b = spacingD`.
Proof: Fubini over `Z|_I` vs `Z|_J` (`Measure.pi` splits as `pi` over `I` times `pi` over `J`, `MeasureTheory.measurePreserving_piEquivPiSubtypeProd`),
then `conditional_signed_test` with `X_j w = Σ_{i ∈ I∩S} g (Z i) w (c Z i)` for `j ∈ J ∩ S` and `X_j = 0` otherwise (index set stays `Fin N`),
hypotheses of P5: measurable/integrable/square integrable (bounded `g`), centred, variance ≤ premise. [R: 150 lines] -/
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

/-- (VT6) Correction 2026-12-24 (auditor, accepted): hypotheses of integrability and of joint measurability in `(z,z',w)` added.
Abstract conditional positive test for the Taylor costs (`conditional_nonnegative_test`): `Y_j w = Σ_{i ∈ I∩S} M' (Z i) w (w_i Z)` with weights depending on `Z|_I`,
mean premise `Σ_j ∫ Y_j ≤ N^{θ-γ} b`. -/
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

/-- (VT7) Union over polynomially-in-`exp` many lists, Markov over colourings (`bad_colour_fraction` with `ε = N^{-100}`): if every `B κ S` has probability `≤ ε₁` then
outside a set of measure `≤ #lists · N^{100} ε₁` every list has fewer than `N^{-100} 2^N` bad colourings. -/
theorem colour_lists_union {N : ℕ} (hN : 1 ≤ N) (μ : Measure (Config N)) [IsProbabilityMeasure μ]
    (B : (Fin N → Bool) → Finset (Fin N) → Set (Config N)) (hB : ∀ κ S, MeasurableSet (B κ S))
    (lists : Finset (Finset (Fin N))) (ε₁ : ℝ) (hε₁ : 0 ≤ ε₁)
    (hprob : ∀ κ, ∀ S ∈ lists, μ (B κ S) ≤ ENNReal.ofReal ε₁) :
    ∃ G : Set (Config N), MeasurableSet G ∧
      μ Gᶜ ≤ ENNReal.ofReal ((lists.card:ℝ)*(N:ℝ)^100*ε₁) ∧
      ∀ Z ∈ G, ∀ S ∈ lists,
        (((Finset.univ.filter (fun κ : Fin N → Bool => Z ∈ B κ S)).card : ℝ)) <
          (N:ℝ)^(-100:ℤ)*2^N := by
  sorry

/-- (VT8a) Signed average: if all but `ε 2^N` colourings give `|colour sum| ≤ b` and every colouring gives `≤ crude`, then `|Σ_{i≠j} X_ij| ≤ 4 (b + ε crude)` (VT3). -/
theorem signed_colour_average {N : ℕ} (hN : 2 ≤ N) (X : Fin N → Fin N → ℝ)
    (good : (Fin N → Bool) → Prop) (b crude ε : ℝ) (hb : 0 ≤ b) (hcrude : 0 ≤ crude) (hε : 0 ≤ ε)
    (hgood : ∀ κ : (Fin N → Bool), good κ → |∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)| ≤ b)
    (hall : ∀ κ : (Fin N → Bool), |∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)| ≤ crude)
    (hbad : ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) ≤ ε*2^N) :
    |∑ i, ∑ j, (if i ≠ j then X i j else 0)| ≤ 4*(b + ε*crude) := by
  sorry

/-- (VT8a') Signed average with sources: in the signed test the coefficient of `i` is a sum over the sources `k` in the class of `i`, so the colour sum is
trilinear in the indicator of the colours.  For distinct `i, j, k` exactly `2^{N-3}` colourings have `κ i = κ k = true`, `κ j = false`; hence the factor `8`.
This is the version used by the assembly (`X i j k = g (Z i) (Z j) (C i k)`); the sources `k = j` are treated by `repeated_source_sum`. -/
theorem signed_colour_average_sources {N : ℕ} (hN : 2 ≤ N) (X : Fin N → Fin N → Fin N → ℝ)
    (good : (Fin N → Bool) → Prop) (b crude ε : ℝ) (hb : 0 ≤ b) (hcrude : 0 ≤ crude) (hε : 0 ≤ ε)
    (hgood : ∀ κ : (Fin N → Bool), good κ →
      |∑ i, ∑ j, ∑ k, (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)| ≤ b)
    (hall : ∀ κ : (Fin N → Bool),
      |∑ i, ∑ j, ∑ k, (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)| ≤ crude)
    (hbad : ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) ≤ ε*2^N) :
    |∑ i, ∑ j, ∑ k, (if i ≠ j ∧ k ≠ i ∧ k ≠ j then X i j k else 0)| ≤ 8*(b + ε*crude) := by
  sorry

/-- (VT8b) Positive average with the factor eight: for monotone nonnegative costs `Mc i j`, vectors `C i k` and `cI κ i = Σ_{k, κ k = true} C i k`, if all but `ε 2^N` colourings have
`Σ_{κ i = true, κ j = false} Mc i j (2 ‖cI κ i‖) ≤ b` and every colouring `≤ crude`, then `Σ_{i≠j} Mc i j ‖Σ_{k ≠ j} C i k‖ ≤ 8 (b + ε crude)` (VT4 with the complement of the other colours,
monotonicity of `Mc`, counting `2^{N-2}`). -/
theorem positive_colour_average {N : ℕ} (hN : 2 ≤ N) (C : Fin N → Fin N → Phase × ℝ)
    (Mc : Fin N → Fin N → ℝ → ℝ) (hmono : ∀ i j, Monotone (Mc i j)) (hnn : ∀ i j x, 0 ≤ Mc i j x)
    (good : (Fin N → Bool) → Prop) (b crude ε : ℝ) (hb : 0 ≤ b) (hcrude : 0 ≤ crude) (hε : 0 ≤ ε)
    (hgood : ∀ κ : (Fin N → Bool), good κ → ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
        Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0) ≤ b)
    (hall : ∀ κ : (Fin N → Bool), ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
        Mc i j (2*‖∑ k, (if κ k = true ∧ k ≠ i then C i k else 0)‖) else 0) ≤ crude)
    (hbad : ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) ≤ ε*2^N) :
    ∑ i, ∑ j, (if i ≠ j then Mc i j ‖∑ k, (if k ≠ i ∧ k ≠ j then C i k else 0)‖ else 0) ≤ 8*(b + ε*crude) := by
  sorry

/-- (VT9) Deleting labels from the retained list changes any pair sum by at most the rows and columns of the deleted labels (pure algebra). -/
theorem deletion_robustness {N : ℕ} (X : Fin N → Fin N → ℝ) (S₀ S : Finset (Fin N)) (hS : S ⊆ S₀) :
    |(∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => i ≠ j), X i j) - ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), X i j| ≤
      ∑ i ∈ S₀ \ S, ∑ j ∈ S₀, (|X i j| + |X j i|) := by
  sorry

/-- (VT10) Correction 2026-12-24 (auditor, accepted): the factor `p` multiplies the row cap, not the mean (`disjoint_tuple_test`: `≤ 2e m + 2 n d J`, `n ~ p`; paper: `Dσ²+R+τD/R ≪ pD` and incident sum `≪ D`);
the constants `Cr, Kr` of the row hypothesis are INPUTS.
The repeated source `k = j` by the disjoint tuple test (`disjoint_tuple_test`, tuples `{i,j}`, `d = 2`, `n = a₀ p`; the tuple kernel `(U/ell) I ‖clip A_ij‖` depends only on `Z i, Z j`,
its total mean is `≤ N²∫∫` which RS6 bounds; the row cap `J` comes from VT1 and `‖clip‖ ≤ ell + 2 B D²`; weights `w = 1` on pairs of `S₀`). -/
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

/-- (VT11) Correction 2026-12-24 (chief): use `clipped_coefficient_uniform` (retained list common to all classes of sources), see points (A), (B) in `RestartTailSplit.lean`.
Assembly of `shell_variation_test`.  Order of the proof: (i) `S₀` = intersection of the retained lists of `clipped_coefficient_test` (`J = univ`, `ell` of the shell,
SC2), VT1, VT2; (ii) for every list `S` with `|S₀ \ S|` within budget and every colouring `κ`, the bad events of VT5/VT6 (hypotheses are the row/Gram/coefficient bounds of (i),
restricted to `I ∩ S`; coefficients of the class `I` are `coefficient … Z I i`) have probability `≤ exp(-a N^{θ+η})`, `#lists ≤ N^{k₀}` with `k₀ = (Cdel L^{Kdel} p)`, absorbed by `a > k₀ log N / N^θ`
(`stop_grid_absorb`-type); (iii) VT7 selects `G`; (iv) VT8a/8b + VT10 (source `k = j`, with `C₁` doubled and then monotone, linear growth `M ≤ B U w I`) turn colour-class sums into the full sums;
(v) VT9 passes from `S₀` to `S`; (vi) the last conjunct is `(U/ell) · VT1 row`, with `ell ≤ 1`, `lagEnd ≤ τ`, `U r⁻¹… = q lagEnd/max²` (`U (1+m)/ell ≤ coreM τ + τ²`). -/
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

end PartVT

/-! ## Part CP. `canonical_primitive_test` -/

section PartCP

/-- LOCAL DEFINITION (needed to split `primitiveB` over the shells): the unweighted shell primitive, `shellPrimitive` with weight `τ⁻¹` instead of `1 - u/τ`;
`primitiveB K = ∑ shells ∑ late shellB`, exactly as `primitiveP K = ∑ ∑ shellPrimitive`. -/
noncomputable def shellB (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  charge N * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
    (avgTau δ N)⁻¹*centredScore f sh.kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')

/-- (CP1) Splitting of the primitives over a decomposition `K = K₀ + ∑ kernels` of the kernel (linearity of `centredScore` in `K` and `Icc 0 τ = Icc 0 R ∪ Icc R τ` up to a null point;
`centredScore_add`-type lemma, integrability on `Icc` from the sup bound and `ReferenceFlow.joint_continuous`).  EXACT identities for all `z z'`. -/
theorem primitive_split (δ σ T pad Cdata cdata Csh : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∀ (K : Pos → Pos) (K₀ : Pos → Pos) (m : ℕ) (sh : Fin m → RestartShell),
      (∀ k, (sh k).Valid δ σ N Csh) → Continuous K₀ → (∀ x, ‖K₀ x‖ ≤ Csh*(coreRadius δ N)^(-2:ℝ)) →
      (∀ x, K x = K₀ x+∑ k, (sh k).kernel x) → ∀ z z' : Phase,
      primitiveP f φ K N (avgTau δ N) t z z' =
        primitiveP f φ K₀ N (avgTau δ N) t z z' +
          ∑ k, ∑ late : Bool, shellPrimitive δ N late (sh k) f φ t z z' ∧
      primitiveB f φ K N (avgTau δ N) t z z' =
        primitiveB f φ K₀ N (avgTau δ N) t z z' +
          ∑ k, ∑ late : Bool, shellB δ N late (sh k) f φ t z z' := by
  sorry

/-- (CP2) Same bound as ST2 for the unweighted primitive: `τ |shellB| ≤ B U I` (weight `1` instead of `1 - u/τ`; the proof of ST2 uses only `0 ≤ weight ≤ 1`; the bound for `late` shells needs the weight `1` and is the reason this lemma is separate:
`1 - u/τ → 0` near `u = τ`, so the weights are NOT comparable). -/
theorem shell_B_bound (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 4 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' : Phase, avgTau δ N*|shellB δ N late sh f φ t z z'| ≤
        B*shellU δ N sh.r*shellVisit δ N late sh.r ball φ t z z' := by
  sorry

/-- (CP3) Unweighted version of TB1 (for the `K₀` piece): `τ |primitiveB| ≤ C q κ r`. -/
theorem tiny_ball_B_sup (T pad Cdata cdata : ℝ) :
    ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t τ r : ℝ, averagingWindow T pad τ t → τ ≤ τ₀ → 0 < r → r ≤ τ →
      ∀ κ : ℝ, 0 ≤ κ → ∀ K : Pos → Pos, (∀ x, K (-x) = -K x) → (∀ x : Pos, 4*r < ‖x‖ → K x = 0) →
      (∀ x, ‖K x‖ ≤ κ) → ∀ N : ℕ, 1 ≤ N → ∀ z z' : Phase,
        τ*|primitiveB f φ K N τ t z z'| ≤ C*charge N*κ*r := by
  sorry

/-- (CP4) Deterministic crude bound for the whole near primitive (all arrays, all pairs): `|P| + τ|B| ≤ C logScale N · q / core`.
Sum of the shells of RD11, each `B U I ≤ B (q r/max²) ≤ B q/core` by ST2/CP2 (`I ≤ B`), the tiny ball by TB1/CP3 (`q core^{-2} N^{-5} ≤ q/core`). -/
theorem near_primitive_crude (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∀ z z' : Phase,
      |primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t z z'| +
        avgTau δ N*|primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t z z'| ≤
          C*logScale N*charge N/coreRadius δ N := by
  sorry

/-- (CP5) Absolute rows from ALL centres, retained list common to `P` and `B`.  Decompose by RD11, apply VT1 (`visit_row_list`; the lists of the `2m` shells are intersected: removed
sets are unions, `m ≤ C logScale N`, so `K` grows by one), `|P_k| ≤ B U I` (ST2), `τ|B_k| ≤ B U I` (CP2), the tiny piece by TB1/CP3 (`N · q core^{-2} N^{-5}` negligible):
`∑_j (|P| + τ|B|) ≤ ∑_k B (q r_k/max²) L^K (1 + m_k) ≤ L^{K+1} (q/core + τ R)`, and `q/core = D N^{-δ}`, `τ R = D N^{-δ/12}·N^{…}` (see SC arithmetic: `τ R ≤ D N^{-δ/12}`),
so any `γ < δ/12` works.  `removed` measurable per label: it is the union of the measurable `removed` of `omit_rows` (which is a function of `Z` through `Measure.pi`). -/
theorem canonical_rows (δ σ T pad Cdata cdata a₀ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∃ removed : Config N → Finset (Fin N), (∀ i, MeasurableSet {Z | i ∈ removed Z}) ∧
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
        ((removed Z).card:ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        ∀ i, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z),
          (|primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t (Z i) (Z j)| +
            avgTau δ N*|primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t (Z i) (Z j)|)) ≤
          spacingD N*(N:ℝ)^(-γ) := by
  sorry

/-- (CP6) Pair-sum algebra (pure): for a symmetric `P`, a list `S` and a set `R` of removed labels,
`|pairSum S P Z - pairSum (S \ R) P Z| ≤ ∑_{i ∈ R} ∑_{j ∉ R, j ≠ i} |P (Z i) (Z j)| + |R|² sup |P|`. -/
theorem pairSum_remove_bound {N : ℕ} (P : Phase → Phase → ℝ) (hsym : ∀ z z', P z z' = P z' z)
    (Z : Config N) (S R : Finset (Fin N)) (M : ℝ) (hM : ∀ z z', |P z z'| ≤ M) :
    |pairSum S P Z - pairSum (S \ R) P Z| ≤
      ∑ i ∈ R, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ R), |P (Z i) (Z j)|) +
        (R.card:ℝ)^2*M := by
  sorry

/-- (CP7) Exponent bookkeeping: with `|removed| ≤ C L^K p`, row `≤ D N^{-γ₁}`, crude sup `≤ C L q/core`:
`C L^K p · D N^{-γ₁} + (C L^K p)² C L q/core ≤ p N^{-γ}/2` for some `γ > 0` (`γ₁ < δ/12`; `p² q/core · L^{2K+1} = N^{1/3-δ/4-1+2/3-δ}·L^{…} = N^{-δ(5/4)}L^{…}`;
`p D = p N^{-1/3}` is a factor `N^{-1/3}` smaller than `p`).  The division by `avgTau` (`= N^{-1/6+δ/6}`) is for the `B` sums (`B = τ⁻¹ (τ B)`); the worst exponent is `1/6 - 17δ/12`
against `1/6 - δ/8 - γ`, so it still holds. -/
theorem canonical_arith (δ C : ℝ) (K : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hC : 0 < C) :
    ∃ γ₁ γ : ℝ, 0 < γ₁ ∧ 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (C*logScale N^K*likelihoodScale δ N*(spacingD N*(N:ℝ)^(-γ₁)) +
        (C*logScale N^K*likelihoodScale δ N)^2*(C*logScale N*charge N/coreRadius δ N))/avgTau δ N ≤
          likelihoodScale δ N*(N:ℝ)^(-γ)/2 := by
  sorry

/-- (CP8) Assembly of `canonical_primitive_test`: for each `t ∈ Icc 0 T` take `removed` of CP5 (and of the constants of `Cdel`, `Kdel`), `canon t Z := univ \ removed Z`
(and `canon t Z := univ` hmm no: `canon t Z := ∅` for `t ∉ Icc 0 T`, measurability trivial); `G := G_CP5 ∩ G_{primitive_product_test}` (`SampleGood` is stable under intersection with doubled constant: `μ (G₁ ∩ G₂)ᶜ ≤ 2 C e^{-c p}`; keep `confidence = a` for both and use `C = 1` only
after absorbing the factor 2 into `a`: apply both with confidence `a + 1`).  Row clause of `CanonicalRows` is CP5 restricted to `S = canon`;
the `P`-sum clause: `primitive_product_test` for `S = univ` plus CP6/CP4/CP7; the last conjunct (arbitrary `S` with `|S ᶜ|` small) is the same argument with `R = (canon ᶜ) ∪ Sᶜ`
(rows from the `Cdel L^Kdel p` extra deleted labels are bounded by CP5 only when the other index is outside `removed`, which is the definition of `canon`). -/
theorem canonical_primitive_test_assembly (δ σ T pad Cdata cdata a Cdel : ℝ) (Kdel : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a) (hCdel : 0 < Cdel) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ canon : ℝ → Config N → Finset (Fin N),
        (∀ t, ∀ i, MeasurableSet {Z | i ∈ canon t Z}) ∧
        ∀ t ∈ Icc 0 T,
          ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
          ∀ Z ∈ G,
            ((N-(canon t Z).card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
            CanonicalRows δ σ χ f φ t Z (canon t Z) γ ∧
            (∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
              |pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t) Z| ≤
                likelihoodScale δ N*(N:ℝ)^(-γ)) := by
  sorry

end PartCP

/-! ## Part RT. `restart_step_test` -/

section PartRT

/-- (RT0) Restriction of the geometric output to a smaller list.  `GeometricStepOutput s S C K` is monotone in `S` except for the cardinality clause and `WholeComponents`:
every other conjunct is `∀ i ∈ S` or a sum of nonnegative terms over `internalEdges s S`, which grows with `S` (`internalEdges` is monotone: `Finset.filter_subset_filter`, `Finset.product_subset_product`;
the three `EdgePrices` conjuncts are `≤` on sums of nonnegative terms, or `∀ e ∈ edges`).  Hence if `S' ⊆ S`, `S'` is a union of whole components, and `N - |S'| ≤ C' L^K' p`, then
`GeometricStepOutput s S' (max C C') (max K K')` (monotone in `C`, `K` via `logScale N ≥ 1`).  Needed because the retained list of the shell tests is NOT a union of components:
`S'` := `S ∩ S*` minus the components (`componentLabels`, `≤ C logScale N` labels each, `SmallStepGeometry`) of the labels outside `S*`. -/
theorem geometric_output_restrict {N : ℕ} (s : PhysicalStep N) (S S' : Finset (Fin N)) (C C' : ℝ) (K K' : ℕ)
    (hC : 0 ≤ C) (hS : GeometricStepOutput s S C K) (hsub : S' ⊆ S)
    (hwhole : WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S')
    (hcard : ((N-S'.card:ℕ):ℝ) ≤ C'*logScale N^K'*likelihoodScale s.δ N) (hN : 2 ≤ N) :
    GeometricStepOutput s S' (max C C') (max K K') := by
  sorry

/-- (RT1) Group-law identification: the pair impulse computed from the endpoint array alone is the library `fullImpulse` of the reference step.  Forward: `φ u b (φ b a z) = φ u a z`
(`ReferenceFlow.comp`), with `z = physical s a i`, `refStep s false b i = φ b a z`; backward: `refStep s true u i = φ u b (physical s b i)` holds by definition. -/
theorem impulse_eq_fullImpulse (T pad Cdata cdata : ℝ) {N : ℕ} (s : PhysicalStep N)
    (hRD : RepulsiveData T pad Cdata cdata s.f) (hTR : TransportsReference T pad s.f s.φ)
    (ha : s.a ∈ Icc 0 T) (hb : s.b ∈ Icc s.a T) (back : Bool) (i j : Fin N) (hij : i ≠ j) :
    impulseAtEnd s.δ s.σ N back s.f s.φ s.a s.b
        (if back then physical s s.b i else refStep s false s.b i)
        (if back then physical s s.b j else refStep s false s.b j) =
      fullImpulse s back i j := by
  sorry

/-- (RT2) Coefficient versus scaled error (pure algebra on top of RT1).  For the array `Y` at `b` (`Y = refStep s false s.b` forward, `Y = physical s s.b` backward) and the all-sources coefficient
`c_i = coefficient … Y …`: if nothing was discarded the signed part is the full sum and `‖e_i - c_i.1‖ ≤ stepRemainder s back i` (`e_i = scaledError s back (stepFinish s back) i`);
if something was discarded then `ell ≤ ‖c_i‖` (the last coordinate is `ell` times the number of discards). -/
theorem coefficient_vs_error (T pad Cdata cdata : ℝ) {N : ℕ} (s : PhysicalStep N)
    (hRD : RepulsiveData T pad Cdata cdata s.f) (hTR : TransportsReference T pad s.f s.φ)
    (ha : s.a ∈ Icc 0 T) (hb : s.b ∈ Icc s.a T) (back : Bool) (ell bound : ℝ) (hell : 0 < ell) (hbound : 0 ≤ bound)
    (i : Fin N) :
    let Y : Config N := if back then physical s s.b else refStep s false s.b
    let c := coefficient s.δ s.σ back ell bound s.f s.φ s.a s.b Y Finset.univ i
    (c.2 = 0 → ‖scaledError s back (stepFinish s back) i - c.1‖ ≤ stepRemainder s back i) ∧
    (c.2 ≠ 0 → ell ≤ ‖c‖) := by
  sorry

/-- (RT3) Full-measure set of arrays whose pairs avoid the exceptional sets of `shell_taylor`.  If `Ex ⊆ Phase × Phase` is `μ ⊗ μ`-null then `{Z | ∃ i ≠ j, (Z i, Z j) ∈ Ex}` is `Measure.pi`-null
(finite union, each is the preimage of `Ex` under the pair projection, `measurePreserving` onto `μ ⊗ μ`: `MeasureTheory.measurePreserving_eval_prod`-type or `Measure.pi` marginal).
Output a measurable null superset so that it can be removed from `G` without losing `SampleGood`. -/
theorem pairs_avoid_null {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (Ex : Set (Phase × Phase))
    (hEx : (μ.prod μ) Ex = 0) :
    ∃ Bad : Set (Config N), MeasurableSet Bad ∧ (Measure.pi (fun _ : Fin N => μ)) Bad = 0 ∧
      ∀ Z, Z ∉ Bad → ∀ i j : Fin N, i ≠ j → (Z i, Z j) ∉ Ex := by
  sorry

/-- (RT4) Correction 2026-12-24 (remark of dot P, accepted by the chief): NOT SUFFICIENT AS STATED.  In the branch of large increments the pair can enter the ball of the shell from outside,
so `shellVisit` at `(Y,Y')` does not control `P(Y+Ue,Y'+Ue')`.  The paper uses the tests at BOTH arrays (forward test at `y`, backward test at `Z(b)`) and the comparability of
`‖e_i(b)‖` and `‖e_i^back(a)‖` (bi-Lipschitz reference flow in scaled variables).  To be replaced by a two-array version (dot P); the text below is kept for the small increments.
Deterministic pair estimate (all increments).  Let `(Y, Y')` be a pair for which the conclusions of `shell_taylor` hold (genuine derivative and Taylor bound for small increments),
`e, e'` arbitrary scaled errors, `c, c'` flagged coefficients and `Rr, Rr' ≥ 0` with `(c.2 = 0 → ‖e - c.1‖ ≤ Rr)`, `(c.2 ≠ 0 → ell ≤ ‖c‖)` (same for `c'`).  Then
`|P(Y + Ue, Y' + Ue') - P(Y, Y') - g(Y,Y') c.1 - g(Y',Y) c'.1| ≤ B'(M(Y,Y',C₁‖c‖/ell) + M(Y',Y,C₁‖c'‖/ell) + (U/ell) I (Rr + Rr'))`.
Cases: (i) both unflagged and `‖e‖+‖e'‖ ≤ small·ell`: Taylor (shell_taylor last conjunct) with `M` monotone in `w` and `M(a+b) ≤ M(2a)+M(2b)` (`M` is monotone in `w` and `I`, annulus are symmetric by GG0),
replace `e` by `c.1` in the linear term at cost `B (U/ell) I Rr`; (ii) otherwise one of the increments is `≥ small·ell/2`: then the unflagged one has `Rr ≥ small·ell/2 - ‖c‖` ... split `‖c‖ ≤ ell/2` (then `Rr ≥ ...`, so `U I ≤ (2/small)(U/ell) I Rr`)
and `‖c‖ > ell/2` (then `U I ≤ 2 M(w)/(…)` with `M(w) ≥ U w min(w,1) I`); sup bound `|P| ≤ B U I` bounds both values of `P`.  The same statement bounds the flagged cases because `M(C₁ ‖c‖/ell) ≥ U C₁ min(C₁,1) I` when `‖c‖ ≥ ell`.
`C₁ = 4/small + 4`, `B' = 8 B (1 + 1/small)`.  [R: case analysis only, ~120 lines] -/
theorem pair_remainder_deterministic (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (ball B small : ℝ)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (hB : 0 < B) (hsmall : 0 < small) (hsmall' : small ≤ 1)
    (Y Y' : Phase)
    (hbound : 0 ≤ shellVisit δ N late sh.r ball φ t Y Y' ∧
      |shellPrimitive δ N late sh f φ t Y Y'| ≤ B*shellU δ N sh.r*shellVisit δ N late sh.r ball φ t Y Y' ∧
      |shellPrimitive δ N late sh f φ t Y' Y| ≤ B*shellU δ N sh.r*shellVisit δ N late sh.r ball φ t Y Y')
    (hgrad : ‖shellGradient δ N late sh f φ t Y Y'‖ ≤ B*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t Y Y' ∧
      ‖shellGradient δ N late sh f φ t Y' Y‖ ≤ B*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t Y Y')
    (hsmallTaylor : ∀ e e' : Phase, (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
      |shellPrimitive δ N late sh f φ t (Y+stepUnscale N e) (Y'+stepUnscale N e') - shellPrimitive δ N late sh f φ t Y Y' -
          shellGradient δ N late sh f φ t Y Y' e - shellGradient δ N late sh f φ t Y' Y e'| ≤
        B*shellTaylorCost δ N late sh ball φ t Y Y' ((‖e‖+‖e'‖)/shellEll δ N late sh.r))
    (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) :
    ∃ C₁ B' : ℝ, 0 < C₁ ∧ 0 < B' ∧ ∀ (e e' : Phase) (c c' : Phase × ℝ) (Rr Rr' : ℝ), 0 ≤ Rr → 0 ≤ Rr' →
      (c.2 = 0 → ‖e-c.1‖ ≤ Rr) → (c.2 ≠ 0 → shellEll δ N late sh.r ≤ ‖c‖) →
      (c'.2 = 0 → ‖e'-c'.1‖ ≤ Rr') → (c'.2 ≠ 0 → shellEll δ N late sh.r ≤ ‖c'‖) →
      |shellPrimitive δ N late sh f φ t (Y+stepUnscale N e) (Y'+stepUnscale N e') - shellPrimitive δ N late sh f φ t Y Y' -
          shellGradient δ N late sh f φ t Y Y' c.1 - shellGradient δ N late sh f φ t Y' Y c'.1| ≤
        B'*(shellTaylorCost δ N late sh ball φ t Y Y' (C₁*‖c‖/shellEll δ N late sh.r) +
          shellTaylorCost δ N late sh ball φ t Y' Y (C₁*‖c'‖/shellEll δ N late sh.r) +
          (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t Y Y'*(Rr+Rr')) := by
  sorry

/-- (RT5) Transfer of fixed-step events.  For each step `ab` of a finite family let `E ab ⊆ Config N` be measurable with `productLaw f ab.2 N (E ab)ᶜ ≤ ofReal (C₀ exp(-c₀ p))`, `c₀ > B + 3`
(the confidence of the shell tests is an INPUT, `a₀ := B + 4 + meshPower`).  Then outside a set of `productLaw f 0 N`-measure `≤ C exp(-c p)` the ACTUAL array at the launch time pushed by the reference flow lies in `E ab` for every step with `ab.2 ≤ stopTime`:
`(φ ab.2 ab.1 (particleFlow ab.1 Z i))_i ∈ E ab` (forward) and `particleFlow ab.2 Z ∈ E' ab` (backward).  Apply `transferred_tests` (one application per step: `times = {ab.1}`, resp. `{ab.2}`,
`A = {(t,Z) | t = ab.1 ∧ (φ ab.2 ab.1 (Z i))_i ∉ E ab}`, measurable by continuity of `φ ab.2 ab.1` (`ReferenceFlow.joint_continuous`); its probability under `productLaw f ab.1 N` equals
`productLaw f ab.2 N (E ab)ᶜ` by `TransportsReference.2` and `Measure.pi_map_pi`), then the union over the `≤ N^meshPower` steps absorbed in `c` (`stop_grid_absorb`). -/
theorem transfer_step_events (δ σ T pad Cdata cdata B c₀ C₀ : ℝ) (meshPower : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) (hB : 0 < B) (hc₀ : B+3+meshPower < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
    (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T) →
    ∀ (E E' : ℝ × ℝ → Set (Config N)), (∀ ab, MeasurableSet (E ab) ∧ MeasurableSet (E' ab)) →
    (∀ ab ∈ steps, productLaw f ab.2 N (E ab)ᶜ ≤ ENNReal.ofReal (C₀*Real.exp (-c₀*likelihoodScale δ N)) ∧
      productLaw f ab.2 N (E' ab)ᶜ ≤ ENNReal.ofReal (C₀*Real.exp (-c₀*likelihoodScale δ N))) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ ∀ Z ∈ G, ∀ ab ∈ steps,
      ab.2 ≤ stopTime δ σ T B f Z →
        (fun i => φ ab.2 ab.1 (particleFlow δ σ ab.1 Z i)) ∈ E ab ∧ particleFlow δ σ ab.2 Z ∈ E' ab := by
  sorry

/-- (RT6) `SampleGood` is stable under finite intersection with polynomially many sets: if `G_k`, `k ∈ ι` (`|ι| ≤ N^m`), are `SampleGood δ c₀ C₀ μ` then the intersection is `SampleGood δ c C μ`
for `c < c₀` and `C = C₀`, `N ≥ N₀` (`N^m ≤ exp((c₀ - c) p)`, `Measure.iUnion_le`-type union bound). -/
theorem sampleGood_inter (δ c₀ C₀ c : ℝ) (m : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hC₀ : 0 < C₀) (hc : 0 < c) (hcc : c < c₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure (Config N)) {ι : Type} (I : Finset ι) (G : ι → Set (Config N)),
      I.card ≤ N^m → (∀ k ∈ I, SampleGood δ c₀ C₀ μ (G k)) →
      SampleGood δ c C₀ μ (⋂ k ∈ I, G k) := by
  sorry

/-- (RT7) Number of shell tests: the decomposition has `≤ C logScale N` shells, two lags each, two directions; so `≤ 4 C logScale N + 2` test families per step, each producing a retained list with
`≤ C' L^K p` removed labels and the further-deletion tolerance of `shell_variation_test`.  Order of constants (corrected 2026-12-24): `shell_variation_test` gives `B, C, K` first, then `Cdel, Kdel` are chosen. In the old order it took `Cdel, Kdel` BEFORE its output constants `C, K`,
but the intersected list `S*` has `|S₀^(k) \ S*| ≤ (#shells)·C·L^K p` where `C,K` are the OUTPUT constants; so `Cdel ≥ #shells · C(Cdel)` is needed, and the statement does not let one solve this.
With the corrected quantifier order (`∃ B C K` first, `∀ Cdel Kdel` afterwards) this lemma is the pure bookkeeping: `Cdel := Cstep·C_comp + m·C + 1`, `Kdel := max K Kstep + 2`. -/
theorem retained_list_bookkeeping (Cm Cvt Cstep Ccomp : ℝ) (K Kstep : ℕ) (hCm : 0 ≤ Cm) (hCvt : 0 ≤ Cvt)
    (hCstep : 0 ≤ Cstep) (hCcomp : 0 ≤ Ccomp) :
    ∃ Cdel : ℝ, 0 < Cdel ∧ ∃ Kdel : ℕ, ∀ (δ : ℝ) (N m : ℕ), 2 ≤ N → (m:ℝ) ≤ Cm*logScale N →
      (m:ℝ)*(Cvt*logScale N^K*likelihoodScale δ N) +
          Ccomp*logScale N*(Cstep*logScale N^Kstep*likelihoodScale δ N) ≤
        Cdel*logScale N^Kdel*likelihoodScale δ N := by
  sorry

/-- (RT8) Assembly of `restart_step_test` (tuning = the tuning of `short_step_comparison`, which legitimately sits upstream: `Step` does not import `Restart`).
Order: (i) `tuning` from `short_step_comparison`; for `B, meshPower` obtain its `C₃ c₃ K₃ N₃` and `G₃` on the steps, `S₃` with `GeometricStepOutput`; (ii) `Cdel, Kdel` (RT7);
(iii) for every step and each of the `≤ 4m+2` shell tests apply `shell_variation_test` with confidence `a₀`, forward at `b` on the array `Y = refStep s false b` (events `E`, transferred from time `a`)
and backward on `physical s b` (events `E'`); `clipped_coefficient_test` is inside it; (iv) RT5 + RT6 give `G ⊆ G₃ ∩ ...`, intersected with `goodInitial` and with the RT3 full-measure sets (`pairs_avoid_null` applied to the exceptional set of `shell_taylor`,
its image under the transfer is null because the transfer is measure preserving);
(v) `S* = ⋂ S₀^{(k)}`, `S' = S₃ ∩ S*` minus whole components of the removed labels (RT0): `GeometricStepOutput s S' (max C₃ …) …` and the first two outputs follow from those of `short_step_comparison` by monotonicity in `S` (nonnegative sums);
(vi) endpoint error: `restartEndpointError χ s S' = ∑_{i<j ∈ S'} (P(physical b) - P(Y))` with `P = primitiveP … nearForce`; CP1 splits `P = P_K₀ + ∑_{shell, late} P_shell`; tiny ball (deterministic, both arrays) handles `P_K₀`;
for each shell RT4 (using RT2 for `c_i`, `R_i = stepRemainder`) bounds the pair differences by the signed sum `∑_{i≠j} g c_i.1` (first conjunct of `shell_variation_test`, `back = false`, `S = S'`, deletion within budget by RT7),
the positive costs `∑ M(C₁‖c_i‖/ell)` (second conjunct; for the pair `(i,j)` with the second increment use `M(Y',Y,·)` and symmetry of `I`, `annulus`) and `∑_{i≠j} (U/ell) I R_i ≤ (max row) ∑_i stepRemainder_i`
(third conjunct times `∑_{i ∈ S'} stepRemainder ≤ C L^K D`, which is conjunct 1 of the output of `short_step_comparison`): `L^{2K} (coreM τ + τ²) D ≪ p D N^{-γ}`; the sum over `≤ C L` shells and two lags costs one more factor `L`. -/
theorem restart_step_test_assembly (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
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
          (∀ back, (∑ i ∈ S, ((maxStepError s back i)^2+stepRemainder s back i)) ≤
            C*logScale N^K*spacingD N ∧
            stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N) ∧
          |restartEndpointError χ s S| ≤
            likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ) := by
  sorry

end PartRT

/-! ## Part IP. `inner_primitive_comparison` -/

section PartIP

/-- (IP0) Facts on `shortIntervals` (pure): for `0 ≤ t`, `c = stepLength tuning N > 0`: consecutive (`(l[k]).2 = (l[k+1]).1`), `(l.head).1 = 0`, `(l.last).2 = t`, each `ab` has `0 ≤ ab.1 ≤ ab.2 ≤ t` and
`ab.2 - ab.1 ≤ c`, and `l.length = ⌈t/c⌉₊ ≤ t/c + 1`.  (Straight from the `List.range`/`min` formula; `Nat.ceil_lt_add_one`.) -/
theorem shortIntervals_facts (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) :
    (∀ ab ∈ shortIntervals tuning N t, 0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ t ∧ ab.2-ab.1 ≤ stepLength tuning N) ∧
    ((shortIntervals tuning N t).length:ℝ) ≤ t/stepLength tuning N+1 ∧
    (∀ F : ℝ → ℝ, ((shortIntervals tuning N t).map (fun ab => F ab.2-F ab.1)).sum = F t-F 0) := by
  sorry

/-- (IP1) Exact reference identity for one pair on one step (A01, `primitive_transport`, applied at every base time `u ∈ [a,b]` with the group law `φ u' u (φ u a z) = φ u' a z`;
`intervalIntegral.integral_eq_sub_of_hasDerivAt` with the continuous derivative `-q cs + B`).  Requires `averagingWindow T pad τ u` for `u ∈ [a,b]`, i.e. `b + τ` inside the padded window (`avgTau_window`).
`K = nearForce χ δ σ N` is continuous, odd, bounded (`RadialCutoff`, `coreForce_bound_proof`). -/
theorem pair_primitive_ftc (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → ∀ z z' : Phase,
      charge N * ∫ u in a..b, centredScore f (nearForce χ δ σ N) u (φ u a z) (φ u a z') =
        (∫ u in a..b, primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u (φ u a z) (φ u a z')) -
          (primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) b (φ b a z) (φ b a z') -
            primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) a z z') := by
  sorry

/-- (IP2) Deterministic one-step identity on the retained list (no probability): with `P = primitiveP … nearForce … avgTau b`, `P_a` at `a`, and `Ye = refStep s false`,
`|q ∑_{i<j ∈ S} ∫_{Icc a b} cs(physical u) - (pairSum S P_a (physical a) - pairSum S P_b (physical b) + ∫_a^b pairSum S B_u (Ye u))| ≤ stepAbsoluteError χ s S false + |restartEndpointError χ s S|`.
Proof: `stepAbsoluteError` is the sum of `∫ |cs(phys) - cs(ref)|`; IP1 for each pair gives the reference part; `physical s s.a = Ye s.a` and `restartEndpointError = pairSum S P (physical b) - pairSum S P (Ye b)`;
`|∫ g - ∫ h| ≤ ∫ |g-h|` needs integrability of `u ↦ cs(physical u)`, `cs(ref u)` on `Icc a b` (bounded by the sup of `nearForce` and `score`, measurable by `physical_continuous`, `refStep_continuousOn`). -/
theorem step_inner_identity (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N),
      |charge N * (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
          ∫ u in Icc s.a s.b, centredScore s.f (nearForce χ δ σ N) u (physical s u i) (physical s u j)) -
        ((pairSum S (primitiveP s.f s.φ (nearForce χ δ σ N) N (avgTau δ N) s.a) (physical s s.a) -
          pairSum S (primitiveP s.f s.φ (nearForce χ δ σ N) N (avgTau δ N) s.b) (physical s s.b)) +
          ∫ u in s.a..s.b, pairSum S (primitiveB s.f s.φ (nearForce χ δ σ N) N (avgTau δ N) u) (refStep s false u))| ≤
        stepAbsoluteError χ s S false + |restartEndpointError χ s S| := by
  sorry

/-- (IP3) Remaining pairs of a step: the pairs `i < j` neither inside `S` nor inside a large component are small in the integrated actual work (paper l.820-826):
(a) centring terms of omitted labels: `O_L(p D R)`; (b) small components meeting an omitted label: absolute work `O_L(p(s² + s D))` by the last clause of `GeometricStepOutput` and `q r |K_ε(r)| ≲ s²`
(`scatterS`, `coreForce_bound_proof`); (c) pairs of different components: Bernstein on `d ≤ r ≤ 2R` with individual bound `C D` gives absolute rows `O_L(R + pD)` per unit time; times the step length `D` and the `p` omitted labels the total is `p D (R + pD) ≪ pD`.
Statement is the form needed downstream.
These tests are on the ACTUAL array at the fixed step, probability by `transferred_tests` (RT5-style, `A` a finite union of explicit measurable events). [R: the Bernstein test (c) is not in the library; needs a new `product test` on the pair-rate rows] -/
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

/-- (IP4) The `B`-term: `∑_steps ∫_a^b pairSum S_k B_u (Ye u) du` is `≪ p`.  Per step: for `u ∈ [a,b]` the array `Ye u = φ u a (physical a)` has law `productLaw f u N` (transfer), the list `S` is replaced by `univ` and the difference
is bounded by absolute rows `τ|B|` (CP5 at time `u`) and the crude bound (CP4) exactly as in canonical_primitive_test's deletion clause (`pairSum_remove_bound`, `canonical_arith`);
`|pairSum univ B_u| ≤ p N^{-γ}` off an exceptional set of times `u` of measure `≤ e^{-p}` (Fubini in `(u, Z)` of the explicit measurable event `{|pairSum univ B_u (Ye u)| > p N^{-γ}}` + Markov in `a`;
or directly `transferred_tests` on the actual array with the event `{(u,Y) | |pairSum univ B_u (φ-shifted Y)| > p N^{-γ}}`), while on the exceptional times use the crude bound times their length.  Result per step `≤ D · p N^{-γ}`.  [R] -/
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

/-- (IP5) Endpoint lists: `pairSum S_k P_t (particleFlow t Z)` for the retained list `S_k` of a step equals `pairSum canon P_t` up to `≪ p N^{-γ}`
(CP6 + CP5 + CP4 + CP7 on the actual array at the mesh time `t = ab.1 or ab.2`; the canonical event at the finitely many step endpoints is transferred with RT5-type argument, the family `E t = G_t` is a measurable set for each `t` by `SampleGood`),
and `|pairSum canon P_t| ≤ p N^{-γ}` by `CanonicalRows`.  The telescoping needs the same quantity with opposite signs in adjacent steps; if the retained lists `S_k ≠ S_{k+1}` differ, the difference is a list change,
`≪ p D N^{-γ}`-sized by the rows (`rows ≤ D N^{-γ}` times `≤ C L^K p` changed labels), so the sum over `T/D` steps is `≪ p N^{-γ}`.  This lemma is the list-change estimate between two lists: for any `S₁ S₂ ⊆ univ` with `N - |S_i| ≤ C L^K p`,
`|pairSum S₁ P Z - pairSum S₂ P Z| ≤ C' L^K p D N^{-γ}` when `Z` satisfies the rows of `CanonicalRows` and the crude bound, `S₁ ∪ S₂ ⊆ canon ∪ (≤ C L^K p labels)`. -/
theorem list_change_bound (δ σ : ℝ) (χ : ℝ → ℝ) (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (Z : Config N) (canon S₁ S₂ : Finset (Fin N)) (γ Cc Crude : ℝ) (m : ℝ)
    (hrows : CanonicalRows δ σ χ f φ t Z canon γ)
    (hcrude : ∀ z z', |primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t z z'| ≤ Crude)
    (hm₁ : ((canon \ S₁).card:ℝ) + ((S₁ \ canon).card:ℝ) ≤ m) (hm₂ : ((canon \ S₂).card:ℝ) + ((S₂ \ canon).card:ℝ) ≤ m) :
    |pairSum S₁ (primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t) Z -
        pairSum S₂ (primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t) Z| ≤
      2*m*(spacingD N*(N:ℝ)^(-γ))+2*m^2*Crude := by
  sorry

/-- (IP6) Assembly of `inner_primitive_comparison`.  `tuning` from `short_step_comparison` (the same tuning as `restart_step_test`); fixed times `t ∈ mesh`; steps `steps := ⋃_{t ∈ mesh} shortIntervals tuning N t` (card `≤ N^meshPower · (T/c + 1) ≤ N^{meshPower + 1}`, IP0).
First conjunct: `largeLabels` card from `GeometricStepOutput` (first clause) of `short_step_comparison` for `steps`; integrability: bounded measurable integrand on a compact interval.
Third conjunct: `∫_{Icc 0 t} scoreSum = ∑_{ab ∈ shortIntervals} ∫_{Icc ab.1 ab.2}` (additivity, `Icc` vs `Ioc` null points: `MeasureTheory.integral_Icc_eq_integral_Ioc`, `intervalIntegral.sum_integral_adjacent_intervals`), and per step
`∫ scoreSum(physical) = largeStepWork + [q ∑_{i<j ∈ S} ∫ cs] + [remaining pairs]` (partition of pairs; `S` from `restart_step_test` is a union of whole components disjoint from `largeLabels`, so the large pairs and the `S`-pairs are disjoint);
the bracket is IP2 with `stepAbsoluteError ≤ C L^K R` (from restart_step_test).  Quantifier check: per step `L^K R` is `≫ D`, but summed over `T/D` steps it gives `T L^K R/D = L^K N^{1/6-δ/4}`, which is `≪ p = N^{1/6-δ/8}` (margin `N^{-δ/8}`), as in the paper (`R ≪ pD`); so the final exponent satisfies `γ < δ/8`.
Sum the IP2 right sides over steps; the `P` endpoint terms telescope up to IP5 (list change), the `B` integrals are IP4, the remaining pairs IP3, the endpoint error `|restartEndpointError| ≤ p D N^{-γ}` from `restart_step_test`; `pairSum S_0 P_0 (Z)` and `pairSum S_last P_t` are `≤ p N^{-γ}` by the canonical test at `0` and `t` (CanonicalRows, applied to the actual array via transfer).
Then `|∫ scoreSum - largeWork| ≤ ∑_steps (…) ≤ (T/D + 1)·(p D N^{-γ'}) + T R/D·C L^K + 2 p N^{-γ} ≤ p N^{-γ''}`. -/
theorem inner_primitive_comparison_assembly (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ mesh : Finset ℝ, mesh.card ≤ N^meshPower →
      (∀ t ∈ mesh, t ∈ Icc 0 T) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G,
        ∀ t ∈ mesh, t ≤ stopTime δ σ T B f Z →
          (∀ ab ∈ shortIntervals tuning N t,
            ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤
              C*likelihoodScale δ N) ∧
          IntegrableOn (fun u => scoreSum f (nearForce χ δ σ N) u
            (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
          |(∫ u in Icc 0 t, scoreSum f (nearForce χ δ σ N) u
            (particleFlow δ σ u Z))-largeWork χ δ σ t tuning f φ Z| ≤
            likelihoodScale δ N*(N:ℝ)^(-γ) := by
  sorry

end PartIP

/-! ## Part CC. `clipped_coefficient_test` -/

section PartCC

/-- LOCAL DEFINITION: the labels that meet `i` (distance `< side`) at some time of `[a,b]` on the reference array launched from the endpoint array at `b`
(the reference-only near encounter graph of the paper, `I:coeff`).  Everything else is an "exterior" source. -/
noncomputable def localSet {N : ℕ} (side : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (Z : Config N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun k => k ≠ i ∧ ∃ u ∈ Icc a b, ‖(φ u b (Z i)).1-(φ u b (Z k)).1‖ < side)

/-- (CC1) Exterior impulses are below the clipping threshold (deterministic).  For `k ∉ localSet`, on `[a,b]` the reference distance is `≥ side = c₀ D`, so
`‖A_ik‖ ≤ q D (side^{-2} + C) ≤ (C/c₀²) D²` (`coreForce_bound_proof`; `‖E‖ ≤ C` from `outer_force_rows`/`reference_field_lip`, `b-a ≤ D`); hence `clipImpulse ell (B D²) A = (A, 0)` for `B ≥ C/c₀²`. -/
theorem exterior_below_clip (δ σ T pad Cdata cdata : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N → ∀ back : Bool, ∀ (Z : Config N) (i k : Fin N),
      k ≠ i → k ∉ localSet (stepSide tuning N) φ a b Z i → ∀ ell : ℝ, 0 ≤ ell →
        ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖ ≤ B*(spacingD N)^2 ∧
        clipImpulse ell (B*(spacingD N)^2) (impulseAtEnd δ σ N back f φ a b (Z i) (Z k)) =
          (impulseAtEnd δ σ N back f φ a b (Z i) (Z k), 0) := by
  sorry

/-- (CC2) Exterior sums over a FIXED class `J` (`I:ext`): `max_i ‖∑_{k ∈ J, exterior} A_ik‖ ≲_L p D²` and `∑_i ‖·‖² ≲_L N D⁴ = D`.  Test on the product array at `b`: the exterior set depends on the whole reference path of the pair (two marks),
so condition on the mark of `i` and use the conditional Bernstein/GLZ of P-type (`pair_glz`, `conditional_signed_test` with `X_k = A_ik 1[ext]` centred by the exact cancellation of `q coreForce` against `(N-1)^{-1}E`:
`∫ q coreForce(x_i - x) f_u(x,v) dx dv = (N-1)^{-1} E(x_i) + O(q)` on exterior region, error `q D · core`-size absorbed in `p D²`); row tails by `omit_rows` for the support indicator.  [R: ~250 lines, split mean / variance / assembly] -/
theorem exterior_impulse_sums (δ σ T pad Cdata cdata a₀ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N → ∀ back : Bool, ∀ J : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G, ∃ S : Finset (Fin N),
        ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∀ i ∈ S, ‖∑ k ∈ J.filter (fun k => k ≠ i ∧ k ∉ localSet (stepSide tuning N) φ a b Z i),
            impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖ ≤
          C*logScale N^K*likelihoodScale δ N*(spacingD N)^2) ∧
        (∑ i ∈ S, ‖∑ k ∈ J.filter (fun k => k ≠ i ∧ k ∉ localSet (stepSide tuning N) φ a b Z i),
            impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖^2) ≤ C*logScale N^K*(N:ℝ)*(spacingD N)^4 := by
  sorry

/-- (CC3) Bounded local degree: after omitting `O_L(p)` labels, every retained row has `≤ C L` local encounters (and the omitted set contains no label whose encounter list is long: `omit_rows` applied to the
indicator `U(z,z') = P(some `u ∈ [a,b]`, `‖rel‖ < side`)` is NOT a function of the marks alone -- use the two-time mass `two_time_mass` on a grid of times of mesh `side/(L·speed)`; mean `N · side³ ≲ c₀³`, cap `B (1+...)`).
[R: reduce to `omit_rows` with `U` = the grid-union indicator and a deterministic comparison for speeds `≤ C L`, which holds on the retained set by the likelihood stop] -/
theorem local_degree (δ σ T pad Cdata cdata a₀ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G, ∃ S : Finset (Fin N),
        ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        ∀ i ∈ S, ((localSet (stepSide tuning N) φ a b Z i).card:ℝ) ≤ C*logScale N^K := by
  sorry

/-- (CC4) Encounter prices on the reference array at `b` (`I:prices`, the reference-array analogue of `EdgePrices`/C8 for a fresh product array; `geometric_step_tests` is for the ACTUAL array):
`∑_{i ∈ S} ∑_{k ∈ localSet i} min(‖A_ik‖, ell + 2 B D²)² ≤ C L^K D` for every `ell ≤ 1` (the sum is monotone in `ell`, take `ell = 1`).  Dyadic prices over pair radius/speed
(`two_time_mass`, `disjoint_tuple_test` for the pair-indexed sum, tuples `{i,k}`, `d = 2`); local pair impulse `‖A‖ ≲ q/(ρ v) + qD(…)`.  [R: ~300 lines, the hardest piece of this theorem] -/
theorem encounter_prices (δ σ T pad Cdata cdata a₀ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N → ∀ back : Bool,
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G, ∃ S : Finset (Fin N),
        ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∑ i ∈ S, ∑ k ∈ localSet (stepSide tuning N) φ a b Z i,
          (min ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖ (1+2*B*(spacingD N)^2))^2) ≤
            C*logScale N^K*spacingD N := by
  sorry

/-- (CC5) Clip algebra (pure): `‖clipImpulse ell b A‖ ≤ min ‖A‖ (ell + 2b)` and the last coordinate is `0` or `ell`; for a list of sources `‖∑ clip‖ ≤ ∑ ‖clip‖` (`Phase × ℝ` norm). -/
theorem clip_bounds (ell bound : ℝ) (hell : 0 ≤ ell) (hb : 0 ≤ bound) (A : Phase) :
    ‖clipImpulse ell bound A‖ ≤ min ‖A‖ (ell+2*bound) ∧
    ((clipImpulse ell bound A).2 = 0 ∨ (clipImpulse ell bound A).2 = ell) ∧
    ((clipImpulse ell bound A).2 ≠ 0 → ell+2*bound < ‖A‖) := by
  sorry

/-- (CC6) Assembly of `clipped_coefficient_test`: `B` of CC1 (and `B ≥ 1`); retained list `S = S₁ ∩ S₂ ∩ S₃` of CC2, CC3, CC4 (removed sets add, `K` the max of the three).
For `i ∈ S`: `c_i = ∑_{k ∈ J} clip(A_ik) = (∑_{ext} A_ik, 0) + ∑_{local ∩ J} clip(A_ik)` (CC1), so `‖c_i‖ ≤ C L^K p D² + C L^K (ell + 2 B D²)` ≤ `C L^K (ell + p D²)`; for the squares
`‖c_i‖² ≤ 2‖ext‖² + 2 deg_i ∑_{k local} ‖clip‖²` with `‖clip‖² ≤ min(‖A‖, ell+2BD²)²` (CC5, CC4; `ell + 2BD² ≤ 1 + 2BD²`) so `∑_i ‖c_i‖² ≤ C L^K (N D⁴ + L^K D) ≤ C L^K D` (`N D⁴ = D`). -/
theorem clipped_coefficient_test_assembly (δ σ T pad Cdata cdata a₀ Cstep : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a₀) (hCstep : 0 < Cstep) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
    ∀ back : Bool, ∀ ell : ℝ, (N:ℝ)^(-6:ℝ) ≤ ell → ell ≤ 1 →
    ∀ J : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧
      ∀ Z ∈ G, ∃ S : Finset (Fin N),
        ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∀ i ∈ S, ‖coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z J i‖ ≤
          C*logScale N^K*(ell+likelihoodScale δ N*(spacingD N)^2)) ∧
        (∑ i ∈ S, ‖coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z J i‖^2) ≤
          C*logScale N^K*spacingD N := by
  sorry

end PartCC

end RepulsiveChaos.RestartProofs
