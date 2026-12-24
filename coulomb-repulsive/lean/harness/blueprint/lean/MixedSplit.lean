import RepulsiveChaos.Blocks.MixedEndpoint
import RepulsiveChaos.Blocks.Exterior
import RepulsiveChaos.Blocks.Entries.Basic

/-!
# Split of MI4 (`mixed_integral_inequality`) into 29 lemmas (MS0-MS27, MS11 has two parts)  (D32 = BLOCKING-D2b section D32, steps 1-4)

Notation: `ε = coreRadius δ N`, `g = groupRadius N` (the radius `b` of the text), `W = bumpW δ N`, `s² = scatterS δ N ^ 2 = charge N / ε`, `λ = s²/W² = localLambda δ N`,
`L = logScale N`, `k = blockBudget b`, `H = blockH N`, `d0 = b.C₀ * H`, `B u = blockActive b es u`, `J = {j ∉ initialBlockSet b}` (`mixedJ`), `e_j = enterMoment b es j`.
`G = cutG χ ε g`, `G x = χ(‖x‖/g) • radialLog ε x`; `J(v) = velocityJ W v`.  For a pair `(i,j)` and `u`: `x = relX = X_i(u) - X̃_j(u)` (`continuedPosition`), `v = relVel = V_i(u) - v_j(0)`.
`Φ_ij = mixedTerm = ⟨G x, J v⟩` (`mixedTerm_eq_inner`).  The derivative of `Φ_ij` at `u ≠ e_j` is `mixedDeriv`:
`⟨DG(x)(V_i - w_j), J v⟩ + ⟨G x, DJ(v)(A_i)⟩`, `w_j = contVel` (= `V_j(u)` before the entry of `j`, `v_j(0)` after), `A_i = force ..` (`accelOf`).

Route (coordinator's correction, no jump sum):
1. (Part A) FTC for ONE pair on `[e_i, t]`: `Φ_ij(t) - Φ_ij(e_i) = ∫_{e_i}^t mixedDeriv` (absolutely continuous: `continuedPosition` is continuous and `C¹` off `e_j`; positions and velocities of the block path are `C¹`).
2. (Part D) Exchange of the finite sums with the integral: `mixedTest t = rows + s² ∫_0^t ∑_{i ∈ B u} ∑_{j ∈ J} mixedDeriv u i j du`, since `i ∈ B u ↔ e_i ≤ u` for `u ≤ t`.
   `rows = s² ∑_{i ∈ B t} ∑_{j ∈ J} Φ_ij(e_i)` is bounded by `mixed_endpoint_and_rows` (the SECOND clause, with `a i = e_i`), `|mixedTest t|` by its first clause.
3. (Parts B, C) Pointwise at fixed regular `u`, AFTER summation over `i, j`: `∑∑ mixedDeriv ≥ ¼ gainSum - errors`, `Y ≤ 10 s² gainSum`, where `Y = mixedY` is the integrand of `mixedImpulse`,
   `gainSum = ∑_{i∈B}∑_{j∈J} pairGain` with `pairGain x v = [‖x‖ ≤ g] ‖v‖² / ((ε+‖x‖)(W²+‖v‖²))`.  Errors: annulus `K L⁴ k/g`, exterior `K L⁴ extY/W²`, internal pairs `K L⁴ impY/W³`, cut-off differences `K L⁴ s² k²/(g W²)`;
   the rank-one loss is `≤ K L k λ · gainSum` (absorbed, `4 K L k λ ≤ 1` for `N ≥ N₀`, `mixed_small_scales`).  No budget is used per interval of constant `B` and there is no jump term.
4. (Part D) Integrate: `∫_0^t Y ≤ 40 (|mixedTest t| + |rows|) + 40 K L⁴ s² (k t/g + ∫ extY/W² + ∫ impY/W³ + s² k² t/(g W²))`; `t ≤ H`, `∫ extY ≤ blockExterior`, `∫ impY = blockImpulse`.

CORRECTION (accepted by the chief): the parent has the extra hypothesis `σ ≤ 1` (the force bound `F ≤ 2 s²/(ε+r)`, `F r ≤ s²` fails for `σ > 1`); `MixedSetting` carries it.
Edges checked for every lemma (see the docstrings): `x = 0` (`radialLog` has derivative `ε⁻¹ Id` there, `G` is `C¹` since `χ = 1` near `0`), `v = 0` (`J v = 0`, gain `0`), `j = i` after its entry (`x_ii ≠ 0`),
`u = e_j` and `u = b.len` (excluded: null set), `‖x‖ = g` and `‖x‖ = 2g` (`χ' = 0` there by smoothness and the plateaux), `B u = ∅`, `t = 0`, `k = 0`.
-/

namespace RepulsiveChaos.MixedSplit
open MeasureTheory Set
open Classical

noncomputable def cutG (χ : ℝ → ℝ) (ε g : ℝ) (x : Pos) : Pos := χ (‖x‖ / g) • radialLog ε x

section defs
variable {N : ℕ}

/-- The sources `j ∉ initialBlockSet b`. -/
noncomputable def mixedJ (b : PhysicalBlock N) : Finset (Fin N) := Finset.univ.filter (fun j => j ∉ initialBlockSet b)

noncomputable def relX (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i j : Fin N) : Pos :=
  (blockPath b u i).1 - continuedPosition b es u j

noncomputable def relVel (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : Pos :=
  (blockPath b u i).2 - (blockInitial b j).2

/-- Velocity of the continued source: `V_j(u)` before the entry of `j`, `v_j(0)` after. -/
noncomputable def contVel (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (j : Fin N) : Pos :=
  if u < enterMoment b es j then (blockPath b u j).2 else (blockInitial b j).2

noncomputable def accelOf (b : PhysicalBlock N) (u : ℝ) (i : Fin N) : Pos := force b.δ b.σ (blockPath b u) i

/-- Acceleration of `i` due to the labels of `B u` (other than `i`) and due to the labels outside `B u`. -/
noncomputable def accelInt (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i : Fin N) : Pos :=
  ∑ l ∈ (blockActive b es u).erase i, charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)

noncomputable def accelExt (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i : Fin N) : Pos :=
  ∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u), charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)

/-- The derivative formula of `Φ_ij` for a prescribed velocity `w` of the source. -/
noncomputable def mixedDerivWith (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (w : Pos) (u : ℝ) (i j : Fin N) : ℝ :=
  inner ℝ (fderiv ℝ (cutG χ (coreRadius b.δ N) (groupRadius N)) (relX b es u i j) ((blockPath b u i).2 - w))
      (velocityJ (bumpW b.δ N) (relVel b u i j)) +
    inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
      (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelOf b u i))

noncomputable def mixedDeriv (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i j : Fin N) : ℝ :=
  mixedDerivWith χ b es (contVel b es u j) u i j

noncomputable def mixedDerivSum (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b, mixedDeriv χ b es u i j

/-- The entry time of `i` if `i ∈ B t`, `0` otherwise (the `a` of `mixed_endpoint_and_rows`; always in `[0,t]`). -/
noncomputable def entryTime (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) (i : Fin N) : ℝ :=
  if i ∈ blockActive b es t then enterMoment b es i else 0

noncomputable def mixedRows (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) : ℝ :=
  (scatterS b.δ N) ^ 2 * ∑ i ∈ blockActive b es t, ∑ j ∈ mixedJ b, mixedTerm χ b es (entryTime b es t i) i j

/-- The main-term density of a pair: `[‖x‖ ≤ g] ‖v‖² / ((ε+‖x‖)(W²+‖v‖²))`. -/
noncomputable def pairGain (ε g W : ℝ) (x v : Pos) : ℝ :=
  if ‖x‖ ≤ g then ‖v‖ ^ 2 / ((ε + ‖x‖) * (W ^ 2 + ‖v‖ ^ 2)) else 0

noncomputable def gainSum (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
    pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N) (relX b es u i j) (relVel b u i j)

/-- Integrand of `mixedImpulse`. -/
noncomputable def mixedY (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
    physicalPairForce b.δ b.σ (blockPath b u) i j

/-- Integrand of the first summand of `blockExterior`. -/
noncomputable def extY (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u), physicalPairForce b.δ b.σ (blockPath b u) i j

/-- Integrand of `blockImpulse`. -/
noncomputable def impY (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ (blockActive b es u).filter (fun j => i < j),
    physicalPairForce b.δ b.σ (blockPath b u) i j * pairSpeed (blockPath b u) i j

/-- Regular times: not the end of the block, not an entry time of a source. -/
def RegTime (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : Prop :=
  u ∈ Ico 0 b.len ∧ ∀ j, u ≠ enterMoment b es j

/-- Everything about the block that the lemmas use (the hypotheses of `mixed_integral_inequality`, `N ≥ 2`, and `σ ≤ 1`). -/
structure MixedSetting (b : PhysicalBlock N) (es : List (GroupEntry N)) (t Cocc : ℝ) : Prop where
  two_le : 2 ≤ N
  delta_pos : 0 < b.δ
  delta_le : b.δ ≤ 1/100
  sigma_le : b.σ ≤ 1
  good : b.initial ∈ goodInitial b.δ b.σ
  len_nonneg : 0 ≤ b.len
  len_le : b.len ≤ blockH N
  valid : EntryTraceValid b es
  t_mem : t ∈ Icc 0 b.len
  card_le : (blockActive b es t).card ≤ blockBudget b
  packing : ∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
      ‖x - continuedPosition b es u j‖ ≤ 2 * groupRadius N)).card : ℝ) ≤ Cocc * (logScale N) ^ 3

end defs

/-- The numerical facts about the scales used everywhere: for `2 ≤ N`, `0 < δ ≤ 1/100`. -/
def ScalesOK (δ : ℝ) (N : ℕ) : Prop :=
  0 < coreRadius δ N ∧ coreRadius δ N ≤ groupRadius N ∧ 1 ≤ (coreRadius δ N)⁻¹ ∧ (coreRadius δ N)⁻¹ ≤ 4 * N ∧
    2 * groupRadius N ≤ 4 * N ∧ 0 < bumpW δ N ∧ bumpW δ N ≤ 1 ∧ 1 < logScale N

/-- (MS0) `ScalesOK δ N`.  [40 lines]
Route: `ε = N^(-2/3+δ) ≤ N^(-1/3) ≤ L N^(-1/3) = g` (`Real.rpow_le_rpow_of_exponent_le`, `L = log (2N) ≥ log 4 > 1`); `ε⁻¹ = N^(2/3-δ) ∈ [1, N]`; `2 g ≤ 2 L ≤ 4 N` (`Real.log_le_self`... `log (2N) ≤ 2N`, `N^(-1/3) ≤ 1`);
`W = N^(-1/12-δ/100) ∈ (0,1]`.  Positivity of `ε`, `W` is also `rs_core_pos'`, `rs_bump_pos'`. -/
theorem scalesOK (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (N : ℕ) (hN : 2 ≤ N) : ScalesOK δ N := by
  sorry

/-! ## Part A: calculus for one pair -/

/-- (MS1) `Φ_ij = ⟨G x, J v⟩` (`real_inner_smul_left`).  [5 lines] -/
theorem mixedTerm_eq_inner {N : ℕ} (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i j : Fin N) :
    mixedTerm χ b es u i j = inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
      (velocityJ (bumpW b.δ N) (relVel b u i j)) := by
  sorry

/-- (MS2) `G` is `C¹` (`0 < ε`, `0 < g`).  [60 lines]
Route: `ContDiff` is local (`contDiff_iff_contDiffAt`).  Near `0` (`‖x‖ < g`): `χ (‖x‖/g) = 1` (`hχ.inner`), so `G = radialLog ε` there, `C¹` by `radialLog_contDiff`.  At `x ≠ 0`: `χ` smooth (`hχ.smooth`),
`‖·‖` smooth at `x ≠ 0` (`contDiffAt_norm`), `radialLog` is `C²` at `x ≠ 0` (`rlog_contDiffAt_ne`); `ContDiffAt.smul`.  Edge `x = 0`: covered by the first case. -/
theorem cutG_contDiff (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε g : ℝ) (hε : 0 < ε) (hg : 0 < g) :
    ContDiff ℝ 1 (cutG χ ε g) := by
  sorry

/-- (MS3) Plateaux of the derivative: `DG = D radialLog` for `‖x‖ ≤ g` and `DG = 0`, `G = 0` for `‖x‖ ≥ 2g`.  [60 lines]
Route: for `‖x‖ < g` and `‖x‖ > 2g` `G` agrees with `radialLog` resp. `0` on a neighbourhood (`Filter.EventuallyEq.fderiv_eq`).  At `‖x‖ = g` and `‖x‖ = 2g` use `deriv χ r = 0` for `r ≤ 1` resp. `r ≥ 2`:
`χ` is smooth, constant on `Iic 1` resp. `Ici 2`, so the one-sided derivative is `0` (`HasDerivAt` from the left, `HasDerivWithinAt.congr`/`derivWithin_const`, unique derivative); the chain rule for `χ(‖x‖/g)` at `x ≠ 0`
gives `Dχ·(x/‖x‖)/g ⊗ radialLog` `= 0`. -/
theorem cutG_fderiv_plateaux (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε g : ℝ) (hε : 0 < ε) (hg : 0 < g) :
    (∀ x : Pos, ‖x‖ ≤ g → fderiv ℝ (cutG χ ε g) x = fderiv ℝ (radialLog ε) x) ∧
    (∀ x : Pos, 2 * g ≤ ‖x‖ → fderiv ℝ (cutG χ ε g) x = 0 ∧ cutG χ ε g x = 0) := by
  sorry

/-- (MS4) Size bounds with `K` depending on `χ` only: `‖G x‖ ≤ K L`, `‖DG x‖ ≤ K L/(ε+‖x‖)`, and the monotonicity defect
`⟨x-y, G x - G y⟩ ≥ -K L ‖x-y‖²/g` (for all `x y`; if neither is supported both sides are `0` or the right one is negative); and the Lipschitz bound `‖G x - G y‖ ≤ K L ‖x-y‖/(ε+‖x‖)` for all `x y`.  [4 sub-statements, 90 lines in total]
Route: `radialLog_size_14` with `A = 4N` (`ScalesOK`; `log (2+4N) ≤ 2 L` since `log 3 < L`): `‖radialLog‖ ≤ 28 L`, `‖D radialLog x‖ ≤ 28 L/(ε+‖x‖)` for `‖x‖ ≤ 2 g`; `‖G‖ ≤ ‖radialLog‖` on the support (`χ ∈ [0,1]`).
Annulus `g < ‖x‖ ≤ 2g`: `DG = χ D radialLog + (χ'(‖x‖/g)/g) (x/‖x‖) ⊗ radialLog`; `‖χ'‖_∞ < ∞` (`χ'` continuous with compact support in `[1,2]`: `Continuous.bounded_above_of_compact_support`), `1/g ≤ 3/(ε+‖x‖)` since `ε ≤ g` and `‖x‖ ≤ 2g`.
Defect: with `m = min (χ(‖x‖/g), χ(‖y‖/g))`: `⟨x-y,Gx-Gy⟩ = m ⟨x-y, G0x-G0y⟩ + (ω_x-m)⟨x-y,G0x⟩ - (ω_y-m)⟨x-y,G0y⟩`; first term `≥ 0` by `rlog_monotone`; the others vanish unless the point is supported (so `G0` is bounded there) and
`|ω_x-ω_y| ≤ ‖χ'‖ ‖x-y‖/g` (mean value).  Lipschitz: if `2‖x-y‖ ≥ ε+‖x‖` use `‖Gx‖+‖Gy‖ ≤ 2 K0 L`; else every point `z` of the segment has `ε+‖z‖ ≥ (ε+‖x‖)/2`, MVT with the derivative bound. -/
theorem cutG_bounds (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (δ : ℝ) (N : ℕ), 0 < δ → δ ≤ 1/100 → 2 ≤ N → ∀ x y : Pos,
      ‖cutG χ (coreRadius δ N) (groupRadius N) x‖ ≤ K * logScale N ∧
      ‖fderiv ℝ (cutG χ (coreRadius δ N) (groupRadius N)) x‖ ≤ K * logScale N / (coreRadius δ N + ‖x‖) ∧
      ‖cutG χ (coreRadius δ N) (groupRadius N) x - cutG χ (coreRadius δ N) (groupRadius N) y‖ ≤
        K * logScale N * ‖x - y‖ / (coreRadius δ N + ‖x‖) ∧
      -(K * logScale N * ‖x - y‖ ^ 2 / groupRadius N) ≤
        inner ℝ (x - y) (cutG χ (coreRadius δ N) (groupRadius N) x - cutG χ (coreRadius δ N) (groupRadius N) y) := by
  sorry

/-- (MS5) The block path: positions `C¹` with derivative the velocity, velocities `C¹` with derivative `force`; `continuedPosition` is continuous, `C¹` off `e_j`, with derivative `contVel`.  [70 lines]
Route: `blockPath_regular` (`HasDerivAt (blockPath b) (field ..)` for all `u`), `hasDerivAt_pi`, `HasDerivAt.fst/snd`-style as in `rescaled_paths_deriv` (`Blocks/Scaling/Paths.lean`); `field b.δ b.σ Z i = (Z i).2, force ..`  (`CoulombCutoff.particleField`);
`continuedPosition`: for `u < e_j` equal to the path on a neighbourhood (`Filter.EventuallyEq`), for `u > e_j` equal to the free flight on a neighbourhood; continuity at `e_j` by `Continuous.if_le`
(both branches agree at `u = e_j`: `(u - e_j) • v = 0`). -/
theorem continuedPosition_facts {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hg : b.initial ∈ goodInitial b.δ b.σ) (j : Fin N) :
    Continuous (fun u => continuedPosition b es u j) ∧
    (∀ u, u ≠ enterMoment b es j → HasDerivAt (fun u => continuedPosition b es u j) (contVel b es u j) u) ∧
    (∀ u i, HasDerivAt (fun u => (blockPath b u i).1) (blockPath b u i).2 u) ∧
    (∀ u i, HasDerivAt (fun u => (blockPath b u i).2) (accelOf b u i) u) := by
  sorry

/-- (MS6) `u ↦ accelOf b u i` is continuous: finite sum of `coreForce ∘ (X_i - X_l)`, `X_i(u) ≠ X_l(u)` for `l ≠ i` (`DistinctPositions`) and `coreForce ε σ` is continuous on `{x ≠ 0}` for every `σ`
(the two branches `ε^{-3} (‖x‖/ε)^{-σ} x` and `coulombKernel 1 x = ‖x‖⁻³ • x` agree at `‖x‖ = ε`; `Real.continuousAt_rpow_const`).  The library has the continuity of `coreForce ε σ` only for `0 < σ < 1` (`coreForce_bound`, `Infra/Flow.lean`);
here we need it away from `0` for all `σ`, which is the same proof.  [50 lines] -/
theorem accelOf_continuous {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hε : 0 < coreRadius b.δ N) (i : Fin N) :
    Continuous (fun u => accelOf b u i) := by
  sorry

/-- (MS7) `mixedDerivWith` is continuous in `u` for a continuous source velocity `w`.  [50 lines]
Route: `cutG_contDiff` (so `fderiv ℝ G` continuous: `ContDiff.continuous_fderiv`), `radialLog`-free; `relX` continuous (`continuedPosition_facts`), `relVel`, `accelOf_continuous`, `velocityJ_contDiff` (`MixedBounds.lean`, `C²`, so `fderiv ℝ (velocityJ W)` continuous);
`Continuous.inner`, `ContinuousLinearMap` application (`Continuous.clm_apply`). -/
theorem mixedDerivWith_continuous {N : ℕ} (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hε : 0 < coreRadius b.δ N) (hgR : 0 < groupRadius N) (hW : 0 < bumpW b.δ N)
    (i j : Fin N) {w : ℝ → Pos} (hw : Continuous w) :
    Continuous (fun u => mixedDerivWith χ b es (w u) u i j) := by
  sorry

/-- (MS8) Derivative of `Φ_ij` at `u ≠ e_j`.  [40 lines]
Route: MS1, MS5 and the chain rule: `HasDerivAt.inner` for `u ↦ ⟨G (x u), J (v u)⟩` with `G` `C¹` (MS2) at `x u` (`HasFDerivAt.comp_hasDerivAt`, `(cutG_contDiff ..).differentiable le_rfl`) and `velocityJ` `C²` at `v u`
(`velocityJ_contDiff`); `x' = V_i - contVel`, `v' = accelOf`. -/
theorem mixedTerm_hasDerivAt {N : ℕ} (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hε : 0 < coreRadius b.δ N) (hgR : 0 < groupRadius N) (hW : 0 < bumpW b.δ N)
    (i j : Fin N) {u : ℝ} (hu : u ≠ enterMoment b es j) :
    HasDerivAt (fun u => mixedTerm χ b es u i j) (mixedDeriv χ b es u i j) u := by
  sorry

/-- (MS9) FTC for one pair on `[a,t]`, `0 ≤ a ≤ t ≤ b.len`: `Φ_ij(t) - Φ_ij(a) = ∫_a^t mixedDeriv` and `mixedDeriv` is interval integrable.  [100 lines]
Route: `e = e_j ∈ [0,b.len]` (`enterMoment` is an `sInf` of a subset of `[0,len]` containing `len`).  Split `[a,t]` at `e`: on `[a, min t e]` the function `u ↦ mixedTerm` has derivative `mixedDerivWith .. (V_j u)` at EVERY point of the closed interval
(use the left piece `continuedPosition = blockPath` on `u ≤ e`, derivative at `u = e` from the free-flight-free formula: the two-sided derivative of `fun u => Φ` with `x` replaced by `(blockPath · i).1 - (blockPath · j).1`, which agrees with `relX` for `u ≤ e`; equal on `Iic e`, so use `HasDerivWithinAt`/`intervalIntegral.integral_eq_sub_of_hasDerivAt` for the replaced function and
`intervalIntegral.integral_congr` on `[a,min t e]`); on `[max a e, t]` with the free flight `y(u) = X_j(e) + (u-e) v_j(0)` likewise.  `mixedDerivWith_continuous` gives interval integrability of both pieces; `mixedDeriv` and the two pieces differ only at `u = e` (`contVel`), a null set;
`intervalIntegral.integral_add_adjacent_intervals`.  Edge `a = t`, `e ∉ (a,t)`: one piece. -/
theorem mixedTerm_ftc {N : ℕ} (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hε : 0 < coreRadius b.δ N) (hgR : 0 < groupRadius N) (hW : 0 < bumpW b.δ N)
    (i j : Fin N) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ b.len) :
    IntervalIntegrable (fun u => mixedDeriv χ b es u i j) volume a t ∧
      mixedTerm χ b es t i j - mixedTerm χ b es a i j = ∫ u in a..t, mixedDeriv χ b es u i j := by
  sorry

/-! ## Part B: estimates for one pair or one pair of labels (pure vectors and reals) -/

/-- (MS10) Radial part of the derivative of one pair: let `x v δv : Pos`, the source velocity is `V - w = v - δv` with `‖δv‖ ≤ d0`; assume `4 K L d0 ≤ W`, `d0 ≤ W`, and
`‖x‖ ≤ g → δv = 0 ∨ W/2 ≤ ‖v‖` (entered sources, or genuine near pairs).  Then
`½ pairGain x v - (2 K L/g) [g < ‖x‖ ≤ 2g] ≤ ⟨DG(x)(v - δv), J v⟩`.  [100 lines]
Route: `‖x‖ ≤ g`: `DG = D radialLog` (MS3), `⟨D radialLog x v, J v⟩ = ⟨v, D radialLog x v⟩/(W²+‖v‖²) ≥ ‖v‖²/((ε+‖x‖)(W²+‖v‖²))` (`rlog_hessian_ne`), correction `|⟨D radialLog x δv, J v⟩| ≤ (K L/(ε+‖x‖)) d0 ‖v‖/(W²+‖v‖²)`
`≤ ½ ‖v‖²/((ε+‖x‖)(W²+‖v‖²))` iff `2 K L d0 ≤ ‖v‖`, true if `δv = 0` (nothing) or `‖v‖ ≥ W/2 ≥ 2 K L d0`.  `g < ‖x‖ ≤ 2g`: `‖DG‖ ≤ K L/(ε+‖x‖) ≤ K L/g`, `‖J v‖ ≤ ‖v‖/(W²+‖v‖²)`, `(‖v‖+d0)‖v‖/(W²+‖v‖²) ≤ 1 + d0/(2W) ≤ 2`.
`‖x‖ > 2g`: `DG = 0`, both sides `0` (gain is `0`).  Edges: `x = 0` (`D radialLog 0 = ε⁻¹ Id`, covered by `rlog_hessian_ne`/`rlog_hessian` at `x = 0`), `v = 0`. -/
theorem pair_radial_lower (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (δ : ℝ) (N : ℕ), 0 < δ → δ ≤ 1/100 → 2 ≤ N → ∀ (d0 : ℝ), 0 ≤ d0 →
      4 * K * logScale N * d0 ≤ bumpW δ N → ∀ x v δv : Pos,
      (‖x‖ ≤ groupRadius N → δv = 0 ∨ bumpW δ N / 2 ≤ ‖v‖) → ‖δv‖ ≤ d0 →
      (1/2) * pairGain (coreRadius δ N) (groupRadius N) (bumpW δ N) x v -
          (if groupRadius N < ‖x‖ ∧ ‖x‖ ≤ 2 * groupRadius N then 2 * K * logScale N / groupRadius N else 0) ≤
        inner ℝ (fderiv ℝ (cutG χ (coreRadius δ N) (groupRadius N)) x (v - δv)) (velocityJ (bumpW δ N) v) := by
  sorry

/-- (MS11) Pair force bounds for `σ ≤ 1` (`ε > 0`): `‖coreForce ε σ x‖ ≤ 2/(ε (ε+‖x‖))` and `‖coreForce ε σ x‖ ‖x‖ ≤ ε⁻¹`; hence with `charge`:
`F ≤ 2 s²/(ε+r)`, `F r ≤ s²` (`s² = charge/ε = scatterS² `), and for `‖x‖ ≤ g`, `W/2 ≤ ‖v‖`: `charge ‖coreForce ε σ x‖ ≤ 10 s² pairGain x v`.  [60 lines]
Route: `x = 0`: `coreForce = 0`.  `0 < ‖x‖ < ε`: `‖coreForce‖ = ε^{-3} (r/ε)^{-σ} r = ε^{-2} (r/ε)^{1-σ} ≤ ε^{-2}` (`Real.rpow_le_one` as `1-σ ≥ 0`), `ε^{-2} ≤ 2/(ε(ε+r))` as `ε + r ≤ 2ε`, `‖coreForce‖ r ≤ ε^{-2} r ≤ ε⁻¹`.
`r ≥ ε`: `‖coulombKernel 1 x‖ = r⁻²` (`norm_smul`, `r⁻³ r`), `r⁻² ≤ 2/(ε (ε+r))`, `r⁻¹ ≤ ε⁻¹`.  `scatterS δ N ^ 2 = charge N / coreRadius δ N` (`Real.sq_sqrt`).
Gain: `‖v‖ ≥ W/2 ⇒ ‖v‖²/(W²+‖v‖²) ≥ 1/5`.  Edge `σ ≤ 0` is allowed (`(r/ε)^{1-σ} ≤ 1` still). -/
theorem core_force_bounds (ε σ : ℝ) (hε : 0 < ε) (hσ : σ ≤ 1) (x : Pos) :
    ‖coreForce ε σ x‖ ≤ 2 / (ε * (ε + ‖x‖)) ∧ ‖coreForce ε σ x‖ * ‖x‖ ≤ ε⁻¹ := by
  sorry

/-- (MS11b) The gain form of MS11: see above. -/
theorem pair_force_le_gain (δ σ : ℝ) (N : ℕ) (hN : 2 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : σ ≤ 1) (x v : Pos)
    (hx : ‖x‖ ≤ groupRadius N) (hv : bumpW δ N / 2 ≤ ‖v‖) :
    charge N * ‖coreForce (coreRadius δ N) σ x‖ ≤
      10 * scatterS δ N ^ 2 * pairGain (coreRadius δ N) (groupRadius N) (bumpW δ N) x v := by
  sorry

/-- (MS12) One internal pair of labels `i, l ∈ B u` against ONE source `j`: with `x = X_i - Y_j`, `y = X_l - Y_j`, `v = V_i - v_j(0)`, `v' = V_l - v_j(0)`, `F ≥ 0`, `F ‖x-y‖ ≤ s²`, `n = (x-y)/‖x-y‖` (`x ≠ y`):
`F ⟨n, DJ(v) G(x) - DJ(v') G(y)⟩ ≥ -K L (F ‖v-v'‖/W³ [‖y‖ < 2g] + (s²/W²)(pairGain x v + [‖x‖<2g ∨ ‖y‖<2g]/g))`.  [110 lines]
Route: `DJ(v) G x - DJ(v') G y = DJ(v)(G x - G y) + (DJ(v) - DJ(v')) G y`.  Second term: `‖D²J‖ ≤ 4/W³` (`velocityJ_second_opNorm_le`, mean value on the segment `[v',v]`), `‖G y‖ ≤ K L` and `G y = 0` if `‖y‖ ≥ 2g`.
First: `DJ(v) = a • id - (2 a²) v⊗v` with `a = (W²+‖v‖²)⁻¹` (`velocityJ_fderiv`); identity part `a F ⟨n, Gx-Gy⟩ = (aF/r) ⟨x-y,Gx-Gy⟩ ≥ -(aF/r) K L r²/g = -a F r K L/g ≥ -s² K L/(g W²)` (MS4 defect, supported case only; unsupported: both `G` vanish);
rank-one part `2 a² F |⟨n,v⟩⟨v,Gx-Gy⟩| ≤ 2 a² ‖v‖² F r K L/(ε+‖x‖)` (Lipschitz, MS4) `≤ 2 K L (s²/W²) ‖v‖²/((W²+‖v‖²)(ε+‖x‖))`, which is `pairGain x v` if `‖x‖ ≤ g`; if `‖x‖ > g` use `ε+‖x‖ ≥ g`, `‖v‖²/(W²+‖v‖²) ≤ 1`, and the term is `0` unless `x` or `y` is supported.
Edges: `v = 0`, `x` or `y` `= 0`, both unsupported (everything `0`), `n` is defined (`x ≠ y`: `F` is only used for distinct label positions). -/
theorem internal_pair_lower (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (δ : ℝ) (N : ℕ), 0 < δ → δ ≤ 1/100 → 2 ≤ N → ∀ (x y v v' : Pos) (F : ℝ), 0 ≤ F → x ≠ y →
      F * ‖x - y‖ ≤ scatterS δ N ^ 2 →
      -(K * logScale N * (F * ‖v - v'‖ / bumpW δ N ^ 3 * (if ‖y‖ < 2 * groupRadius N then 1 else 0) +
          scatterS δ N ^ 2 / bumpW δ N ^ 2 * (pairGain (coreRadius δ N) (groupRadius N) (bumpW δ N) x v +
            (if ‖x‖ < 2 * groupRadius N ∨ ‖y‖ < 2 * groupRadius N then 1 else 0) / groupRadius N))) ≤
        F * inner ℝ (‖x - y‖⁻¹ • (x - y))
          (fderiv ℝ (velocityJ (bumpW δ N)) v (cutG χ (coreRadius δ N) (groupRadius N) x) -
            fderiv ℝ (velocityJ (bumpW δ N)) v' (cutG χ (coreRadius δ N) (groupRadius N) y)) := by
  sorry

/-- (MS13) Symmetrisation (pure algebra): for a finite set `B`, vectors `c i`, self-adjoint maps `D i` (`DJ` is self-adjoint by `velocityJ_fderiv`), symmetric `F : ι → ι → ℝ` and unit-like vectors `n i l = -n l i`:
`∑_{i∈B} ⟨c i, D i (∑_{l∈B, l≠i} F i l • n i l)⟩ = ∑_{i∈B} ∑_{l∈B, i<l} F i l ⟨n i l, D i (c i) - D l (c l)⟩`.  [50 lines]
Route: `inner_sum`, `Finset.sum_comm'`/`Finset.sum_sigma'` splitting `l ≠ i` into `i < l` and `l < i` and swapping; self-adjointness `real_inner_comm`/`ContinuousLinearMap.IsSelfAdjoint`. -/
theorem internal_symmetrize {ι : Type*} [LinearOrder ι] (B : Finset ι) (c : ι → Pos) (D : ι → Pos →L[ℝ] Pos)
    (hD : ∀ i (x y : Pos), inner ℝ (D i x) y = inner ℝ x (D i y)) (F : ι → ι → ℝ) (hF : ∀ i l, F i l = F l i)
    (n : ι → ι → Pos) (hn : ∀ i l, n l i = -n i l) :
    ∑ i ∈ B, inner ℝ (c i) (D i (∑ l ∈ B.erase i, F i l • n i l)) =
      ∑ i ∈ B, ∑ l ∈ B.filter (fun l => i < l), F i l * inner ℝ (n i l) (D i (c i) - D l (c l)) := by
  sorry

/-- (MS14) The acceleration splits: for `i ∈ B u`, `accelOf b u i = accelInt b es u i + accelExt b es u i`.  [25 lines]
Route: `force`, `CoulombCutoff.particleForce` is `(N:ℝ)⁻¹ • ∑_{j ∈ univ.erase i} coreForce (X_i - X_j)` and `charge N = (N:ℝ)⁻¹`; `Finset.sum_filter_add_sum_filter_not` on `univ.erase i` for the predicate `l ∈ B u`
(`i ∈ B u`: `(univ.erase i).filter (· ∈ B u) = (B u).erase i`, `(univ.erase i).filter (· ∉ B u) = univ.filter (· ∉ B u)`), `Finset.smul_sum`. -/
theorem accel_split {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) {i : Fin N} (hi : i ∈ blockActive b es u) :
    accelOf b u i = accelInt b es u i + accelExt b es u i := by
  sorry

/-! ## Part C: the structure at a regular time -/

/-- (MS15) `i ∈ B u ↔ i ∈ B(len) ∧ e_i ≤ u` for `u ∈ [0,len]`, and `e_i ≤ len`; if `i ∈ B(len)`, `e_i` is the first time `i` is active.  [60 lines]
Route: `blockActive b es u = activePrefix b (es.filter (·.time ≤ u))` is monotone in `u` (`mem_activePrefix_iff`, used in `blockActive_closed`); membership `i ∈ B u` iff `i ∈ initialBlockSet b ∨ ∃ e ∈ es, e.time ≤ u ∧ i ∈ e.labels`, a finite union of `Ici`'s, hence
`{u | i ∈ B u} = Ici m` for `m = min ..` (or empty); `enterMoment = sInf ({len} ∪ ({u ∈ Icc 0 len | i ∈ B u}))` equals that `m` if `i ∈ B(len)` and `len` otherwise.  Needs `EntryTraceValid` (all entry times `≤ len`, `≥ 0`). -/
theorem mem_blockActive_iff_enterMoment {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hv : EntryTraceValid b es)
    (hlen : 0 ≤ b.len) (i : Fin N) :
    enterMoment b es i ∈ Icc 0 b.len ∧
    ∀ u ∈ Icc 0 b.len, (i ∈ blockActive b es u ↔ i ∈ blockActive b es b.len ∧ enterMoment b es i ≤ u) := by
  sorry

/-- (MS16) Regular times are almost every time: `∀ᵐ u ∂ volume.restrict (Icc 0 t), RegTime b es u` for `t ≤ b.len`.  [20 lines]
Route: the exceptional set is `{b.len} ∪ ⋃_j {e_j}`, finite (`Set.Finite.measure_zero`, `Finset.measure_zero`). -/
theorem regTime_ae {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) {t : ℝ} (ht : t ≤ b.len) :
    ∀ᵐ u ∂(volume.restrict (Icc 0 t)), RegTime b es u := by
  sorry

/-- (MS17) Structure of the sources at a regular time `u` (`u ≤ t`, `j ∈ mixedJ b`, `MixedSetting`):
(i) `j ∈ B u → contVel u j = v_j(0)` (so `V_i - contVel = relVel`); (ii) `j ∉ B u → contVel u j = V_j(u)`, `‖V_j(u) - v_j(0)‖ ≤ d0 = C₀ H`, `continuedPosition u j = X_j(u)` (so `relX = X_i - X_j`);
(iii) for `i ∈ B u`, `j ∉ B u`, `pairDist (blockPath b u) i j ≤ g`: `W < ‖V_i - V_j‖` and, if `d0 ≤ W/4`, `W/2 ≤ ‖relVel b u i j‖`.  [70 lines]
Route: MS15; (i) `u > e_j` since `u ≠ e_j` and `e_j ≤ u`; (ii) `j ∉ B u` gives `u < e_j` or `j ∉ B len` (then `e_j = len > u`, `RegTime`); the third clause of `EntryTraceValid` (`‖V_j - V_j(0)‖ ≤ C₀ H`);
(iii) the fourth clause of `EntryTraceValid` at `u ∈ Ico 0 len`: `¬ entryTriggered b (B u) u (.encounter i j)` with `i ∈ B u`, `j ∉ B u`, `pairDist ≤ g` gives `W < pairSpeed`; `‖relVel‖ ≥ ‖V_i - V_j‖ - ‖V_j - v_j(0)‖`. -/
theorem source_structure {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} {t Cocc : ℝ} (hS : MixedSetting b es t Cocc)
    {u : ℝ} (hu : u ∈ Icc 0 t) (hr : RegTime b es u) {j : Fin N} :
    (j ∈ blockActive b es u → contVel b es u j = (blockInitial b j).2) ∧
    (j ∉ blockActive b es u → contVel b es u j = (blockPath b u j).2 ∧
        ‖(blockPath b u j).2 - (blockInitial b j).2‖ ≤ b.C₀ * blockH N ∧
        continuedPosition b es u j = (blockPath b u j).1) ∧
    (∀ i ∈ blockActive b es u, j ∉ blockActive b es u → pairDist (blockPath b u) i j ≤ groupRadius N →
        bumpW b.δ N < pairSpeed (blockPath b u) i j ∧
        (b.C₀ * blockH N ≤ bumpW b.δ N / 4 → bumpW b.δ N / 2 ≤ ‖relVel b u i j‖)) := by
  sorry

/-! ## Part D: the pointwise inequality, summed over `i` and `j` -/

/-- (MS18) Radial part summed: for a regular `u ≤ t`, with `K` of MS10, `4 K L d0 ≤ W`, `d0 = C₀ H ≤ W`:
`∑_{i∈B}∑_{j∈J} ⟨DG(x_ij)(V_i - contVel_j), J(v_ij)⟩ ≥ ½ gainSum u - (2 K L/g) k (Cocc L³)`.  [60 lines]
Route: MS17 supplies the hypotheses of MS10 for each pair (`δv = V_j - v_j(0)` or `0`, `x`-dependence: `‖x‖ ≤ g`, `j ∉ B u` means `x = X_i - X_j` and `pairDist ≤ g`); sum; the number of `(i,j)` in the annulus is `≤ |B u| · Cocc L³`
(packing at `x = X_i(u)`, `‖x_ij‖ ≤ 2g`), `|B u| ≤ |B t| ≤ k` (`B` monotone: MS15 or `activePrefix_filter_subset`). -/
theorem slice_radial_lower (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Cocc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ), MixedSetting b es t Cocc →
      4 * K * logScale N * (b.C₀ * blockH N) ≤ bumpW b.δ N → b.C₀ * blockH N ≤ bumpW b.δ N / 4 →
      ∀ u ∈ Icc 0 t, RegTime b es u →
      (1/2) * gainSum b es u - 2 * K * logScale N / groupRadius N * (blockBudget b : ℝ) * (Cocc * logScale N ^ 3) ≤
        ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          inner ℝ (fderiv ℝ (cutG χ (coreRadius b.δ N) (groupRadius N)) (relX b es u i j) ((blockPath b u i).2 - contVel b es u j))
            (velocityJ (bumpW b.δ N) (relVel b u i j)) := by
  sorry

/-- (MS19) Exterior acceleration: `|∑_{i∈B}∑_{j∈J} ⟨G x_ij, DJ(v_ij)(accelExt u i)⟩| ≤ K L (Cocc L³) (3/W²) extY u = 3 K Cocc L⁴ extY u / W²`  (`‖DJ‖ ≤ 3/W²`, `‖G‖ ≤ K L`, at most `Cocc L³` sources in the support per `i`, and `‖accelExt u i‖ ≤ ∑_{l ∉ B} F_il`).  [60 lines]
Route: `velocityJ_fderiv_opNorm_le`, `cutG_bounds`, `Finset.sum_le_sum`, `norm_sum_le`, `‖charge • coreForce‖ = physicalPairForce`; the support count by the packing hypothesis (`Finset.sum_le_card_nsmul` over `j ∈ J` with `‖x_ij‖ < 2g`). -/
theorem slice_exterior_bound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Cocc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ), MixedSetting b es t Cocc →
      ∀ u ∈ Icc 0 t,
      |∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelExt b es u i))| ≤
        K * logScale N ^ 4 / bumpW b.δ N ^ 2 * extY b es u := by
  sorry

/-- (MS20) Internal accelerations: for `u ≤ t`, `K` of MS12,
`∑_{i∈B}∑_{j∈J} ⟨G x_ij, DJ(v_ij)(accelInt u i)⟩ ≥ -K L⁴ impY u/W³ - K L⁴ s² k²/(g W²) - K L (s²/W²) k gainSum u` (up to the constant `Cocc` and a factor `2`).  [110 lines]
Route: MS14 and `accelInt = ∑_{l ∈ B.erase i} F_il • n_il` with `F_il = charge ‖coreForce‖ = physicalPairForce`, `n_il = ‖X_i-X_l‖⁻¹ • (X_i - X_l)` (`coreForce ε σ x = ‖coreForce‖ • ‖x‖⁻¹ • x` for `x ≠ 0`: `coreForce` is a nonnegative multiple of `x`
(`coulombKernel`, `ε^{-3}(‖x‖/ε)^{-σ} • x`), `n_li = -n_il`, `F` symmetric (`norm_neg`, `coreForce` odd); `X_i ≠ X_l` for `i ≠ l`).  For each source `j` apply MS13 (`c i = G (x_ij)`, `D i = DJ (v_ij)` self-adjoint), then MS12 to every pair with `x = x_ij`, `y = x_lj` (`x - y = X_i - X_l ≠ 0`; `F r ≤ s²` is MS11), and sum:
(a) `∑_{i<l} ∑_j F_il ‖v_ij - v_lj‖ [‖x_lj‖<2g]/W³`: `v_ij - v_lj = V_i - V_l`, `‖V_i - V_l‖ = pairSpeed`, the sum over supported `j` of `1` is `≤ Cocc L³` (packing at `X_l(u)`), so `≤ K L Cocc L³ impY/W³`;
(b) cut-off terms: `≤ k²` ordered pairs `(i<l)`, `≤ 2 Cocc L³` sources `j` with `x_ij` or `x_lj` supported (packing at `X_i`, `X_l`): `K L (s²/(g W²)) k² 2 Cocc L³`;
(c) rank-one terms: for fixed `(i,j)` at most `k` partners `l`: `K L (s²/W²) k ∑_{i,j} pairGain x_ij v_ij`.  The sum over pairs `i<l` already orients each pair by the smaller label `i`, which carries the `v` of MS12. -/
theorem slice_internal_lower (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Cocc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ), MixedSetting b es t Cocc →
      ∀ u ∈ Icc 0 t,
      -(K * logScale N ^ 4 / bumpW b.δ N ^ 3 * impY b es u +
          K * logScale N ^ 4 * scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 / (groupRadius N * bumpW b.δ N ^ 2) +
          K * logScale N * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2) * (blockBudget b : ℝ) * gainSum b es u) ≤
        ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelInt b es u i)) := by
  sorry

/-- (MS21) THE POINTWISE INEQUALITY (D32 steps 2-3 after summation): for regular `u ≤ t`, if `4 K L d0 ≤ W` and `4 K L k λ ≤ 1`:
`¼ gainSum u - K L⁴ (k/g + extY u/W² + impY u/W³ + s² k²/(g W²)) ≤ mixedDerivSum χ b es u`.  [60 lines]
Route: `mixedDeriv = radial + ⟨G, DJ(accelOf)⟩`, `accel_split` (`i ∈ B u`), `inner_add_right`, `map_add`; `Finset.sum_add_distrib`; MS18 + MS19 + MS20; the rank-one loss `K L k λ gainSum ≤ ¼ gainSum` by `4 K L k λ ≤ 1`, `gainSum ≥ 0`;
`½ - ¼ = ¼`; the constants `Cocc` absorbed (`K' = max ..`, `L ≥ 1`, `L² ≤ L⁴`). -/
theorem slice_pointwise (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Cocc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ), MixedSetting b es t Cocc →
      4 * K * logScale N * (b.C₀ * blockH N) ≤ bumpW b.δ N → b.C₀ * blockH N ≤ bumpW b.δ N / 4 →
      4 * K * logScale N * (blockBudget b : ℝ) * localLambda b.δ N ≤ 1 →
      ∀ u ∈ Icc 0 t, RegTime b es u →
      (1/4) * gainSum b es u - K * logScale N ^ 4 * ((blockBudget b : ℝ) / groupRadius N + extY b es u / bumpW b.δ N ^ 2 +
          impY b es u / bumpW b.δ N ^ 3 + scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 / (groupRadius N * bumpW b.δ N ^ 2)) ≤
        mixedDerivSum χ b es u := by
  sorry

/-- (MS22) `Y ≤ 10 s² gainSum` at regular `u ≤ t` (`d0 ≤ W/4`): every genuine pair `i ∈ B u`, `j ∉ B u`, `pairDist ≤ g` has `j ∈ J`, `relX = X_i - X_j` (so `‖relX‖ = pairDist ≤ g`), `W/2 ≤ ‖relVel‖` (MS17 iii) and MS11 `pair_force_le_gain`;
the other pairs of `gainSum` have `pairGain ≥ 0`.  [60 lines]
Route: `Finset.sum_le_sum` over `i`; inner sum over the filter set `⊆ mixedJ b` (`j ∉ B u ⇒ j ∉ initialBlockSet b`, since `initialBlockSet ⊆ B u`: `mixed_active_superset`, from `activePrefix` as `foldl (· ∪ ·)` — `acc_subset_foldl`, `MixedJumps.lean`),
`Finset.sum_le_sum_of_subset_of_nonneg`; `physicalPairForce = charge * ‖coreForce ..‖` (definition), `pairDist = ‖X_i - X_j‖`. -/
theorem mixedY_le_gain {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} {t Cocc : ℝ} (hS : MixedSetting b es t Cocc)
    (hd0 : b.C₀ * blockH N ≤ bumpW b.δ N / 4) {u : ℝ} (hu : u ∈ Icc 0 t) (hr : RegTime b es u) :
    mixedY b es u ≤ 10 * scatterS b.δ N ^ 2 * gainSum b es u := by
  sorry

/-! ## Part E: integration, exchange, scales, parent -/

/-- (MS23) EXCHANGE OF SUMS AND INTEGRAL: for `t ∈ [0,len]`: `mixedDerivSum` is integrable on `[0,t]` and
`mixedTest χ b es t = mixedRows χ b es t + s² ∫_{[0,t]} mixedDerivSum χ b es u du`.  [100 lines]
Route: for `i ∈ B t`, `j ∈ J`: MS9 on `[e_i, t]` (`e_i ∈ [0,t]`, MS15: `e_i ≤ t` as `i ∈ B t`): `Φ_ij(t) = Φ_ij(e_i) + ∫_{e_i}^t mixedDeriv`.  Sum over `i ∈ B t`, `j ∈ J`; `∫_{e_i}^t f_i = ∫_{[0,t]} 1[e_i ≤ u] f_i` (`intervalIntegral.integral_of_le`, `setIntegral_indicator`, `Icc` vs `Ioc` null set) and `1[e_i ≤ u] = 1[i ∈ B u]` for `u ∈ [0,t]` (MS15; `i ∈ B t` fixed;
for `i ∉ B t` also `i ∉ B u`, so the full sum over `i ∈ B u` equals the sum over `i ∈ B t` with the indicator); `integral_finset_sum` with the interval integrability from MS9; `mixedTest = s² ∑_{i ∈ B t} ∑_{j ∈ J} Φ_ij` is the definition (`mixedTerm`).
Edges: `B t = ∅` (both sides `0`), `e_i = t`, `t = 0`. -/
theorem mixedTest_exchange (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} {t Cocc : ℝ}
    (hS : MixedSetting b es t Cocc) :
    IntegrableOn (fun u => mixedDerivSum χ b es u) (Icc 0 t) ∧
      mixedTest χ b es t = mixedRows χ b es t + scatterS b.δ N ^ 2 * ∫ u in Icc 0 t, mixedDerivSum χ b es u := by
  sorry

/-- (MS24) The error integrands: `extY`, `impY`, `mixedY` are measurable and bounded (`F ≤ charge ε⁻²` for `σ ≤ 1` by MS11, speeds bounded on `[0,t]` by continuity of the block path), hence integrable on `[0,t]`;
`∫_{Icc 0 t} extY ≤ blockExterior b es t` (the second summand of `blockExterior` is `≥ 0`), `∫_{Icc 0 t} impY = blockImpulse b es t`, `∫_{Icc 0 t} mixedY = mixedImpulse b es t` (definitions, `rfl`).  [80 lines]
Route: `Exterior.lean`: `blockActive_indicator_measurable`, `measurableSet_mem_blockActive`, `physicalPairForce_measurable`, `measurable_filter_sum`, `integrableOn_of_meas_bdd`; for `impY` the extra factor `pairSpeed` is continuous in `u` (`blockPath_regular`), bounded on `Icc 0 t` (`IsCompact.exists_bound_of_continuousOn`);
`physicalExterior_nonneg` (`setIntegral_nonneg` with `physicalPairForce_nonneg`). -/
theorem error_integrands {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} {t Cocc : ℝ} (hS : MixedSetting b es t Cocc) :
    IntegrableOn (fun u => extY b es u) (Icc 0 t) ∧ IntegrableOn (fun u => impY b es u) (Icc 0 t) ∧
    IntegrableOn (fun u => mixedY b es u) (Icc 0 t) ∧
    ∫ u in Icc 0 t, extY b es u ≤ blockExterior b es t ∧ ∫ u in Icc 0 t, impY b es u = blockImpulse b es t ∧
    ∫ u in Icc 0 t, mixedY b es u = mixedImpulse b es t := by
  sorry

/-- (MS25) The smallness conditions for large `N`: for every `K`, `Cstar`, `C₀` there is `N₀` such that for `N ≥ N₀`, `0 < δ ≤ 1/100`:
`4 K L (C₀ H) ≤ W/4` (`⇒ ≤ W`, and `C₀ H ≤ W/4`), and `4 K L ⌈Cstar N^{1/6-δ/8}⌉₊ λ ≤ 1`.  [60 lines]
Route: `H/W = N^{-1/12+δ/100}`, `L ≤ N^{η}` for every `η > 0` eventually (`Real.isLittleO_log_id_atTop`/`tendsto_log_div_rpow`), `k ≤ Cstar N^{1/6-δ/8} + 1`, `λ = N^{-1/6-0.98 δ}` (`s² = N^{-1/3-δ}`, `W² = N^{-1/6-δ/50}`: exponents exact by `Real.rpow_add`, `Real.rpow_neg`),
`k λ ≤ (Cstar + 1) N^{-1.105 δ}`, `N^{-1.105 δ} L → 0`.  Edge `Cstar ≤ 0` (then `k = 0`, trivial) and `C₀ ≤ 0` (trivial). -/
theorem mixed_small_scales (δ Cstar C₀ K : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      4 * K * logScale N * (C₀ * blockH N) ≤ bumpW δ N / 4 ∧
      4 * K * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N ≤ 1 := by
  sorry

/-- (MS26) (CORRECTED 2026-12-24: parentheses added, `∫ D + ∫ E` parses as `∫ (D + ∫ E)`.) Generic integration step: if `0 ≤ Y`, `Y u ≤ c₁ D u + E u` for a.e. `u ∈ Icc 0 t`, `D` and `E` integrable, then `∫_{Icc 0 t} Y ≤ c₁ ∫ D + ∫ E`.  [20 lines]
Route: `MeasureTheory.integral_mono_of_nonneg` (no integrability of `Y` needed), `integral_add`, `integral_const_mul`. -/
theorem integrate_le_of_ae_le {Y D E : ℝ → ℝ} {t c₁ : ℝ} (hY : ∀ u, 0 ≤ Y u) (hD : IntegrableOn D (Icc 0 t)) (hE : IntegrableOn E (Icc 0 t))
    (h : ∀ᵐ u ∂(volume.restrict (Icc 0 t)), Y u ≤ c₁ * D u + E u) :
    ∫ u in Icc 0 t, Y u ≤ c₁ * (∫ u in Icc 0 t, D u) + ∫ u in Icc 0 t, E u := by
  sorry

/-- (MS27) PARENT `mixed_integral_inequality` (with the extra hypothesis `σ ≤ 1`), proved from MS1-MS26 and `mixed_endpoint_and_rows` (library, `Blocks/MixedEndpoint.lean`).  [100 lines]
Route: take `K` from `cutG_bounds`, `slice_pointwise`, `slice_radial_lower`...; `C₁` from `mixed_endpoint_and_rows` (first clause for `|mixedTest t|`, second clause with `a = entryTime b es t` for `mixedRows`), `N₀` from `mixed_endpoint_and_rows` and `mixed_small_scales`
(with `k = blockBudget b = ⌈Cstar likelihoodScale⌉₊` since `b.Cstar = Cstar`; `C₀ = b.C₀`).  Fix `b, es, t`, build `MixedSetting` from the hypotheses.
(1) `mixedY u ≤ 10 s² gainSum u ≤ 40 s² mixedDerivSum u + 40 s² K L⁴ (...)` for a.e. `u ∈ [0,t]` (MS21, MS22, `regTime_ae`; `gainSum ≥ 0`);
(2) integrate with MS26 (`D = s² mixedDerivSum`, integrable by MS23; `E` the error integrand, integrable by MS24): `mixedImpulse ≤ 40 ∫ s² mixedDerivSum + 40 s² K L⁴ (k t/g + ∫ extY/W² + ∫ impY/W³ + s² k² t/(g W²))`;
(3) MS23: `∫ s² mixedDerivSum = mixedTest t - mixedRows t ≤ 2 C₁ L⁴ s² k/W`; `t ≤ len ≤ H`; `∫ extY ≤ blockExterior`, `∫ impY = blockImpulse` (MS24);
(4) the final bracket is that of the statement with `K_out := 4`, `C := 40 max(2 C₁, K)`.  Edges: `t = 0` (all integrals `0`, `mixedImpulse 0 = 0`), `blockBudget b = 0` (then `B u = ∅` for `u ≤ t`, both sides `0`). -/
theorem mixed_integral_inequality (δ σ Cstar C₀ Cocc Cext : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : σ ≤ 1) (hocc : 0 < Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.Cstar = Cstar → b.C₀ = C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b → RegularOccupation b es t Cocc →
      (∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      mixedImpulse b es t ≤ C*logScale N^K*
        ((scatterS δ N)^2*(blockBudget b:ℝ)/bumpW δ N + (scatterS δ N)^2*(blockBudget b:ℝ)*blockH N/groupRadius N +
          (scatterS δ N)^2*blockExterior b es t/(bumpW δ N)^2 + (scatterS δ N)^2*blockImpulse b es t/(bumpW δ N)^3 +
          (scatterS δ N)^4*(blockBudget b:ℝ)^2*blockH N/(groupRadius N*(bumpW δ N)^2)) := by
  sorry

end RepulsiveChaos.MixedSplit
