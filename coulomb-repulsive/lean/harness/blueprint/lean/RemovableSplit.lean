import RepulsiveChaos.Stress.Rest.Growing.BudgetForm
import RepulsiveChaos.Stress.Rest.Growing.Radial
import RepulsiveChaos.Stress.Rest.Removable.SliceBound
import RepulsiveChaos.Stress.Rest.Removable.RemovedValue
import RepulsiveChaos.Stress.Rest.Removable.JumpCount

/-!
# Split of R3 (`removable_budget_form`) into lemmas of at most ~120 lines

Target (Tnom form; `Tnom = p.T` is the original statement, last lemma): for `b.Valid p Cb`, `0 ≤ Cb`, `p.T ≤ Tnom`, `k ≤ Tnom`,
`|W(nominalRemovableTest Tnom b)| + |W(nominalRemovableMajorant Tnom b)| ≤ C (1+Cb) X + C ∑_α nominalRemovalJump`,
`X = λk² + budgetT + budgetW + λ(budgetB + k budgetE) + excursionBudget`, `W = signedGrowingWork p a m`, `C = C(σ,B,Cb)`.

## Notation (all new names live in `RepulsiveChaos.RemovableSplit`; `p.T` is written `T`)
`bumpIn Tn c β q = β(free(Tn,q.1,q.2) - c)` (one bump, no gate, globally `C³`); `subSum S = ∑_{α∈S} bumpIn_α`;
`aliveAt ρ t = {α | t < ρ_α}`; `gatedSum = subSum (aliveAt ρ q.1)`; `nominalRemovableTest Tn b = gatedSum Tn b.center b.removal b.bump` and
`nominalRemovableMajorant Tn b = gatedSum .. (fun _ => positiveBump)` (`nominal_eq_gated`, proved).  Hence ONE abstract theorem
(`gated_budget_form`) serves test and majorant; the only difference is the pair of constants `(A, Jc)` of `Packed`:
`A` = score constant of every sub-sum `subSum S` (test: `C(1+Cb)`, majorant: `C`), `Jc` = constant of `‖D_v² bump_α‖ ≤ Jc · positiveBump(free - c_α)`
(test: `C Cb`, because `bump` is supported in the ball of radius 20 where `positiveBump ≥ e^{-√401}`; majorant: `C`).
`Packed p Tn c β A Jc` is the interface; `packed_test` and `packed_majorant` produce it.  Pieces of the pair integrand:
`pieceA, pieceK, pieceC, pieceD` are the four terms of `pair_split_pointwise`; `Kdsum = ∑_{α alive at t} scalarKDeriv(bump_α)`.

## The route (no sweep over breakpoints; each budget used ONCE on the whole of `[0,T]`)
Fix a pair `i<j`, `S_ij = growingPairSet m T i j` (up-interval, `c_ij = sInf S_ij`) and a bump `α` (removal `ρ_α ∈ [0,T]`).
On `[c_ij, ρ_α]` the bump `bump_α(free - c_α)` is globally `C³` (no gate), so
* the slice-pointwise pieces A, C, D of the pair integrand are those of `G_t := subSum (aliveAt ρ t)` at time `t` (`gated_slice`), which is in
  `StressScore p A` for every `t` and every subset (`Packed`).  Their budgets are therefore the ordinary ones with `Cs = A`, summed over `α`
  INSIDE the integral (`pieces_subSum`, `pieces_gated`): `local_spatial_term`, `local_fast_part`, `local_pieceC`, `local_pieceD`;
* the radial piece is treated one pair and one bump at a time, but only to get the boundary terms and the `K'` term:
  `radial_ibp_to` on `[c_ij, ρ_α]` (`pair_bump_transfer`), then summed over `α` (`pair_transfer_gated`).  The sum over `α` of the interior terms is
  `∫ c(r) Kdsum`, with `Kdsum = ∑_{α alive} K_α'`, bounded with R2 for the WHOLE sum (`gated_remainder`, one use of the G8 budgets);
* boundary terms: at the entry time `c_ij` the sum over `α` alive at `c_ij` is `c(r) K(subSum (aliveAt ρ c_ij))`, bounded by `12 λ A` (G10,
  `entry_cost_le`), times at most `k²` pairs: `λ k²`, no factor `k` from the bumps; at the removal `ρ_α` the boundary term is
  `-c(r(ρ_α)) K_α(ρ_α)`, `|c| ≤ 12 λ μ(r)`, `|K_α| ≤ Jc ψ ∫ bumpAtChord`: exactly the summand of `nominalRemovalJump` (`removal_cost_le`);
* the transition term `κ ∫ θ'(r) r' K_total` is bounded ONCE for `K_total = scalarK (gatedSum ..)` by `JumpTransition` (what is needed from W1).

## Which of G7-G11 are reused as they are, which must be generalised
* G10 `growing_endpoint_cost`: as it is, applied to `subSum (aliveAt ρ c_ij)`.  G6 `transverse_budget`, `growing_pair_bound`, `XC_abs_le`,
  `abs_XD_le`, `radial_pair_pointwise`, `scalarK_abs_le`, `pair_split_pointwise`, `memSum_*`, `growingPairSet_structure`, `integral_four_congr`,
  `final_arith`, `pairsum_split`, `pairsum_indicator_abs_le`: as they are (all are stated for `StressScore g`; they are applied to `G_t`).
* G4 `growing_spatial_term`, G5 `growing_fast_part`, `pieceC_bound`, `pieceD_bound`: hypothesis `StressScore p Cs g` replaced by `LocalScore p A g`
  (every time slice agrees with a `StressScore` function); they use `hg` only through `velHess_norm_le`, `velGrad_x_norm_le` at ONE time, and the
  bounds of the integrals do not need integrability of the left side (`norm_integral_le_of_norm_le`, `integral_mono_of_nonneg`).
  (`local_spatial_term`, `local_fast_part`, `local_pieceC`, `local_pieceD`.)
* G7 `radial_ibp`: right endpoint `T` replaced by `e ∈ [t₀,T]` (`radial_ibp_to`: same proof, `uIcc t₀ e ⊆ uIcc 0 T`).  It is applied to each single bump, NOT to the gated function.
* G8 `radial_remainder_budget`: after `hpt` (pointwise bound from `radial_pair_pointwise`) the proof does not use `g`; refactor the library lemma into
  `radial_remainder_of_pointwise` (abstract `Kd`, hypothesis `hpt`) or copy it (about 110 lines); `gated_remainder` is then 40 lines (`Kd := Kdsum`,
  `Kdsum = scalarKDeriv p (subSum (aliveAt ρ t))` by `scalarKDeriv_subSum`, `hP.2.1` gives the score).
* G9: not in the library; `JumpTransition` is its statement for the gated scalar with jumps (see below).
* G11 `growing_work_budget_form_of`: the structure of its proof is repeated in `gated_budget_form` (four-term decomposition, `integral_four_congr`,
  `pair_transfer_all` replaced by `pair_transfer_gated`, `final_arith`), with the jump terms added.

## Needed from W1 (G9 with jumps)
`JumpTransition σ B` below.  It is the concrete form of W1's abstract lemma (scalar `K = K_ij` per pair, `K t₂ - K t₁ = ∫ K' + ∑_α 1[t₁<τ_α≤t₂] ΔK_α`,
`|K| ≤ A`, bound of `K'`, extra term `C λ ∑_α ∑_pairs μ(r(τ_α)) |ΔK_α|`): take `K = scalarK (gatedSum ..)`, `K' = Kdsum`, `τ = ρ`,
`ΔK_α = -scalarK (bumpIn α) a (ρ α)`.  The hypotheses of the abstract lemma are `K_total_jump_structure` (FTC with jumps, `|K| ≤ A`) and `scalarKDeriv_norm_le`
(the pointwise bound of `K'` extracted from `radial_pair_pointwise`, applied to `subSum (aliveAt ρ t)`).  `jump_transition` is the single sorry that must
come from W1 (the empty family `m = 0` is G9 itself).  If W1's abstract statement differs, only `K_total_jump_structure` and `jump_transition` change.
Alternative route "via the same exchange" does NOT work: applying G9 to each `K_α` separately costs a factor `k` (`|K_α| ≤ Jc` but `∑_α` over `k` bumps).

## Edge checks (truth of the statements)
`b.m = 0`: `gatedSum = 0`, `Packed` forces `A ≥ 0`, jump sum empty.  `ρ_α = 0` or `ρ_α ≤ c_ij`: the pair set meets `Iio ρ_α` in a null set, the `if` conditions
are false, extra pairs in `nominalRemovalJump` only enlarge the right side (all summands are `≥ 0`, `nominalRemovalJump_nonneg`).  `ρ_α = T`, coinciding `ρ`'s: fine
(`aliveAt` is a filter).  `c_ij = ρ_α`: null interval, excluded by the strict inequality in `entryCost`/`removalCost`, and `pairSet_present_at` needs the strict one.
`ρ_α > T` is excluded by `Valid` (then the interval would exceed `[0,T]`).  `Cb = 0`: `β = 0`, `Jc = 0`.  `p.T = 0`: all pair sets are null.  `Tnom = p.T`:
last lemma (original R3) by `rfl`; `Tnom ≥ k ≥ 1` since `p.Valid` contains `1 ≤ p.k` (so `1 ≤ Tnom` for R2 is automatic).  `C` depends on `Cb` (it multiplies `Jc = C Cb`
in the jump term only), as in STRESS-REST.md (`C = C(σ,B,C_bump)`).  `0 ≤ Jc` is a hypothesis of `gated_budget_form` (it follows from `Packed` as soon as `b.m > 0`).

Sizes below are Lean lines.  Total about 1500.  Order of work: Part I (independent of W1 and of the rest), Part II, Part III, Part IV, Part V.
-/

namespace RepulsiveChaos.RemovableSplit
open MeasureTheory Set Filter Topology
open Classical

/-- One bump in free coordinates at scale `Tn`, no gate. -/
noncomputable def bumpIn (Tn : ℝ) (c : Phase) (β : Phase → ℝ) (q : ℝ × Phase) : ℝ :=
  β (freeCoordinate Tn q.1 q.2 - c)

/-- The sum of the bumps in a subset `S`. -/
noncomputable def subSum {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (S : Finset (Fin m)) (q : ℝ × Phase) : ℝ :=
  ∑ α ∈ S, bumpIn Tn (c α) (β α) q

/-- The bumps not yet removed at time `t`. -/
noncomputable def aliveAt {m : ℕ} (ρ : Fin m → ℝ) (t : ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun α => t < ρ α)

/-- The gated sum: `nominalRemovableTest` (resp. the majorant) for `β = b.bump` (resp. `positiveBump`). -/
noncomputable def gatedSum {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ)
    (β : Fin m → Phase → ℝ) (q : ℝ × Phase) : ℝ :=
  subSum Tn c β (aliveAt ρ q.1) q

theorem nominal_eq_gated (Tn : ℝ) (b : RemovableBumps) :
    nominalRemovableTest Tn b = gatedSum Tn b.center b.removal b.bump ∧
    nominalRemovableMajorant Tn b = gatedSum Tn b.center b.removal (fun _ => positiveBump) := by
  constructor <;> funext q <;>
    simp [nominalRemovableTest, nominalRemovableMajorant, gatedSum, subSum, aliveAt, bumpIn, Finset.sum_filter]

/-- `g` is, at every time of `[0,T]`, in the slice sense a `StressScore p A` function (`velGrad` and `velHess` of `g` at the time `t`
agree with those of some `G` with `StressScore p A G`).  No regularity of `g` in `t` is asked. -/
def LocalScore (p : StressParams) (A : ℝ) (g : ℝ × Phase → ℝ) : Prop :=
  ∀ t ∈ Icc 0 p.T, ∃ G : ℝ × Phase → ℝ, StressScore p A G ∧
    (∀ z, velGrad g t z = velGrad G t z) ∧ (∀ z, velHess g t z = velHess G t z)

/-- The interface between Part I (R2) and the rest: every sub-sum of the bumps is a `StressScore p A` function, and each bump has
`‖D_v² bump_α‖ ≤ Jc · positiveBump (free - c_α)`. -/
def Packed {m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (A Jc : ℝ) : Prop :=
  (∀ α, ContDiff ℝ 3 (β α)) ∧ (∀ S : Finset (Fin m), StressScore p A (subSum Tn c β S)) ∧
  (∀ α, ∀ t ∈ Icc 0 p.T, ∀ z : Phase,
    ‖velHess (bumpIn Tn (c α) (β α)) t z‖ ≤ Jc * positiveBump (freeCoordinate Tn t z - c α))

theorem gated_slice {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ)
    (t : ℝ) :
    (∀ z, velGrad (gatedSum Tn c ρ β) t z = velGrad (subSum Tn c β (aliveAt ρ t)) t z) ∧
    (∀ z, velHess (gatedSum Tn c ρ β) t z = velHess (subSum Tn c β (aliveAt ρ t)) t z) := by
  exact ⟨fun z => rfl, fun z => rfl⟩

/-! ## Definitions: pieces of the pair integrand, jump costs, the statement from W1 -/

/-- Term 1 of `pair_split_pointwise`: the spatial term `F ⟨n, ∫_u D_x D_v g [relX]⟩`. -/
noncomputable def pieceA {n : ℕ} (p : StressParams) (a : StressPaths n) (g : ℝ × Phase → ℝ) (t : ℝ)
    (i j : Fin n) : ℝ :=
  dimForce p (relR a t i j) * inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1,
    fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j))
      (relX a t i j))

/-- Term 2: the radial term `F r' K`. -/
noncomputable def pieceK {n : ℕ} (p : StressParams) (a : StressPaths n) (g : ℝ × Phase → ℝ) (t : ℝ)
    (i j : Fin n) : ℝ :=
  dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j

/-- Term 3: the transverse term. -/
noncomputable def pieceC {n : ℕ} (p : StressParams) (a : StressPaths n) (g : ℝ × Phase → ℝ) (t : ℝ)
    (i j : Fin n) : ℝ :=
  dimForce p (relR a t i j) * stressPsi (relV a t i j) *
    (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j)))

/-- Term 4: the fast term `(1-ψ) Y`. -/
noncomputable def pieceD {n : ℕ} (p : StressParams) (a : StressPaths n) (g : ℝ × Phase → ℝ) (t : ℝ)
    (i j : Fin n) : ℝ :=
  dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
    inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j))

/-- `∑_{α alive at t} K_α'(t)`, the a.e. derivative of the total scalar `K(t) = scalarK (gatedSum ..) a t i j` (away from the `ρ_α`). -/
noncomputable def Kdsum {n m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ)
    (β : Fin m → Phase → ℝ) (a : StressPaths n) (t : ℝ) (i j : Fin n) : ℝ :=
  ∑ α ∈ aliveAt ρ t, scalarKDeriv p (bumpIn Tn (c α) (β α)) a t i j

/-- Free-coordinate scale `Tn` version of `bumpAtChord` (`Tn = p.T` is `bumpAtChord`, by `rfl`). -/
noncomputable def nominalBumpAtChord {n : ℕ} (Tn : ℝ) (a : StressPaths n) (b : RemovableBumps)
    (α : Fin b.m) (t : ℝ) (i j : Fin n) (u : ℝ) : ℝ :=
  positiveBump (freeCoordinate Tn t (chordPt a t i j u) - b.center α)

/-- Free-coordinate scale `Tn` version of `removalJump` (`Tn = p.T` is `removalJump`, by `rfl`).  To be moved to `Removable/JumpCount.lean`. -/
noncomputable def nominalRemovalJump {n : ℕ} (Tn : ℝ) (p : StressParams) (a : StressPaths n)
    (m : ℝ → Finset (Fin n)) (b : RemovableBumps) (α : Fin b.m) : ℝ :=
  p.lam * ∑ i ∈ m (b.removal α), ∑ j ∈ (m (b.removal α)).filter (fun j => i < j),
    stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
      ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u

/-- Cost at the entry time `c_ij` of the pair: `c(r) K` of the bumps alive at `c_ij`, summed BEFORE any bound. -/
noncomputable def entryCost {n m : ℕ} (p : StressParams) (a : StressPaths n) (Tn : ℝ) (c : Fin m → Phase)
    (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) (M : ℝ → Finset (Fin n)) (i j : Fin n) : ℝ :=
  if (growingPairSet M p.T i j).Nonempty then
    correctionC p 1 (relR a (sInf (growingPairSet M p.T i j)) i j) *
      scalarK (subSum Tn c β (aliveAt ρ (sInf (growingPairSet M p.T i j)))) a
        (sInf (growingPairSet M p.T i j)) i j
  else 0

/-- Cost at the removals: `∑_α 1[c_ij < ρ_α] c(r(ρ_α)) K_α(ρ_α)`, the bump `α` alone at its own removal time. -/
noncomputable def removalCost {n m : ℕ} (p : StressParams) (a : StressPaths n) (Tn : ℝ) (c : Fin m → Phase)
    (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) (M : ℝ → Finset (Fin n)) (i j : Fin n) : ℝ :=
  ∑ α, if (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < ρ α then
    correctionC p 1 (relR a (ρ α) i j) * scalarK (bumpIn Tn (c α) (β α)) a (ρ α) i j else 0

/-- Size of the jump of the bump `α` along the chord of the pair, in EVERY direction: `ψ(relV) ∫_u ‖D_v² bump_α‖`.  It bounds the jump of `scalarK` in the
instantaneous direction and also in a direction frozen at an endpoint of an excursion. -/
noncomputable def bumpHessSize {n : ℕ} (Tn : ℝ) (c : Phase) (β : Phase → ℝ) (a : StressPaths n) (t : ℝ)
    (i j : Fin n) : ℝ :=
  stressPsi (relV a t i j) * ∫ u in Icc (0:ℝ) 1, ‖velHess (bumpIn Tn c β) t (chordPt a t i j u)‖

/-- THE STATEMENT NEEDED FROM W1: `G9` (`growing_transition_budget`) for the scalar `K = scalarK (gatedSum ..)` with finitely many jumps
(at `ρ α`, `ΔK_α = -K_α(ρ_α)`, `|K| ≤ A`), with the extra term `C λ ∑_α ∑_pairs μ(r(ρ_α)) ψ ∫_u ‖D_v² bump_α‖`.
Correction 2026-12-24 (remark of W1): the scalar jump `|ΔK_α|` is not enough for the proof by excursions, since a deep excursion compares `K` in the direction
frozen at its endpoints; the norm of the Hessian of the bump controls both.  For `m = 0` it is `G9`. -/
def JumpTransition (sigma B : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
    StressData p a → ∀ (M : ℝ → Finset (Fin n)), GrowingList p M → ∀ {m : ℕ} (Tn : ℝ) (c : Fin m → Phase)
      (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ}, (∀ α, ρ α ∈ Icc 0 p.T) → Packed p Tn c β A Jc →
      |(1 + 1 / (2 - p.sigma)) * p.lam * ∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j),
          deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
            scalarK (gatedSum Tn c ρ β) a t i j| ≤
        C * A * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
          p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) +
        C * p.lam * ∑ α, ∑ i ∈ M (ρ α), ∑ j ∈ (M (ρ α)).filter (fun j => i < j),
          stressMu (relR a (ρ α) i j) * bumpHessSize Tn (c α) (β α) a (ρ α) i j

/-! ## Part I: R2 in the nominal form (`Packed`).  Independent of the rest. -/

/-- (RS1) One bump in free coordinates is `C³` jointly in `(t,z)` (composition of `β` with the affine map `freeCoordinate Tn`). [10 lines]
Route: `hβ.comp` with `ContDiff` of `(t,z) ↦ (Tn⁻¹ • (z.1 - t • z.2), z.2)` (`unfold freeCoordinate; fun_prop` as in `bumpTraj_ac`, `PairFTC.lean`). -/
theorem bumpIn_contDiff (Tn : ℝ) (c : Phase) (β : Phase → ℝ) (hβ : ContDiff ℝ 3 β) :
    ContDiff ℝ 3 (bumpIn Tn c β) := by
  sorry

/-- (RS2) For `g` of class `C³` in `(t,z)`: `velGrad` is `C²` and `velHess` is `C¹` jointly (needed for `pair_split_pointwise`, which asks `C¹` of both). [50 lines]
Route: `velGrad g t z = (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ g (t,z)).comp L)` with `L = inr ∘ inr` (as `fderiv_joint_vel`:
`HasFDerivAt.comp` of `v ↦ (t,(z.1,v))`), and `ContDiff.fderiv_right` + `ContinuousLinearMap.contDiff` (`clm_comp`); repeat once for `velHess`
(`velHess g t z = fderiv (v ↦ velGrad g t (z.1,v)) z.2 = (fderiv (velGrad ..) (t,z)).comp L'`). -/
theorem velDerivs_contDiff {g : ℝ × Phase → ℝ} (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 2 (fun z : ℝ × Phase => velGrad g z.1 z.2) ∧
    ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2) := by
  sorry

/-- (RS3) Pointwise form of the chain rule on the slice: `‖D_v²(β(free - c))(t,z)‖ ≤ ‖D²β(free(Tn,t,z) - c)‖` (`‖sliceM Tn t‖ ≤ 1`). [60 lines]
Route: `norm_velHess_eq`, `gate_slice_eq` with one term (`R = ⊤`), `freeCoord_sub_eq_affine`, `norm_iter_comp_clm`/`iteratedFDeriv_comp_right` with
`sliceM_norm_le Tn t hTn ht0 htT`; this is `gate_slice_iter_le` with the sup over `w` replaced by the value at the point (read its proof). -/
theorem velHess_bumpIn_le (Tn : ℝ) (β : Phase → ℝ) (hβ : ContDiff ℝ 3 β) (c : Phase) {t : ℝ}
    (hTn : 1 ≤ Tn) (ht0 : 0 ≤ t) (htT : t ≤ Tn) (z : Phase) :
    ‖velHess (bumpIn Tn c β) t z‖ ≤ ‖iteratedFDeriv ℝ 2 β (freeCoordinate Tn t z - c)‖ := by
  sorry

/-- (RS4) Score of a sub-sum: from the active-label bound `hA` (as `hA_test` in `removable_slice_score`) to `StressScore p (14 A)`. [70 lines]
Route: `StressScore` = smoothness (`velDerivs_contDiff`, `bumpIn_contDiff`, `ContDiff.sum`) and the bound.  For the bound use `slice_half` (`SliceBound.lean`) with
`T := Tn` and the gate `R k := if k ∈ S then p.T + 1 else -1` (so `t ≠ R k` and `{k | t < R k} = S` for `t ∈ [0,p.T]`), then
`gateSum` and `subSum` agree near `(t,z)` (`Filter.EventuallyEq.fderiv_eq` for the joint derivative), and `(1 + p.T) ≤ (1 + Tn)`.
`hTn : 1 ≤ Tn` is exactly what `slice_half` needs (`T ≥ 1`); the Tnom form costs nothing. -/
theorem subSum_score {m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (A : ℝ) (S : Finset (Fin m)) (hβ : ∀ α, ContDiff ℝ 3 (β α)) (hTn : 1 ≤ Tn) (hpT : p.T ≤ Tn)
    (hA : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase, ∑ α ∈ S, ‖iteratedFDeriv ℝ i (β α) (w - c α)‖ ≤ A) :
    StressScore p (14 * A) (subSum Tn c β S) := by
  sorry

/-- (RS5) `Packed` for the test bumps: `A = C (1+Cb)`, `Jc = C Cb`. [100 lines]
Route: `hA` from `sum_iter_active_le` and `card_active_le` exactly as `hA_test` in `removable_slice_score` (sum over the sub-set `S`, `≤` sum over all);
`subSum_score`; for `Jc`: `velHess_bumpIn_le`, then `‖iteratedFDeriv 2 bump_α w‖ ≤ Cb` (`Valid`), `= 0` where `20 < phaseEuclideanNorm w` (`bump_α = 0` on this
open set, `Filter.EventuallyEq.iteratedFDeriv_eq`), and `positiveBump w ≥ e^{-√401}` where `phaseEuclideanNorm w ≤ 20` (so `C = e^{√401}` works). -/
theorem packed_test : ∃ C : ℝ, 0 < C ∧ ∀ (p : StressParams) (Tn Cb : ℝ) (b : RemovableBumps),
    p.T ≤ Tn → 1 ≤ Tn → 0 ≤ Cb → b.Valid p Cb →
    Packed p Tn b.center b.bump (C * (1 + Cb)) (C * Cb) := by
  sorry

/-- (RS6) `Packed` for the majorant: `A = Jc = C`, no `Cb`. [80 lines]
Route: as `hA_maj` in `removable_slice_score` (`positiveBump_iter_bound`, `bump_packing`), `subSum_score`, and `Jc` from `velHess_bumpIn_le` +
`positiveBump_iter_bound 2` (`‖D² positiveBump w‖ ≤ 6 (24 (sqrtConst+1))³ positiveBump w`). -/
theorem packed_majorant : ∃ C : ℝ, 0 < C ∧ ∀ (p : StressParams) (Tn : ℝ) {m : ℕ} (c : Fin m → Phase),
    (∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (c i - c j)) → p.T ≤ Tn → 1 ≤ Tn →
    Packed p Tn c (fun _ => positiveBump) C C := by
  sorry

/-- (RS7) The gated sum is a `LocalScore p A` function.  [proved] -/
theorem localScore_gated {m : ℕ} {p : StressParams} {Tn : ℝ} {c : Fin m → Phase} {β : Fin m → Phase → ℝ}
    {A Jc : ℝ} (hP : Packed p Tn c β A Jc) (ρ : Fin m → ℝ) : LocalScore p A (gatedSum Tn c ρ β) := by
  intro t _
  exact ⟨subSum Tn c β (aliveAt ρ t), hP.2.1 _, (gated_slice Tn c ρ β t).1, (gated_slice Tn c ρ β t).2⟩

/-! ## Part II: linearity of the scalar, of its derivative and of the four pieces -/

/-- (RS8) `scalarK` is additive in `g` for `C³` summands. [40 lines]
Route: `velHess_finset_sum` (`SliceFlow.lean`, hypothesis `ContDiff ℝ 3` of the `v`-slice from `bumpIn_contDiff`), `hessNN` is `inner n (velHess n)`
(`sum_inner`, `map_sum`/`ContinuousLinearMap.sum_apply`), `integral_finset_sum` (integrability: continuity of `u ↦ velHess ..` on `[0,1]`), `Finset.mul_sum`. -/
theorem scalarK_subSum {n m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ)
    (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (a : StressPaths n) (t : ℝ) (i j : Fin n) :
    scalarK (subSum Tn c β S) a t i j = ∑ α ∈ S, scalarK (bumpIn Tn (c α) (β α)) a t i j := by
  sorry

/-- (RS9) `scalarKDeriv` is additive in `g` (explicit formula, `fderiv` of a finite sum of `C¹` maps). [60 lines]
Route: `fderiv_lambda_sum` (`SliceFlow.lean`) for `y ↦ velHess g y.1 y.2` (`C¹` by `velDerivs_contDiff (bumpIn_contDiff ..)`), plus the same steps as `scalarK_subSum`. -/
theorem scalarKDeriv_subSum {n m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase)
    (β : Fin m → Phase → ℝ) (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (a : StressPaths n)
    (t : ℝ) (i j : Fin n) :
    scalarKDeriv p (subSum Tn c β S) a t i j = ∑ α ∈ S, scalarKDeriv p (bumpIn Tn (c α) (β α)) a t i j := by
  sorry

/-- (RS10) The four pieces are additive in `g`.  [90 lines, four short proofs]
Route: `fderiv_lambda_sum` / `velHess_finset_sum`, `integral_finset_sum`, `Finset.mul_sum`, `inner_sum`; `pieceK` is `scalarK_subSum`. -/
theorem pieces_subSum {n m : ℕ} (p : StressParams) (Tn : ℝ) (c : Fin m → Phase)
    (β : Fin m → Phase → ℝ) (hβ : ∀ α, ContDiff ℝ 3 (β α)) (S : Finset (Fin m)) (a : StressPaths n)
    (t : ℝ) (i j : Fin n) :
    pieceA p a (subSum Tn c β S) t i j = ∑ α ∈ S, pieceA p a (bumpIn Tn (c α) (β α)) t i j ∧
    pieceK p a (subSum Tn c β S) t i j = ∑ α ∈ S, pieceK p a (bumpIn Tn (c α) (β α)) t i j ∧
    pieceC p a (subSum Tn c β S) t i j = ∑ α ∈ S, pieceC p a (bumpIn Tn (c α) (β α)) t i j ∧
    pieceD p a (subSum Tn c β S) t i j = ∑ α ∈ S, pieceD p a (bumpIn Tn (c α) (β α)) t i j := by
  sorry

/-- (RS11) The pieces of the gated sum at time `t` are those of the sub-sum of the alive bumps.  [proved] -/
theorem pieces_gated {n m : ℕ} (p : StressParams) (a : StressPaths n) (Tn : ℝ) (c : Fin m → Phase)
    (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) (t : ℝ) (i j : Fin n) :
    pieceA p a (gatedSum Tn c ρ β) t i j = pieceA p a (subSum Tn c β (aliveAt ρ t)) t i j ∧
    pieceK p a (gatedSum Tn c ρ β) t i j = pieceK p a (subSum Tn c β (aliveAt ρ t)) t i j ∧
    pieceC p a (gatedSum Tn c ρ β) t i j = pieceC p a (subSum Tn c β (aliveAt ρ t)) t i j ∧
    pieceD p a (gatedSum Tn c ρ β) t i j = pieceD p a (subSum Tn c β (aliveAt ρ t)) t i j := by
  have hg : velGrad (gatedSum Tn c ρ β) t = velGrad (subSum Tn c β (aliveAt ρ t)) t :=
    funext (gated_slice Tn c ρ β t).1
  have hH : velHess (gatedSum Tn c ρ β) t = velHess (subSum Tn c β (aliveAt ρ t)) t :=
    funext (gated_slice Tn c ρ β t).2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pieceA, pieceK, pieceC, pieceD, scalarK, hessNN, hg, hH]

/-- Integrability of a membership sum of integrable pair functions (`memSum_integrableOn` without continuity).  [proved] -/
theorem memSum_integrableOn' {n : ℕ} {p : StressParams} {M : ℝ → Finset (Fin n)} (hM : GrowingList p M)
    (x : Fin n → Fin n → ℝ → ℝ) (hx : ∀ i j, i < j → IntegrableOn (x i j) (Icc 0 p.T)) :
    IntegrableOn (fun t => ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), x i j t) (Icc 0 p.T) := by
  have hI : ∀ i j, i < j → IntegrableOn (fun t => (growingPairSet M p.T i j).indicator (x i j) t) (Icc 0 p.T) :=
    fun i j hij => (hx i j hij).indicator (growingPairSet_measurable hM i j)
  have h : IntegrableOn (fun t => ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      (growingPairSet M p.T i j).indicator (x i j) t) (Icc 0 p.T) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => hI i j (Finset.mem_Ioi.1 hj)))
  exact h.congr_fun (fun t ht => (memSum_eq_indicator x ht).symm) measurableSet_Icc

/-- (RS12) Pair-level integrability of the four pieces of the gated sum (then `memSum_integrableOn'` for the membership sums,
`memSum_integral_eq` for the indicator form). [60 lines]
Route: `pieces_gated` + `pieces_subSum`: the piece is `∑_α indicator (Iio (ρ α)) (piece of bump α)` (`Finset.sum_filter`); each is continuous on `[0,T]`
by `pair_spatial_continuousOn`, `XK_continuousOn`, `XC_continuousOn`, `XD_continuousOn` for the `StressScore` function `bumpIn α = subSum {α}` (`hP.2.1 {α}`),
so integrable; `IntegrableOn.indicator` with the measurable set `Iio (ρ α)`. -/
theorem gated_pieces_integrable {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ}
    (hP : Packed p Tn c β A Jc) {i j : Fin n} (hij : i ≠ j) :
    IntegrableOn (fun t => pieceA p a (gatedSum Tn c ρ β) t i j) (Icc 0 p.T) ∧
    IntegrableOn (fun t => pieceK p a (gatedSum Tn c ρ β) t i j) (Icc 0 p.T) ∧
    IntegrableOn (fun t => pieceC p a (gatedSum Tn c ρ β) t i j) (Icc 0 p.T) ∧
    IntegrableOn (fun t => pieceD p a (gatedSum Tn c ρ β) t i j) (Icc 0 p.T) := by
  sorry

/-! ## Part III: pieces A, C, D at one time (`LocalScore` versions of G4, G5, `pieceC_bound`, `pieceD_bound`) -/

/-- (RS13) G4 for `LocalScore`: `|∫ ∑_{i<j ∈ m(t)} pieceA| ≤ A λ k²`. [50 lines]
Route: the proof of `growing_spatial_term` with `growing_pair_bound a ha g hg ht i j` replaced by: obtain `G` from `hl t ht`, rewrite the slice
`fun x => velGrad g t (x, v)` by that of `G` (`funext`, `(hl t ht).2.1`), apply `growing_pair_bound` to `G`.  No integrability of the left side is needed
(`norm_setIntegral_le_of_norm_le_const`).  `0 ≤ A` from `velHess_norm_le` at `t = 0` for `G`. -/
theorem local_spatial_term {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (M : ℝ → Finset (Fin n)) (hM : GrowingList p M) {A : ℝ} {g : ℝ × Phase → ℝ} (hl : LocalScore p A g) :
    |∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceA p a g t i j| ≤
      A * p.lam * (p.k : ℝ) ^ 2 := by
  sorry

/-- (RS14) G5 for `LocalScore`. [50 lines]
Route: the proof of `growing_fast_part`: pointwise `‖∫_u velHess g t (chordPt) relV‖ ≤ A ‖relV‖` from `velHess_norm_le` for `G` (as `hl` gives
`velHess g t = velHess G t`), then `integral_mono_of_nonneg` (nonnegative integrand, no integrability needed) against `A · budgetW` as there. -/
theorem local_fast_part {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {A : ℝ}
    {g : ℝ × Phase → ℝ} (hl : LocalScore p A g) :
    ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
      ‖∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖ ≤ A * budgetW p a p.T := by
  sorry

/-- (RS15) `pieceC_bound` for `LocalScore`: `|∫ ∑ pieceC| ≤ A (budgetT + budgetW)`. [60 lines]
Route: `pieceC_bound` with `XC_abs_le a ha hG ht i j` applied to the `G` of `hl t ht` (rewrite `velHess g t = velHess G t`), `memSum_abs_le`, `transverse_budget`
(no `g`), `norm_integral_le_of_norm_le` with the integrable majorant `A ∑ F ψ ‖perpV‖` (`pair_trans_integrableOn`). -/
theorem local_pieceC {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (M : ℝ → Finset (Fin n)) (hM : GrowingList p M) {A : ℝ} {g : ℝ × Phase → ℝ} (hl : LocalScore p A g) :
    |∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceC p a g t i j| ≤
      A * (budgetT p a p.T + budgetW p a p.T) := by
  sorry

/-- (RS16) `pieceD_bound` for `LocalScore`: `|∫ ∑ pieceD| ≤ A budgetW`. [40 lines]  Route: `abs_XD_le`, `memSum_abs_le`, `local_fast_part`. -/
theorem local_pieceD {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (M : ℝ → Finset (Fin n)) (hM : GrowingList p M) {A : ℝ} {g : ℝ × Phase → ℝ} (hl : LocalScore p A g) :
    |∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceD p a g t i j| ≤
      A * budgetW p a p.T := by
  sorry

/-! ## Part IV: the radial piece, one integration by parts per pair and per bump -/

/-- (RS17) G7 with right endpoint `e ∈ [t₀,T]` instead of `T`. [80 lines]
Route: the proof of `radial_ibp` (`Growing/Radial.lean`) with `p.T` replaced by `e` in `Icc t₀ e`, `ac_ibp` on `[t₀,e]`, `hsub : uIcc t₀ e ⊆ uIcc 0 p.T`
(`hf_ac.mono`, `hK_ac.mono`); the AC facts are `relR_ac`, `scalarK_ac_deriv` (global on `[0,T]`), the derivative formula `hdc` is unchanged.  Applied to ONE bump
(`Cs`-score of `bumpIn α = subSum {α}`), never to the gated sum. -/
theorem radial_ibp_to {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) (i j : Fin n) (hij : i ≠ j) {t₀ e : ℝ}
    (ht₀ : t₀ ∈ Icc 0 p.T) (he : e ∈ Icc 0 p.T) (hte : t₀ ≤ e) :
    ∫ t in Icc t₀ e, dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j =
      correctionC p 1 (relR a t₀ i j) * scalarK g a t₀ i j - correctionC p 1 (relR a e i j) * scalarK g a e i j +
        (∫ t in Icc t₀ e, correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j) +
        (1 + 1 / (2 - p.sigma)) * p.lam * ∫ t in Icc t₀ e, deriv stressTheta (relR a t i j) *
          inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j := by
  sorry

/-- (RS18) Indicator integral over `S_ij ∩ Iio ρ`.  [60 lines]
Route: `growingPairSet_structure hM i j hne` (`S ⊆ Icc c T`, `Icc c T ⊆ S ∪ {c}`), `S ∩ Iio ρ =ᵐ Icc c ρ` when `c < ρ ≤ T` (differs from `Icc c ρ` by `{c, ρ}`),
`= ∅` when `ρ ≤ c`; as `indicator_setIntegral_eq`; `setIntegral_indicator`; `measure_singleton`. -/
theorem pairSet_Iio_integral {n : ℕ} {p : StressParams} {M : ℝ → Finset (Fin n)} (hM : GrowingList p M)
    (i j : Fin n) {ρ : ℝ} (hρ : ρ ∈ Icc 0 p.T) (f : ℝ → ℝ) :
    ∫ t in Icc 0 p.T, ((growingPairSet M p.T i j) ∩ Iio ρ).indicator f t =
      if (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < ρ then
        ∫ t in Icc (sInf (growingPairSet M p.T i j)) ρ, f t else 0 := by
  sorry

/-- (RS19) If `c_ij < ρ` and `ρ ≤ T` then both labels are present at `ρ` (monotone `m`).  [proved] -/
theorem pairSet_present_at {n : ℕ} {p : StressParams} {M : ℝ → Finset (Fin n)} (hM : GrowingList p M)
    (i j : Fin n) {ρ : ℝ} (hρ : ρ ∈ Icc 0 p.T) (hne : (growingPairSet M p.T i j).Nonempty)
    (hlt : sInf (growingPairSet M p.T i j) < ρ) : i ∈ M ρ ∧ j ∈ M ρ := by
  obtain ⟨s, hs, hsρ⟩ := exists_lt_of_csInf_lt hne hlt
  have hmono := hM.1 s ρ hs.1 hρ hsρ.le
  exact ⟨hmono hs.2.1, hmono hs.2.2⟩

/-- (RS20) G7 transferred to indicator integrals for one pair and ONE bump (the analogue of `pair_transfer` with `[c_ij, ρ]` in place of `[c_ij, T]`). [60 lines]
Route: `pairSet_Iio_integral` three times (the three integrands), `radial_ibp_to` with `t₀ = c_ij`, `e = ρ` (`growingPairSet_structure` gives `c_ij ∈ [0,T]`);
the `else` case is `0 = 0 + 0 + κ·0`. -/
theorem pair_bump_transfer {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    {h : ℝ × Phase → ℝ} (hh : StressScore p Cs h) {M : ℝ → Finset (Fin n)} (hM : GrowingList p M)
    {i j : Fin n} (hij : i ≠ j) {ρ : ℝ} (hρ : ρ ∈ Icc 0 p.T) :
    ∫ t in Icc 0 p.T, ((growingPairSet M p.T i j) ∩ Iio ρ).indicator
        (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK h a t i j) t =
      (if (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < ρ then
        correctionC p 1 (relR a (sInf (growingPairSet M p.T i j)) i j) *
            scalarK h a (sInf (growingPairSet M p.T i j)) i j -
          correctionC p 1 (relR a ρ i j) * scalarK h a ρ i j else 0) +
      (∫ t in Icc 0 p.T, ((growingPairSet M p.T i j) ∩ Iio ρ).indicator
        (fun t => correctionC p 1 (relR a t i j) * scalarKDeriv p h a t i j) t) +
      (1 + 1 / (2 - p.sigma)) * p.lam * (∫ t in Icc 0 p.T, ((growingPairSet M p.T i j) ∩ Iio ρ).indicator
        (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
          scalarK h a t i j) t) := by
  sorry

/-- (RS21) The pair transfer for the gated sum: sum of `pair_bump_transfer` over `α`, the entry terms and the interior terms merged BEFORE any bound. [100 lines]
Route: (1) pointwise `indicator S (pieceK gated) = ∑_α indicator (S ∩ Iio ρ_α) (F r' K_α)`: `pieces_gated`, `pieces_subSum`, `Finset.sum_filter`, `Set.indicator` algebra;
likewise for `c Kdsum` (definition of `Kdsum`) and for the `θ'` integrand (`scalarK gated = ∑_{alive} K_α` by `scalarK_subSum`);
(2) `integral_finset_sum` (integrability: `XK_continuousOn`/`cKd_integrableOn'`/`Y3_continuousOn` for `hP.2.1 {α}`, `IntegrableOn.indicator`);
(3) `pair_bump_transfer` for each `α` with `h = bumpIn α` (`subSum_singleton`, i.e. `hP.2.1 {α}`); (4) `∑_α if (ne ∧ c<ρ_α) then c K_α(c) else 0 = c · scalarK (subSum (aliveAt ρ c)) c`
(`scalarK_subSum`, `Finset.sum_filter`) = the entry term of `entryCost`; the removal terms are `removalCost` by definition. -/
theorem pair_transfer_gated {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ}
    (hρ : ∀ α, ρ α ∈ Icc 0 p.T) (hP : Packed p Tn c β A Jc) {M : ℝ → Finset (Fin n)}
    (hM : GrowingList p M) {i j : Fin n} (hij : i ≠ j) :
    ∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => pieceK p a (gatedSum Tn c ρ β) t i j) t =
      entryCost p a Tn c ρ β M i j - removalCost p a Tn c ρ β M i j +
      (∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => correctionC p 1 (relR a t i j) * Kdsum p Tn c ρ β a t i j) t) +
      (1 + 1 / (2 - p.sigma)) * p.lam * (∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
          scalarK (gatedSum Tn c ρ β) a t i j) t) := by
  sorry

/-- (RS22) Entry cost: one `c K` of the SUM of the alive bumps, `≤ 12 λ A` (G10 for `subSum (aliveAt ρ c_ij)`); times `≤ k²` pairs gives `λ k²`. [proved] -/
theorem entry_cost_le {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (Tn : ℝ)
    (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ} (hP : Packed p Tn c β A Jc)
    {M : ℝ → Finset (Fin n)} (hM : GrowingList p M) (i j : Fin n) :
    |entryCost p a Tn c ρ β M i j| ≤ 12 * p.lam * A := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hA : 0 ≤ A := le_trans (norm_nonneg _) (velHess_norm_le hT (hP.2.1 ∅) ⟨le_rfl, hT⟩ 0)
  unfold entryCost
  split_ifs with hne
  · obtain ⟨hmem, -, -⟩ := growingPairSet_structure hM i j hne
    exact growing_endpoint_cost p a ha _ (hP.2.1 _) i j hmem
  · rw [abs_zero]
    positivity

/-- (RS23) One bump's scalar at a time of `[0,T]`: `|K_α(t)| ≤ Jc · ψ(relV) ∫_u positiveBump(free - c_α)(chord point)`. [40 lines]
Route: `scalarK = ψ ∫ hessNN`, `hessNN = ⟨n, velHess n⟩`, `|hessNN| ≤ ‖velHess‖` (`‖relN‖ ≤ 1`, `relN_norm_le_one`), `hP.2.2`, `norm_setIntegral_le_of_norm_le`-type bound
(`setIntegral_mono_on`, integrability by continuity of `u ↦ chordPt a t i j u`; `positiveBump` is continuous), `0 ≤ ψ ≤ 1`. -/
theorem scalarK_bump_le {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (Tn : ℝ)
    (c : Fin m → Phase) (β : Fin m → Phase → ℝ) {A Jc : ℝ} (hP : Packed p Tn c β A Jc) (α : Fin m)
    {t : ℝ} (ht : t ∈ Icc 0 p.T) (i j : Fin n) :
    |scalarK (bumpIn Tn (c α) (β α)) a t i j| ≤
      Jc * (stressPsi (relV a t i j) *
        ∫ u in Icc (0 : ℝ) 1, positiveBump (freeCoordinate Tn t (chordPt a t i j u) - c α)) := by
  sorry

/-- (RS24) Removal cost: each removal `α` is charged its own `nominalRemovalJump` (`|c(r)| ≤ 12 λ μ(r)` as `hcμ` in `radial_pair_pointwise`, `RS23`), NO factor `k`. [70 lines]
Route: `|removalCost| ≤ ∑_α if (ne ∧ c<ρ_α) then 12 λ μ(r(ρ_α)) · Jc ψ ∫ bump else 0`; the condition gives `i,j ∈ M(ρ_α)` (`pairSet_present_at`), so the pair is in the sum of
`nominalRemovalJump α`; swap `∑_{i<j}` and `∑_α` (`Finset.sum_comm`), enlarge the sums to all pairs of `M (ρ α)` (summands `≥ 0`). -/
theorem removal_cost_le {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (Tn : ℝ)
    (b : RemovableBumps) (β : Fin b.m → Phase → ℝ) {A Jc : ℝ} (hρ : ∀ α, b.removal α ∈ Icc 0 p.T)
    (hP : Packed p Tn b.center β A Jc) (hJ : 0 ≤ Jc) {M : ℝ → Finset (Fin n)} (hM : GrowingList p M) :
    ∑ i, ∑ j ∈ Finset.Ioi i, |removalCost p a Tn b.center b.removal β M i j| ≤
      12 * Jc * ∑ α, nominalRemovalJump Tn p a M b α := by
  sorry

/-- (RS25) The interior term is integrable: `c Kdsum = ∑_α indicator (Iio ρ_α) (c K_α')`.  [30 lines]
Route: `cKd_integrableOn'` for `hP.2.1 {α}` and `IntegrableOn.indicator`, `Finset.sum_filter`. -/
theorem kdsum_integrableOn {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ}
    (hP : Packed p Tn c β A Jc) {i j : Fin n} (hij : i ≠ j) :
    IntegrableOn (fun t => correctionC p 1 (relR a t i j) * Kdsum p Tn c ρ β a t i j) (Icc 0 p.T) := by
  sorry

/-- (RS26) G8 for the SUM of the alive bumps: the budgets are used once, with the score constant `A` of the whole sum. [40 lines after the refactor, else 110]
Route: `Kdsum t = scalarKDeriv p (subSum (aliveAt ρ t)) a t i j` (`scalarKDeriv_subSum`), `radial_pair_pointwise` with `hg := hP.2.1 (aliveAt ρ t)`, then the integration part of
`radial_remainder_budget` (`stress_chord_bound`, `transverse_budget`; the part after `hpt`, which does not use `g`; refactor it into `radial_remainder_of_pointwise`). -/
theorem gated_remainder (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ},
      Packed p Tn c β A Jc →
      (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
        |correctionC p 1 (relR a t i j) * Kdsum p Tn c ρ β a t i j|) ≤
      C * A * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T)) := by
  sorry

/-! ## Part V: what is needed from W1, and the assembly -/

/-- (RS27) The bound of `K'` used in the abstract `G9` (`hK` inside `radial_pair_pointwise`, extracted).  [40 lines: cut `hK` out of `radial_pair_pointwise`] -/
theorem scalarKDeriv_norm_le {n : ℕ} {p : StressParams} (hp : p.Valid) (a : StressPaths n) (ha : StressData p a)
    {Cs : ℝ} {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {Cψ : ℝ}
    (hCψ : ∀ w : Pos, ‖fderiv ℝ stressPsi w‖ ≤ Cψ) {t : ℝ} (ht : t ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    ‖scalarKDeriv p g a t i j‖ ≤
      Cψ * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) * Cs +
        stressPsi (relV a t i j) * (Cs / (1 + p.T) + Cs * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) +
          2 * (Cs * ((relR a t i j)⁻¹ * ‖perpV a t i j‖))) := by
  sorry

/-- (RS28) The hypotheses of W1's abstract lemma for `K = scalarK (gatedSum ..)`: `|K| ≤ A` and the formula with jumps `ΔK_α = -K_α(ρ_α)`. [70 lines]
Route: `|K t| ≤ A`: `gated_slice`, `scalarK_abs_le` for `hP.2.1 (aliveAt ρ t)`.  For the formula: `K = ∑_α 1[t<ρ_α] K_α` (`scalarK_subSum`); for each `α` three cases
`ρ_α ≤ t₁` (both sides `0`), `t₂ < ρ_α` (`scalarK_ac_deriv`, FTC on `[t₁,t₂]`), `t₁ < ρ_α ≤ t₂` (`K_α(t₁) = K_α(ρ) - ∫_{t₁}^{ρ} K_α'`, indicator `0` on `[ρ,t₂]`);
`integral_finset_sum`, interval integrability from `kdsum_integrableOn`-type facts (`cKd` is not needed: `K_α'` integrable by `scalarK_ac_deriv`). -/
theorem K_total_jump_structure {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (Tn : ℝ)
    (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ} (hP : Packed p Tn c β A Jc)
    (hρ : ∀ α, ρ α ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    (∀ t ∈ Icc 0 p.T, |scalarK (gatedSum Tn c ρ β) a t i j| ≤ A) ∧
    (∀ t₁ ∈ Icc 0 p.T, ∀ t₂ ∈ Icc 0 p.T, t₁ ≤ t₂ →
      IntervalIntegrable (fun t => Kdsum p Tn c ρ β a t i j) volume t₁ t₂ ∧
      scalarK (gatedSum Tn c ρ β) a t₂ i j - scalarK (gatedSum Tn c ρ β) a t₁ i j =
        (∫ t in t₁..t₂, Kdsum p Tn c ρ β a t i j) +
          ∑ α, if t₁ < ρ α ∧ ρ α ≤ t₂ then -scalarK (bumpIn Tn (c α) (β α)) a (ρ α) i j else 0) := by
  sorry

/-- (RS29) THE SINGLE INPUT FROM W1: `JumpTransition`, i.e. G9 for a piecewise AC scalar with finitely many jumps.  [W1: the abstract lemma; here 20 lines of instantiation
with `K_total_jump_structure` and `scalarKDeriv_norm_le` (applied to `subSum (aliveAt ρ t)`)]. -/
theorem jump_transition (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    JumpTransition sigma B := by
  sorry

/-- (RS30) Jump term of the θ-estimate against `nominalRemovalJump`: `λ ∑_α ∑_{pairs ∈ M(ρ_α)} μ ψ ∫ ‖D_v² bump_α‖ ≤ Jc ∑_α nominalRemovalJump α`. [30 lines]
Route: the last clause of `Packed` at `t = ρ_α` integrated over the chord (as in `scalarK_bump_le`), `Finset.mul_sum`, `mul_assoc`; all terms `≥ 0`. -/
theorem jump_term_le {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (Tn : ℝ)
    (b : RemovableBumps) (β : Fin b.m → Phase → ℝ) {A Jc : ℝ} (hρ : ∀ α, b.removal α ∈ Icc 0 p.T)
    (hP : Packed p Tn b.center β A Jc) (hJ : 0 ≤ Jc) (M : ℝ → Finset (Fin n)) :
    p.lam * ∑ α, ∑ i ∈ M (b.removal α), ∑ j ∈ (M (b.removal α)).filter (fun j => i < j),
        stressMu (relR a (b.removal α) i j) *
          bumpHessSize Tn (b.center α) (β α) a (b.removal α) i j ≤
      Jc * ∑ α, nominalRemovalJump Tn p a M b α := by
  sorry

/-- (RS31) Abstract theorem for any `Packed` family (test and majorant at once).  [120 lines, the assembly]
Route: the proof of `growing_work_budget_form_of`: (1) `hfun`: pointwise four-term identity for `gatedSum` from `pair_split_pointwise` applied to `G = subSum (aliveAt ρ t)`
(`velDerivs_contDiff` for `C¹` of `velGrad`, `velHess`; `gated_slice`; `pieces_gated`); (2) `integral_four_congr` with the integrability from `gated_pieces_integrable` +
`memSum_integrableOn'`; (3) A: `local_spatial_term` (`localScore_gated`), C: `local_pieceC`, D: `local_pieceD`; (4) K: `memSum_integral_eq` (pair integrability from `gated_pieces_integrable`),
`pair_transfer_gated`, `pairsum_split`-type algebra (with `E = entry - removal`), `pairsum_const_le` with `entry_cost_le` (`n ≤ k`: `12 λ A k²`), `removal_cost_le`,
`pairsum_indicator_abs_le` with `kdsum_integrableOn` and `gated_remainder`, and `hJ` (`JumpTransition`, converted by `memSum_integral_eq`) with `jump_term_le`;
(5) `final_arith`-style bookkeeping with `X`.  Constant `C = 30 + C8 + C9`. -/
theorem gated_budget_form (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B)
    (hJ : JumpTransition sigma B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (M : ℝ → Finset (Fin n)), GrowingList p M → ∀ (b : RemovableBumps)
      (β : Fin b.m → Phase → ℝ) (Tn : ℝ) {A Jc : ℝ}, 0 ≤ Jc → (∀ α, b.removal α ∈ Icc 0 p.T) →
      Packed p Tn b.center β A Jc →
      |signedGrowingWork p a M (gatedSum Tn b.center b.removal β)| ≤
        C * (1 + A) * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
          p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) +
        C * Jc * ∑ α, nominalRemovalJump Tn p a M b α := by
  sorry

/-! ## Part VI: the parent -/

/-- Sum of the budgets is nonnegative.  [proved] -/
theorem work_expr_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) :
    0 ≤ p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
      p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  obtain ⟨-, -, -, hnn, -⟩ := StressRest.budgets_continuous_nonneg p a ha
  obtain ⟨hWn, hTn, hBn, hEn⟩ := hnn p.T ⟨hT, le_rfl⟩
  have hexc : 0 ≤ (excursionBudget p a p.T).toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ p.lam * (p.k : ℝ) ^ 2 := mul_nonneg hlam (sq_nonneg _)
  have h2 : 0 ≤ p.lam * (budgetB p a p.T + p.k * budgetE a p.T) :=
    mul_nonneg hlam (add_nonneg hBn (mul_nonneg hk0 hEn))
  linarith

/-- `nominalRemovalJump ≥ 0`.  [proved] -/
theorem nominalRemovalJump_nonneg {n : ℕ} (Tn : ℝ) {p : StressParams} (hp : p.Valid) (a : StressPaths n)
    (m : ℝ → Finset (Fin n)) (b : RemovableBumps) (α : Fin b.m) : 0 ≤ nominalRemovalJump Tn p a m b α := by
  unfold nominalRemovalJump
  refine mul_nonneg hp.2.2.2.2.2.2.2.1.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  refine mul_nonneg (mul_nonneg (stressMu_pos_le_one _).1.le (StressChord.stressPsi_facts.2.1 _).1) ?_
  exact setIntegral_nonneg measurableSet_Icc (fun u _ => positiveBump_nonneg' _)

/-- (RS32) R3 in the Tnom form (`p.T ≤ Tnom`, `k ≤ Tnom`), from `gated_budget_form` for the test and for the majorant.  [proved from RS4-RS6, RS31]
`C := C3 (2 + C1 + C2)(1 + Cb)` where `C3` is the constant of `gated_budget_form`, `C1`, `C2` those of `packed_test`, `packed_majorant`. -/
theorem removable_budget_form_nominal (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B)
    (hJ : JumpTransition sigma B) (Cb : ℝ) (hCb : 0 ≤ Cb) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ Tnom : ℝ, p.T ≤ Tnom → (p.k : ℝ) ≤ Tnom →
      ∀ (m : ℝ → Finset (Fin n)), GrowingList p m → ∀ b : RemovableBumps, b.Valid p Cb →
      |signedGrowingWork p a m (nominalRemovableTest Tnom b)| +
        |signedGrowingWork p a m (nominalRemovableMajorant Tnom b)| ≤
      C * (1 + Cb) * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) +
      C * ∑ α, nominalRemovalJump Tnom p a m b α := by
  obtain ⟨C1, hC1, hP1⟩ := packed_test
  obtain ⟨C2, hC2, hP2⟩ := packed_majorant
  obtain ⟨C3, hC3, hG⟩ := gated_budget_form sigma B hsigma hsigma' hB hJ
  refine ⟨C3 * (2 + C1 + C2) * (1 + Cb), by positivity, ?_⟩
  intro n p a hσ hBx ha Tnom hpT hkT m hm b hb
  have hk1 : (1 : ℝ) ≤ p.k := by exact_mod_cast ha.valid.2.1
  have hTn1 : 1 ≤ Tnom := hk1.trans hkT
  have hρ : ∀ α, b.removal α ∈ Icc 0 p.T := hb.2.1
  have hsep := hb.2.2.1
  have hX := work_expr_nonneg p a ha
  have hJ0 : 0 ≤ ∑ α, nominalRemovalJump Tnom p a m b α :=
    Finset.sum_nonneg fun α _ => nominalRemovalJump_nonneg Tnom ha.valid a m b α
  obtain ⟨e1, e2⟩ := nominal_eq_gated Tnom b
  rw [e1, e2]
  have h1 := hG p a hσ hBx ha m hm b b.bump Tnom (mul_nonneg hC1.le hCb) hρ (hP1 p Tnom Cb b hpT hTn1 hCb hb)
  have h2 := hG p a hσ hBx ha m hm b (fun _ => positiveBump) Tnom hC2.le hρ (hP2 p Tnom b.center hsep hpT hTn1)
  set X := p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
    p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal
  set J := ∑ α, nominalRemovalJump Tnom p a m b α
  have hs : 0 ≤ C3 * (2 + C1 + C2) := by positivity
  have hq1 : 2 + C2 + C1 * (1 + Cb) ≤ (2 + C1 + C2) * (1 + Cb) * (1 + Cb) := by
    nlinarith [mul_nonneg hC1.le hCb, mul_nonneg hC2.le hCb, mul_nonneg hCb hCb,
      mul_nonneg (mul_nonneg hCb hCb) hC1.le, mul_nonneg (mul_nonneg hCb hCb) hC2.le]
  have hq2 : C1 * Cb + C2 ≤ (2 + C1 + C2) * (1 + Cb) := by
    nlinarith [mul_nonneg hC1.le hCb, mul_nonneg hC2.le hCb]
  have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq1 hX) hC3.le
  have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq2 hJ0) hC3.le
  nlinarith [k1, k2, h1, h2]


/-- (RS33) R3 with the statement UNCHANGED (blueprint `StressRest.lean` l. 766): the case `Tnom = p.T` of the nominal form
(`removableTest p b = nominalRemovableTest p.T b`, `removableMajorant p b = nominalRemovableMajorant p.T b`, `removalJump = nominalRemovalJump p.T` by `rfl`).  [proved] -/
theorem removable_budget_form (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B)
    (Cb : ℝ) (hCb : 0 ≤ Cb) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → (p.k : ℝ) ≤ p.T → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m →
      ∀ b : RemovableBumps, b.Valid p Cb →
      |signedGrowingWork p a m (removableTest p b)| + |signedGrowingWork p a m (removableMajorant p b)| ≤
        C * (1 + Cb) * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
          p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) +
        C * ∑ α, removalJump p a m b α := by
  obtain ⟨C, hC, h⟩ := removable_budget_form_nominal sigma B hsigma hsigma' hB
    (jump_transition sigma B hsigma hsigma' hB) Cb hCb
  refine ⟨C, hC, fun p a hσ hBx ha hk m hm b hb => ?_⟩
  exact h p a hσ hBx ha p.T le_rfl hk m hm b hb

end RepulsiveChaos.RemovableSplit
