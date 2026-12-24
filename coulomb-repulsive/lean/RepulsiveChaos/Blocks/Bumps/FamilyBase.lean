module
public import RepulsiveChaos.Blocks.EndgameDefs
public import RepulsiveChaos.Blocks.Entries.Basic
public import RepulsiveChaos.Stress.Rest.Removable.Defs

/-! # Part EB of the block-test split: the encounter bumps as a removable family.
Definitions are copied verbatim from `harness/blueprint/lean/BlockTestSplit.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-- Ungated bump of the encountered label `j`, in physical variables (the factor of `encounterBump`). -/
noncomputable def bumpAt (ψ : Pos → ℝ) (b : PhysicalBlock N) (j : Fin N) (u : ℝ) (z : Phase) : ℝ :=
  ψ (((blockH N * bumpW b.δ N)⁻¹) • (z.1 - u • z.2 - (blockInitial b j).1)) *
    ψ ((bumpW b.δ N)⁻¹ • (z.2 - (blockInitial b j).2))

/-- The encounter entries of a trace, each with its encountered label `j` (cause `encounter i j`), in list order. -/
noncomputable def encList (es : List (GroupEntry N)) : List (GroupEntry N × Fin N) :=
  es.filterMap (fun e => match e.cause with
    | .encounter _ j => some (e, j)
    | .velocity _ => none)

/-- The bump profile `ψ ⊗ ψ` on the phase space. -/
noncomputable def bumpPair (ψ : Pos → ℝ) (w : Phase) : ℝ := ψ w.1 * ψ w.2

/-- Centre of the bump of the encountered label `j`, in the stress coordinates `(x/(HW), v/W)` of its initial mark. -/
noncomputable def encCenter (b : PhysicalBlock N) (j : Fin N) : Phase :=
  (((blockH N * bumpW b.δ N)⁻¹) • (blockInitial b j).1, (bumpW b.δ N)⁻¹ • (blockInitial b j).2)

/-- (EB1a) The profile `ψ ⊗ ψ` is a valid removable bump. -/
theorem bumpPair_valid (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ Cbump : ℝ, 0 ≤ Cbump ∧ ContDiff ℝ 3 (bumpPair ψ) ∧
      (∀ w : Phase, 20 < phaseEuclideanNorm w → bumpPair ψ w = 0) ∧
      ∀ (w : Phase) (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (bumpPair ψ) w‖ ≤ Cbump := by
  obtain ⟨hsm, -, -, hz⟩ := hψ
  set K : Set Phase := Metric.closedBall (0 : Pos) 10 ×ˢ Metric.closedBall (0 : Pos) 10 with hK
  have key : ∀ x : Pos, x ∉ Metric.closedBall (0 : Pos) 10 → 10 ≤ ‖x‖ := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  have hsupp : ∀ w : Phase, w ∉ K → bumpPair ψ w = 0 := by
    intro w hw
    by_cases h1 : w.1 ∈ Metric.closedBall (0 : Pos) 10
    · have h2 : w.2 ∉ Metric.closedBall (0 : Pos) 10 := fun h2 => hw ⟨h1, h2⟩
      simp [bumpPair, hz _ (key _ h2)]
    · simp [bumpPair, hz _ (key _ h1)]
  have hC : ContDiff ℝ (⊤ : ℕ∞) (bumpPair ψ) :=
    (hsm.comp contDiff_fst).mul (hsm.comp contDiff_snd)
  have hcs : HasCompactSupport (bumpPair ψ) :=
    HasCompactSupport.intro (IsCompact.prod (isCompact_closedBall _ _) (isCompact_closedBall _ _))
      (fun w hw => hsupp w hw)
  have hbd : ∀ j : ℕ, ∃ M : ℝ, ∀ w : Phase, ‖iteratedFDeriv ℝ j (bumpPair ψ) w‖ ≤ M := fun j =>
    (hC.continuous_iteratedFDeriv (m := j) (by simp)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv j)
  choose M hM using hbd
  refine ⟨∑ j ∈ Finset.range 4, |M j|, Finset.sum_nonneg (fun j _ => abs_nonneg _),
    hC.of_le (by simp), fun w hw => ?_, fun w j hj => ?_⟩
  · by_cases h1 : 10 ≤ ‖w.1‖
    · simp [bumpPair, hz _ h1]
    by_cases h2 : 10 ≤ ‖w.2‖
    · simp [bumpPair, hz _ h2]
    exfalso
    simp only [not_le] at h1 h2
    unfold phaseEuclideanNorm at hw
    rw [Real.lt_sqrt (by norm_num)] at hw
    nlinarith [norm_nonneg w.1, norm_nonneg w.2]
  · have hjm : j ∈ Finset.range 4 := Finset.mem_range.2 (by omega)
    exact (hM j w).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg (M i)) hjm))

/-- (EB1e) `encounterBump` as a sum over the encounter list. -/
theorem encounterBump_eq_sum (ψ : Pos → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (z : Phase) :
    encounterBump ψ b es u z = (bumpW b.δ N)^2 *
      ((encList es).map (fun p => if u < p.1.time then bumpAt ψ b p.2 u z else 0)).sum := by
  unfold encounterBump
  congr 1
  induction es with
  | nil => simp [encList]
  | cons e es ih =>
    rcases e with ⟨t, L, c⟩
    cases c with
    | velocity j => simpa [encList, List.filterMap_cons] using ih
    | encounter i j =>
      simp only [encList, List.filterMap_cons, List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih]
      simp only [bumpAt]

/-- (EB1f) Change of variables to the stress coordinates. -/
theorem bumpAt_stress (ψ : Pos → ℝ) (b : PhysicalBlock N) (hN : 1 ≤ N) (j : Fin N) (s : ℝ) (z : Phase) (τ : ℝ) :
    bumpAt ψ b j (coreRadius b.δ N * s / bumpW b.δ N) (coreRadius b.δ N • z.1, bumpW b.δ N • z.2) =
        bumpPair ψ (freeCoordinate (localTime b.δ N) s z - encCenter b j) ∧
      (coreRadius b.δ N * s / bumpW b.δ N < τ ↔ s < bumpW b.δ N * τ / coreRadius b.δ N) := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hcore : 0 < coreRadius b.δ N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by linarith) _
  have hW : 0 < bumpW b.δ N := by
    unfold bumpW; exact Real.rpow_pos_of_pos (by linarith) _
  have hH : 0 < blockH N := by
    unfold blockH; exact Real.sqrt_pos.2 (by unfold spacingD; exact Real.rpow_pos_of_pos (by linarith) _)
  constructor
  · have hloc : (localTime b.δ N)⁻¹ = (blockH N * bumpW b.δ N)⁻¹ * coreRadius b.δ N := by
      unfold localTime; rw [inv_div]; ring
    have hsc : (coreRadius b.δ N * s / bumpW b.δ N) • (bumpW b.δ N • z.2) =
        (coreRadius b.δ N * s) • z.2 := by
      rw [smul_smul]; congr 1; field_simp
    have hw : (bumpW b.δ N)⁻¹ • (bumpW b.δ N • z.2 - (blockInitial b j).2) = z.2 - (bumpW b.δ N)⁻¹ • (blockInitial b j).2 := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hW.ne', one_smul]
    have h1 : (blockH N * bumpW b.δ N)⁻¹ • (coreRadius b.δ N • z.1 - (coreRadius b.δ N * s / bumpW b.δ N) • (bumpW b.δ N • z.2) - (blockInitial b j).1) =
        (localTime b.δ N)⁻¹ • (z.1 - s • z.2) - (blockH N * bumpW b.δ N)⁻¹ • (blockInitial b j).1 := by
      rw [hsc, hloc]; module
    unfold bumpAt bumpPair encCenter freeCoordinate
    dsimp only
    rw [Prod.fst_sub, Prod.snd_sub, h1, hw]
  · rw [div_lt_iff₀ hW, lt_div_iff₀ hcore]
    constructor <;> intro h <;> nlinarith

end RepulsiveChaos.BlockTestSplit
