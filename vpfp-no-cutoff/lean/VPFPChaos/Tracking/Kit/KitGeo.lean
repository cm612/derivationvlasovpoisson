module

public import VPFPChaos.Tracking.Statements

/-!
# Tracking kit: geometry and `InRange` consequences

Second half of the block-independent `trkKit_` toolkit: elementary metric facts for
`dPhase` and `dPath`, monotonicity and diagonal bounds for `couplingCost`, and the
`InRange` small-`N` lemma of the plan (`inRange_large`).

Main declarations: `trkKit_dPath_triangle`, `trkKit_couplingCost_diag_le`,
`trkKit_inRange_large`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal


/-! ## Geometry of `dPhase`, `dPath` and `couplingCost` -/

/-- `dPhase` is nonnegative. -/
lemma trkKit_dPhase_nonneg (x y : Phase) : 0 ≤ dPhase x y := by
  unfold dPhase; positivity

/-- `dPhase` is symmetric. -/
lemma trkKit_dPhase_symm (x y : Phase) : dPhase x y = dPhase y x := by
  unfold dPhase
  rw [norm_sub_rev (a := x.1) (b := y.1), norm_sub_rev (a := x.2) (b := y.2)]

/-- Triangle inequality for `dPhase`. -/
lemma trkKit_dPhase_triangle (x y z : Phase) :
    dPhase x z ≤ dPhase x y + dPhase y z := by
  unfold dPhase
  have h1 : ‖x.1 - z.1‖ ≤ ‖x.1 - y.1‖ + ‖y.1 - z.1‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (x.1 - y.1) (y.1 - z.1)
  have h2 : ‖x.2 - z.2‖ ≤ ‖x.2 - y.2‖ + ‖y.2 - z.2‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (x.2 - y.2) (y.2 - z.2)
  have hsum : ‖x.1 - z.1‖ + ‖x.2 - z.2‖ ≤
      (‖x.1 - y.1‖ + ‖x.2 - y.2‖) + (‖y.1 - z.1‖ + ‖y.2 - z.2‖) := by linarith
  calc ENNReal.ofReal (‖x.1 - z.1‖ + ‖x.2 - z.2‖)
      ≤ ENNReal.ofReal ((‖x.1 - y.1‖ + ‖x.2 - y.2‖) +
          (‖y.1 - z.1‖ + ‖y.2 - z.2‖)) := ENNReal.ofReal_le_ofReal hsum
    _ = ENNReal.ofReal (‖x.1 - y.1‖ + ‖x.2 - y.2‖) +
          ENNReal.ofReal (‖y.1 - z.1‖ + ‖y.2 - z.2‖) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Triangle inequality for the uniform path distance `dPath`. -/
lemma trkKit_dPath_triangle {T : ℝ} (a b c : Path T) :
    dPath a c ≤ dPath a b + dPath b c := by
  unfold dPath
  refine iSup_le fun t => ?_
  refine le_trans (trkKit_dPhase_triangle (a t) (b t) (c t)) ?_
  gcongr
  · exact le_iSup (fun s => dPhase (a s) (b s)) t
  · exact le_iSup (fun s => dPhase (b s) (c s)) t

/-- Monotonicity of `couplingCost` in the cost. -/
lemma trkKit_couplingCost_le_of_le {α : Type*} [MeasurableSpace α] {c c' : α → α → ℝ≥0∞}
    (h : ∀ x y, c x y ≤ c' x y) (μ μ' : Measure α) :
    couplingCost c μ μ' ≤ couplingCost c' μ μ' := by
  unfold couplingCost
  refine iInf₂_mono fun π _ => ?_
  exact lintegral_mono fun q => h q.1 q.2

/-- The diagonal coupling bounds `couplingCost` by the diagonal integral. -/
lemma trkKit_couplingCost_diag_le {α : Type*} [MeasurableSpace α] (c : α → α → ℝ≥0∞)
    (μ : Measure α)
    (hc : Measurable (fun q : α × α => c q.1 q.2)) :
    couplingCost c μ μ ≤ ∫⁻ x, c x x ∂μ := by
  unfold couplingCost
  have hdiag : Measurable fun x : α => (x, x) := Measurable.prodMk measurable_id measurable_id
  have hmem : (μ.map (fun x : α => (x, x))).map Prod.fst = μ ∧
      (μ.map (fun x : α => (x, x))).map Prod.snd = μ := by
    constructor
    · rw [Measure.map_map measurable_fst hdiag]
      have : (Prod.fst ∘ fun x : α => (x, x)) = id := by funext x; rfl
      rw [this, Measure.map_id]
    · rw [Measure.map_map measurable_snd hdiag]
      have : (Prod.snd ∘ fun x : α => (x, x)) = id := by funext x; rfl
      rw [this, Measure.map_id]
  refine le_trans (iInf₂_le (μ.map (fun x : α => (x, x))) hmem) ?_
  rw [lintegral_map hc hdiag]


/-! ## Elementary `InRange` consequences -/

/-- `InRange` forces `ν ≥ 0` (for `N ≥ 2`). -/
lemma trkKit_inRange_nonneg {L₀ ν : ℝ} {N : ℕ} (hN : 2 ≤ N) (h : InRange L₀ ν N) : 0 ≤ ν := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hexp : 0 < Real.exp (L₀ * Real.log (Real.exp 1 + N) ^ (1 / 3 : ℝ)) := Real.exp_pos _
  have hNpow : 0 < (N : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hNpos _
  have : 0 ≤ (N : ℝ) ^ (-(2 / 3) : ℝ) * Real.exp (L₀ * Real.log (Real.exp 1 + N) ^ (1 / 3 : ℝ)) :=
    le_of_lt (mul_pos hNpow hexp)
  linarith [h.1]

/-- `inRange_large`: for every `N₀` there is `L₀ > 0` such that `InRange L₀ ν N`
with `N ≥ 2` forces `N₀ ≤ N`. -/
lemma trkKit_inRange_large (N₀ : ℕ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {N : ℕ} {ν : ℝ}, 2 ≤ N → InRange L₀ ν N → N₀ ≤ N := by
  rcases Nat.eq_zero_or_pos N₀ with h0 | hpos
  · refine ⟨1, by norm_num, fun {N} {ν} _ _ => ?_⟩
    omega
  · refine ⟨Real.log (N₀ : ℝ) + 1, ?_, fun {N} {ν} hN hRange => ?_⟩
    · have hN₀pos : (0 : ℝ) < N₀ := by exact_mod_cast hpos
      have := Real.log_nonneg (by exact_mod_cast hpos : (1 : ℝ) ≤ N₀)
      linarith
    · by_contra hlt
      have hlt' : N < N₀ := not_le.mp hlt
      have hN1 : 1 ≤ N := by omega
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hN₀pos : (0 : ℝ) < N₀ := by exact_mod_cast hpos
      have hNleN₀ : (N : ℝ) ≤ N₀ := by exact_mod_cast (le_of_lt hlt')
      have hL₀pos : 0 < Real.log (N₀ : ℝ) + 1 := by
        have := Real.log_nonneg (by exact_mod_cast hpos : (1 : ℝ) ≤ N₀)
        linarith
      have hbase : (1 : ℝ) ≤ Real.log (Real.exp 1 + N) := by
        have hge : Real.exp 1 ≤ Real.exp 1 + N := by linarith
        have h1 : Real.log (Real.exp 1) ≤ Real.log (Real.exp 1 + N) :=
          Real.log_le_log (Real.exp_pos 1) hge
        rw [Real.log_exp] at h1
        exact h1
      have hbasepos : 0 < Real.log (Real.exp 1 + N) := lt_of_lt_of_le zero_lt_one hbase
      have hcube : (1 : ℝ) ≤ Real.log (Real.exp 1 + N) ^ (1 / 3 : ℝ) := by
        calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
          _ ≤ Real.log (Real.exp 1 + N) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) hbase (by norm_num)
      have hcube0 : 0 ≤ Real.log (Real.exp 1 + N) ^ (1 / 3 : ℝ) :=
        le_trans zero_le_one hcube
      have hExp : Real.exp (Real.log (N₀ : ℝ) + 1) ≤
          Real.exp ((Real.log (N₀ : ℝ) + 1) * Real.log (Real.exp 1 + N) ^ (1 / 3 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hL₀pos, hcube]
      have hExpN₀ : Real.exp (Real.log (N₀ : ℝ) + 1) = (N₀ : ℝ) * Real.exp 1 := by
        rw [Real.exp_add, Real.exp_log hN₀pos]
      have hpow : (N₀ : ℝ) ^ (-(2 / 3) : ℝ) ≤ (N : ℝ) ^ (-(2 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hNpos hNleN₀ (by norm_num)
      have hprod : (N₀ : ℝ) ^ (-(2 / 3) : ℝ) * ((N₀ : ℝ) * Real.exp 1) ≤
          (N : ℝ) ^ (-(2 / 3) : ℝ) *
            Real.exp ((Real.log (N₀ : ℝ) + 1) * Real.log (Real.exp 1 + N) ^ (1 / 3 : ℝ)) := by
        refine mul_le_mul hpow ?_ ?_ ?_
        · rw [← hExpN₀]
          exact hExp
        · positivity
        · exact Real.rpow_nonneg hNpos.le _
      have hge2 : (2 : ℝ) ≤ (N₀ : ℝ) ^ (-(2 / 3) : ℝ) * ((N₀ : ℝ) * Real.exp 1) := by
        have hsimp : (N₀ : ℝ) ^ (-(2 / 3) : ℝ) * ((N₀ : ℝ) * Real.exp 1) =
            ((N₀ : ℝ) ^ (-(2 / 3) : ℝ) * (N₀ : ℝ)) * Real.exp 1 := by ring
        rw [hsimp]
        have hNm : (N₀ : ℝ) ^ (-(2 / 3) : ℝ) * (N₀ : ℝ) = (N₀ : ℝ) ^ (1 / 3 : ℝ) := by
          calc (N₀ : ℝ) ^ (-(2 / 3) : ℝ) * (N₀ : ℝ)
              = (N₀ : ℝ) ^ (-(2 / 3) : ℝ) * (N₀ : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (N₀ : ℝ) ^ (-(2 / 3) + 1 : ℝ) := by rw [← Real.rpow_add hN₀pos]
            _ = (N₀ : ℝ) ^ (1 / 3 : ℝ) := by norm_num
        rw [hNm]
        have h13 : (1 : ℝ) ≤ (N₀ : ℝ) ^ (1 / 3 : ℝ) := by
          calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
            _ ≤ (N₀ : ℝ) ^ (1 / 3 : ℝ) :=
                Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hpos) (by norm_num)
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        calc (2 : ℝ) = 1 * 2 := by norm_num
          _ ≤ (N₀ : ℝ) ^ (1 / 3 : ℝ) * Real.exp 1 :=
              mul_le_mul h13 he2 (by norm_num) (by linarith)
      have hle1 : (N : ℝ) ^ (-(2 / 3) : ℝ) *
          Real.exp ((Real.log (N₀ : ℝ) + 1) * Real.log (Real.exp 1 + N) ^ (1 / 3 : ℝ)) ≤ 1 := by
        linarith [hRange.1, hRange.2]
      linarith

end VPFPChaos.Tracking
