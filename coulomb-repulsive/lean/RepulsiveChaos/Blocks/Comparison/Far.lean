module
public import RepulsiveChaos.Blocks.Comparison.MixedSum
public import RepulsiveChaos.Blocks.Score
public import RepulsiveChaos.Blocks.Regular.Assembly
public import RepulsiveChaos.Blocks.Exterior

/-! (LW2-7) Far pairs (plan `BlockTestSplit.lean`, Part LW): on a step of block-time length `ℓ = ab.2 - ab.1`, with `|𝓛| ≤ Csize p` and `|B u| ≤ k`
(so `|𝓛 ∪ B| ≤ Csize p + k ≤ (Csize/Cstar + 1) k`): each far term is at most `charge·d⁻² · Cs = D/c₀² · Cs` with `d = stepSide ≥ core`,
hence `farSlice ≤ |S|² · D Cs/c₀²`, and the integral over the step is at most `C k² D ℓ`.
Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

/-- The outer branch of `coreForce`: for `‖x‖ ≥ d ≥ ε`, `‖coreForce ε σ x‖ ≤ d⁻²`. -/
theorem lw_force_outer {ε σ d : ℝ} (hd : 0 < d) (hεd : ε ≤ d) (x : Pos) (hx : d ≤ ‖x‖) :
    ‖coreForce ε σ x‖ ≤ (d^2)⁻¹ := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    linarith
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hε : ε ≤ ‖x‖ := le_trans hεd hx
  rw [coreForce, ite_eq_right hx0, ite_eq_left hε, CoulombCutoff.coulombKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have e : 1 * (‖x‖^3)⁻¹ * ‖x‖ = (‖x‖^2)⁻¹ := by
    field_simp
  rw [e]
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- `charge N · (c·D)⁻² = D / c²` with `D = spacingD N` (`charge = D³`). -/
theorem lw_charge_over_d2 (N : ℕ) (hN : 0 < (N:ℝ)) (c : ℝ) (hc : c ≠ 0) :
    charge N * ((c * spacingD N)^2)⁻¹ = spacingD N / c^2 := by
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have h3 : charge N = spacingD N ^ 3 := by
    unfold charge spacingD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    rw [show ((-1/3:ℝ) * ((3:ℕ):ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  rw [h3]
  field_simp

/-- (LW2-7) Far pairs: on a step of block-time length `ℓ = ab.2 - ab.1`, with `|𝓛| ≤ Csize p` and `|B u| ≤ k` (so `|𝓛 ∪ B| ≤ Csize p + k ≤ (Csize/Cstar + 1) k`):
`∫_{step} farSlice ≤ C k² D ℓ` (`farSlice ≤ |S|² · q d⁻² · Cs`; `q d⁻² = D/c₀²` since `q = N^{-1}`, `D² = N^{-2/3}`; `F = q‖coreForce‖ = q ‖x‖⁻² ≤ q d⁻²` for `‖x‖ ≥ d ≥ core` by the outer formula of `coreForce` (`coulombKernel 1 x = x/‖x‖³`); `‖Δscore‖ ≤ Cs`).  [~45 lines]
Edge: `ℓ = 0`; `Csize p < 1` is impossible only if `k ≥ 1`: use `k ≥ Cstar p`, `p ≥ 1`. -/
theorem far_bound (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (ht : tuning.Valid) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hsize : 0 < Csize) (hCs : 0 < Cstar) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)),
      LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es → ∀ ab ∈ β,
        ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), farSlice b es ab u ≤ C*(blockBudget b:ℝ)^2*spacingD N*(ab.2-ab.1) := by
  obtain ⟨C_sd, hC_sd, hsd0⟩ := score_difference_bound T pad Cdata cdata
  obtain ⟨N₁, hN₁⟩ := core_le_step_eventually δ tuning.c₀ hδ hδ' ht.1
  have hK : 0 < Csize/Cstar + 1 := by
    have := div_pos hsize hCs
    linarith
  refine ⟨(Csize/Cstar+1)^2 * C_sd / tuning.c₀^2, div_pos (mul_pos (pow_pos hK 2) hC_sd) (pow_pos ht.1 2),
    N₁ + 2, fun N hN f β b es h ab hab => ?_⟩
  obtain ⟨hsteps, -, -⟩ := steps_facts δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es h
  obtain ⟨ha_le, hl_le, ha0, hv1⟩ := hsteps ab hab
  obtain ⟨hbδ, hbσ, hbf, hbt, -, hbCs, -⟩ := h.fields
  have hN2 : 2 ≤ N := by omega
  have hN1 : N₁ ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hfD : RepulsiveData T pad Cdata cdata b.f := by rw [hbf]; exact h.data
  have hσb : 0 < b.σ := by rw [hbσ]; exact hσ
  have hσb' : b.σ < 1 := by rw [hbσ]; linarith
  have hsd : ∀ t ∈ paddedWindow T pad, ∀ z z' : Phase, ‖score b.f t z - score b.f t z'‖ ≤ C_sd :=
    fun t ht' z z' => (hsd0 b.f hfD t ht' z z').trans (mul_le_of_le_one_right hC_sd.le (min_le_left _ _))
  have hc0 : 0 < tuning.c₀ := ht.1
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hdEq : stepSide b.tuning N = tuning.c₀ * spacingD N := by unfold stepSide; rw [hbt]
  have hdpos : 0 < stepSide b.tuning N := by rw [hdEq]; exact mul_pos hc0 hD
  have hεd : coreRadius b.δ N ≤ stepSide b.tuning N := by
    rw [hdEq, hbδ]
    exact hN₁ N hN1
  have hεpos : 0 < coreRadius b.δ N := coreRadius_pos (by omega) b.δ
  have hwin : ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀), b.t₀ + u ∈ paddedWindow T pad := by
    intro u hu
    have h0 : 0 ≤ u := le_trans ha0 hu.1
    have h1 : u ≤ b.len := le_trans hu.2 hv1
    have ht0 : 0 ≤ b.t₀ := h.time.1.1
    have hT : b.t₀ + b.len ≤ T := h.time.2.1
    unfold paddedWindow
    rw [Set.mem_Ioo]
    constructor <;> linarith [hfD.pad_pos]
  -- per-term bound
  have hM1nn : 0 ≤ spacingD N / tuning.c₀^2 * C_sd := mul_nonneg (div_nonneg hD.le (sq_nonneg _)) hC_sd.le
  have hterm : ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀), ∀ i j : Fin N,
      0 ≤ (if stepSide b.tuning N ≤ pairDist (blockPath b u) i j then
        physicalPairForce b.δ b.σ (blockPath b u) i j *
          ‖score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)‖ else 0) ∧
      (if stepSide b.tuning N ≤ pairDist (blockPath b u) i j then
        physicalPairForce b.δ b.σ (blockPath b u) i j *
          ‖score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)‖ else 0) ≤
        spacingD N / tuning.c₀^2 * C_sd := by
    intro u hu i j
    split_ifs with hd
    · refine ⟨mul_nonneg (physicalPairForce_nonneg _ _ _ _ _) (norm_nonneg _), ?_⟩
      have hF : physicalPairForce b.δ b.σ (blockPath b u) i j ≤ charge N * (stepSide b.tuning N^2)⁻¹ := by
        unfold physicalPairForce
        exact mul_le_mul_of_nonneg_left (lw_force_outer hdpos hεd _ hd) (by unfold charge; positivity)
      have hΔ := hsd (b.t₀+u) (hwin u hu) (blockPath b u i) (blockPath b u j)
      have hid : charge N * (stepSide b.tuning N^2)⁻¹ = spacingD N / tuning.c₀^2 := by
        rw [hdEq]
        exact lw_charge_over_d2 N hNpos tuning.c₀ hc0.ne'
      calc physicalPairForce b.δ b.σ (blockPath b u) i j *
            ‖score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)‖
          ≤ (charge N * (stepSide b.tuning N^2)⁻¹) * C_sd :=
            mul_le_mul hF hΔ (norm_nonneg _) (mul_nonneg (by unfold charge; positivity) (by positivity))
        _ = spacingD N / tuning.c₀^2 * C_sd := by rw [hid]
    · exact ⟨le_rfl, hM1nn⟩
  -- cardinalities
  have hk : Cstar * likelihoodScale δ N ≤ (blockBudget b : ℝ) := by
    have := Nat.le_ceil (b.Cstar * likelihoodScale b.δ N)
    unfold blockBudget
    rw [hbCs, hbδ] at this ⊢
    exact this
  have hcardL : ((stepL b ab).card : ℝ) ≤ Csize * likelihoodScale δ N := by
    have := h.size ab hab
    unfold stepL
    rw [hbt, hbδ, hbσ]
    exact this
  have hcardB : ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀), ((blockActive b es u).card : ℝ) ≤ blockBudget b := by
    intro u hu
    exact_mod_cast h.cap u ⟨le_trans ha0 hu.1, le_trans hu.2 hv1⟩
  have hcardS : ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀),
      ((stepL b ab ∪ blockActive b es u).card : ℝ) ≤ (Csize/Cstar + 1) * (blockBudget b : ℝ) := by
    intro u hu
    have hu1 : ((stepL b ab ∪ blockActive b es u).card : ℝ) ≤
        ((stepL b ab).card : ℝ) + ((blockActive b es u).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have h1 : Csize * likelihoodScale δ N ≤ (Csize/Cstar) * (blockBudget b : ℝ) := by
      have e : Csize * likelihoodScale δ N = (Csize/Cstar) * (Cstar * likelihoodScale δ N) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hk (div_nonneg hsize.le hCs.le)
    have e2 : (Csize/Cstar + 1) * (blockBudget b : ℝ) = (Csize/Cstar) * (blockBudget b : ℝ) + (blockBudget b : ℝ) := by
      ring
    have := hcardB u hu
    rw [e2]
    linarith
  -- pointwise bound on the far slice
  have hpt : ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀), farSlice b es ab u ≤
      (Csize/Cstar+1) * (blockBudget b : ℝ) * ((Csize/Cstar+1) * (blockBudget b : ℝ) *
        (spacingD N / tuning.c₀^2 * C_sd)) := by
    intro u hu
    unfold farSlice
    have hSc := hcardS u hu
    have hSnn : (0:ℝ) ≤ ((stepL b ab ∪ blockActive b es u).card : ℝ) := Nat.cast_nonneg _
    have hinner : ∀ i : Fin N, ∑ j ∈ (stepL b ab ∪ blockActive b es u).filter (fun j => i < j),
        (if stepSide b.tuning N ≤ pairDist (blockPath b u) i j then
          physicalPairForce b.δ b.σ (blockPath b u) i j *
            ‖score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)‖ else 0)
        ≤ ((stepL b ab ∪ blockActive b es u).card : ℝ) * (spacingD N / tuning.c₀^2 * C_sd) := by
      intro i
      calc _ ≤ ∑ j ∈ (stepL b ab ∪ blockActive b es u).filter (fun j => i < j),
            (spacingD N / tuning.c₀^2 * C_sd) := Finset.sum_le_sum (fun j _ => (hterm u hu i j).2)
        _ = (((stepL b ab ∪ blockActive b es u).filter (fun j => i < j)).card : ℝ) *
            (spacingD N / tuning.c₀^2 * C_sd) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((stepL b ab ∪ blockActive b es u).card : ℝ) * (spacingD N / tuning.c₀^2 * C_sd) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hM1nn
    calc _ ≤ ∑ i ∈ stepL b ab ∪ blockActive b es u,
          (((stepL b ab ∪ blockActive b es u).card : ℝ) * (spacingD N / tuning.c₀^2 * C_sd)) :=
          Finset.sum_le_sum (fun i _ => hinner i)
      _ = ((stepL b ab ∪ blockActive b es u).card : ℝ) *
          (((stepL b ab ∪ blockActive b es u).card : ℝ) * (spacingD N / tuning.c₀^2 * C_sd)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Csize/Cstar+1) * (blockBudget b : ℝ) * ((Csize/Cstar+1) * (blockBudget b : ℝ) *
          (spacingD N / tuning.c₀^2 * C_sd)) := by
          apply mul_le_mul hSc _ (mul_nonneg hSnn hM1nn) (by positivity)
          exact mul_le_mul_of_nonneg_right hSc hM1nn
  have hnonneg_far : ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀), 0 ≤ farSlice b es ab u := by
    intro u hu
    unfold farSlice
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => (hterm u hu i j).1))
  have hintb := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun u => farSlice b es ab u)
    (s := Icc (ab.1-b.t₀) (ab.2-b.t₀)) (C := (Csize/Cstar+1) * (blockBudget b : ℝ) *
        ((Csize/Cstar+1) * (blockBudget b : ℝ) * (spacingD N / tuning.c₀^2 * C_sd)))
    measure_Icc_lt_top (fun u hu => by
      rw [Real.norm_of_nonneg (hnonneg_far u hu)]
      exact hpt u hu)
  rw [Real.volume_real_Icc_of_le (by linarith)] at hintb
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  refine hintb.trans (le_of_eq ?_)
  ring

end RepulsiveChaos.BlockTestSplit
