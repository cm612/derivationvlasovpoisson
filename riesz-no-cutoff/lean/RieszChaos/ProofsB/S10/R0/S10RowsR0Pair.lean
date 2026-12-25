module

public import RieszChaos.ProofsB.S10.R0.S10RowsR0Conv

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-! ## Named phase-pair wrappers (avoid unfolding in measurability) -/

noncomputable def predictionJKernelPair (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) : Phase × Phase → ℝ :=
  fun q => predictionJKernel row N lval Φ s q.1 q.2

noncomputable def predictionQSubKernelPair (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (lval : ℝ) : Phase × Phase → ℝ :=
  fun q =>
    ‖rieszKernel α (position q.1 - position q.2) -
      predictionQ α χ row N lval
        (position q.1 - position q.2) (velocity q.1 - velocity q.2)‖

@[simp] lemma predictionJKernelPair_apply (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z w : Phase) :
    predictionJKernelPair row N lval Φ s (z, w) =
      predictionJKernel row N lval Φ s z w := rfl

@[simp] lemma predictionQSubKernelPair_apply (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (lval : ℝ) (z w : Phase) :
    predictionQSubKernelPair α χ row N lval (z, w) =
      ‖rieszKernel α (position z - position w) -
        predictionQ α χ row N lval
          (position z - position w) (velocity z - velocity w)‖ := rfl

lemma measurable_predictionJKernelPair {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (row : ScalesRow) (N : ℕ)
    {lval : ℝ} (hN : 1 ≤ N) (hl : 0 < lval) :
    Measurable (predictionJKernelPair row N lval flow.Φ s) := by
  change Measurable (fun q : Phase × Phase =>
    predictionJKernel row N lval flow.Φ s q.1 q.2)
  exact measurable_predictionJKernel_phasepair (flow := flow) (s := s)
    (row := row) (N := N) hN hl

lemma measurable_predictionQSubKernelPair {α : ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (lval : ℝ) :
    Measurable (predictionQSubKernelPair α χ row N lval) := by
  change Measurable (fun q : Phase × Phase =>
    ‖rieszKernel α (position q.1 - position q.2) -
      predictionQ α χ row N lval
        (position q.1 - position q.2) (velocity q.1 - velocity q.2)‖)
  exact measurable_predictionQ_sub_kernel_phasepair (α := α) hχ row N lval

noncomputable def rieszKernelPair (α : ℝ) : Phase × Phase → ℝ :=
  fun q => ‖rieszKernel α (position q.1 - position q.2)‖

@[simp] lemma rieszKernelPair_apply (α : ℝ) (z w : Phase) :
    rieszKernelPair α (z, w) = ‖rieszKernel α (position z - position w)‖ := rfl

lemma measurable_rieszKernelPair (α : ℝ) : Measurable (rieszKernelPair α) := by
  have hcont : Continuous (fun q : Phase × Phase => position q.1 - position q.2) :=
    continuous_position_prod
  have h := (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp hcont.measurable
  exact h.norm

/-- Uniform pointwise bound `‖Q_l(Y,W)‖ ≤ C |Y|^{-α}` with `C` independent of
`N` and `lval` (from the integrated S2 uniform bracket bound). -/
lemma predictionQ_norm_le_uniform {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
        (hlh : lval ≤ signH row N) (Y W : Pos),
        ‖predictionQ α χ row N lval Y W‖ ≤ C * ‖Y‖ ^ (-α) := by
  obtain ⟨Cb, hCb0, hCb⟩ := s2_predictionQ_bracket_uniform hα hχ row hd
  refine ⟨Cb, hCb0, ?_⟩
  intro N hN lval hl hlh Y W
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  by_cases hYB : ‖Y‖ ≤ predictionRadius row N lval W
  · rw [predictionQ_eq_zero_of_norm_le hχ row hN hl Y W hYB, norm_zero]
    exact mul_nonneg hCb0 (Real.rpow_nonneg (norm_nonneg Y) _)
  · have hBY : predictionRadius row N lval W ≤ ‖Y‖ := le_of_lt (lt_of_not_ge hYB)
    have hYpos : 0 < ‖Y‖ := lt_of_lt_of_le hBpos hBY
    have hpow : (predictionRadius row N lval W + ‖Y‖) ^ (-α) ≤ ‖Y‖ ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hYpos (by linarith) (by linarith [hα.pos])
    calc ‖predictionQ α χ row N lval Y W‖
        ≤ Cb * (predictionRadius row N lval W + ‖Y‖) ^ (-α) :=
          hCb hN hl hlh Y W
      _ ≤ Cb * ‖Y‖ ^ (-α) := mul_le_mul_of_nonneg_left hpow hCb0

/-- Uniform pointwise domination `|Q_l - K| ≤ CD |K|` with `CD` independent of
`N` and `lval`. -/
lemma predictionQ_sub_rieszKernel_le_uniform {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
        (hlh : lval ≤ signH row N) (Y W : Pos),
        ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖ ≤
          C * ‖rieszKernel α Y‖ := by
  obtain ⟨C, hC0, hC⟩ := predictionQ_norm_le_uniform hα hχ row hd
  refine ⟨C + 1, by linarith, ?_⟩
  intro N hN lval hl hlh Y W
  have htri : ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖ ≤
      ‖predictionQ α χ row N lval Y W‖ + ‖rieszKernel α Y‖ := norm_sub_le _ _
  rw [norm_rieszKernel_eq_rpow hα Y] at htri ⊢
  calc ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖
      ≤ C * ‖Y‖ ^ (-α) + ‖Y‖ ^ (-α) := htri.trans (add_le_add (hC hN hl hlh Y W) le_rfl)
    _ = (C + 1) * ‖Y‖ ^ (-α) := by ring

lemma predictionJKernel_eq_N_mul_JAt (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z w : Phase) (hN : 1 ≤ N) :
    predictionJKernel row N lval Φ s z w =
      (N : ℝ) * RieszChaos.predictionJAt 1 row N lval Φ s z w := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  unfold RieszChaos.predictionJAt
  rw [predictionJKernel_eq_s9]
  field_simp [hNne]

lemma predictionJKernel_symm (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z w : Phase) (hN : 1 ≤ N) :
    predictionJKernel row N lval Φ s z w =
      predictionJKernel row N lval Φ s w z := by
  rw [predictionJKernel_eq_N_mul_JAt row N lval Φ s z w hN,
    predictionJKernel_eq_N_mul_JAt row N lval Φ s w z hN]
  rw [RieszChaos.predictionJAt_symm 1 row N lval Φ s z w]

lemma predictionJKernelPair_symm (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z w : Phase) (hN : 1 ≤ N) :
    predictionJKernelPair row N lval Φ s (z, w) =
      predictionJKernelPair row N lval Φ s (w, z) := by
  simp only [predictionJKernelPair_apply]
  exact predictionJKernel_symm row N lval Φ s z w hN

end RieszChaos.ProofsB.S10
