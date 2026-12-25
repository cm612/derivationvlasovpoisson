module

public import ChaosF.Section3.Proofs.WbDefs
public import ChaosF.Section3.Proofs.MxSymb

/-! # Part F, Section 3: the two windows of the transported bumps (FILE WbWin, prefix `wb_`)

The self-majorant `wb_beta a = mx_be (a, 0)` has iterated derivatives bounded by a multiple of
itself (`mx_be_iter`), since the first factor of `inl` has norm one.  A smooth function with
compact support has bounded derivatives, which are controlled by `wb_beta` on the support, and
vanish outside it. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Filter Topology
open ChaosF ChaosF.Work
open Classical

theorem wb_beta_eq_mx (a : Pos) : wb_beta a = mx_be (a, 0) := by
  unfold wb_beta mx_be
  simp

theorem wb_beta_comp : wb_beta = mx_be ∘ (ContinuousLinearMap.inl ℝ Pos Pos) := by
  funext a
  simp [wb_beta_eq_mx]

theorem wb_beta_contDiff : ContDiff ℝ (⊤ : ℕ∞) wb_beta := by
  rw [wb_beta_comp]
  exact mx_be_contDiff.comp (ContinuousLinearMap.inl ℝ Pos Pos).contDiff

theorem wb_beta_iter : ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, j ≤ 3 → ∀ a : Pos, ‖iteratedFDeriv ℝ j wb_beta a‖ ≤ K * wb_beta a := by
  obtain ⟨C, hC⟩ := mx_be_iter
  refine ⟨max C 0, le_max_right _ _, fun j hj a => ?_⟩
  have hL : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_inl]
  rw [wb_beta_comp, ContinuousLinearMap.iteratedFDeriv_comp_right _ mx_be_contDiff _ (by exact_mod_cast le_top)]
  have hprod : ∏ _i : Fin j, ‖(fun _ : Fin j => (ContinuousLinearMap.inl ℝ Pos Pos)) _i‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc ‖(iteratedFDeriv ℝ j mx_be ((ContinuousLinearMap.inl ℝ Pos Pos) a)).compContinuousLinearMap
        (fun _ : Fin j => (ContinuousLinearMap.inl ℝ Pos Pos))‖
      ≤ ‖iteratedFDeriv ℝ j mx_be ((ContinuousLinearMap.inl ℝ Pos Pos) a)‖ *
          ∏ _i : Fin j, ‖(fun _ : Fin j => (ContinuousLinearMap.inl ℝ Pos Pos)) _i‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j mx_be ((ContinuousLinearMap.inl ℝ Pos Pos) a)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j mx_be (a, 0)‖ := by simp
    _ ≤ C * mx_be (a, 0) := hC (a, 0) j (by omega)
    _ ≤ max C 0 * mx_be (a, 0) := mul_le_mul_of_nonneg_right (le_max_left _ _) (mx_be_pos _).le
    _ = max C 0 * (mx_be ∘ ⇑(ContinuousLinearMap.inl ℝ Pos Pos)) a := by simp [Function.comp]

/-- Bounded derivatives of a smooth function vanishing for `‖x‖ ≥ 10`, with `wb_beta` on the ball. -/
theorem wb_psi_bound (ψ : Pos → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (h10 : ∀ x, 10 ≤ ‖x‖ → ψ x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, j ≤ 3 → ∀ a : Pos, ‖iteratedFDeriv ℝ j ψ a‖ ≤ K * wb_beta a := by
  have hsupp : tsupport ψ ⊆ Metric.closedBall (0 : Pos) 10 := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hc
    exact (Function.mem_support.1 hx) (h10 x (not_le.mp hc).le)
  have hcs : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Pos) 10) (fun x hx => by
      apply h10 x
      rw [mem_closedBall_zero_iff] at hx
      exact (not_le.mp hx).le)
  have hzero : ∀ j : ℕ, ∀ a : Pos, a ∉ Metric.closedBall (0 : Pos) 10 → iteratedFDeriv ℝ j ψ a = 0 := by
    intro j a ha
    by_contra hne
    exact ha (hsupp (support_iteratedFDeriv_subset j (Function.mem_support.2 hne)))
  have hbd : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ a, ‖iteratedFDeriv ℝ j ψ a‖ ≤ M := by
    intro j
    have hc : Continuous (iteratedFDeriv ℝ j ψ) := hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support (hcs.iteratedFDeriv j)
    exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩
  choose Mf hMf0 hMf using hbd
  set e0 : ℝ := Real.exp (-Real.sqrt 101) with he0
  have he0pos : 0 < e0 := Real.exp_pos _
  refine ⟨(∑ j ∈ Finset.range 4, Mf j) / e0, div_nonneg (Finset.sum_nonneg fun j _ => hMf0 j) he0pos.le,
    fun j hj a => ?_⟩
  have hK : (∑ j ∈ Finset.range 4, Mf j) / e0 * e0 = ∑ j ∈ Finset.range 4, Mf j := div_mul_cancel₀ _ he0pos.ne'
  have hMj : Mf j ≤ ∑ j ∈ Finset.range 4, Mf j :=
    Finset.single_le_sum (f := Mf) (fun j _ => hMf0 j) (Finset.mem_range.2 (by omega))
  by_cases ha : ‖a‖ ≤ 10
  · have hbeta : e0 ≤ wb_beta a := by
      unfold wb_beta
      apply Real.exp_le_exp.2
      have : Real.sqrt (1 + ‖a‖ ^ 2) ≤ Real.sqrt 101 :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg a])
      linarith
    have hKnn : 0 ≤ (∑ j ∈ Finset.range 4, Mf j) / e0 := div_nonneg (Finset.sum_nonneg fun j _ => hMf0 j) he0pos.le
    calc ‖iteratedFDeriv ℝ j ψ a‖ ≤ Mf j := hMf j a
      _ ≤ ∑ j ∈ Finset.range 4, Mf j := hMj
      _ = (∑ j ∈ Finset.range 4, Mf j) / e0 * e0 := hK.symm
      _ ≤ (∑ j ∈ Finset.range 4, Mf j) / e0 * wb_beta a := mul_le_mul_of_nonneg_left hbeta hKnn
  · have ha' : a ∉ Metric.closedBall (0 : Pos) 10 := by
      rw [mem_closedBall_zero_iff]
      exact ha
    rw [hzero j a ha', norm_zero]
    exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun j _ => hMf0 j) he0pos.le)
      (wb_beta_eq_mx a ▸ (mx_be_pos _).le)

theorem wb_win : wb_winStmt := by
  refine ⟨?_, ?_⟩
  · obtain ⟨K, hK0, hK⟩ := wb_beta_iter
    exact ⟨K, hK0, ⟨wb_beta_contDiff, hK⟩⟩
  · intro ψ hψ _ h10 _
    obtain ⟨K, hK0, hK⟩ := wb_psi_bound ψ hψ h10
    exact ⟨K, hK0, ⟨hψ, hK⟩⟩

end ChaosF.Proofs
