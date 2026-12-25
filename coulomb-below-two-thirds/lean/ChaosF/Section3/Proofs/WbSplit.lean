module

public import ChaosF.Section3.Proofs.WbDefs

/-! # Part F, Section 3: the price of the pairs on the growing set (FILE WbSplit, prefix `wb_`)

`wb_price`: the pairs of the growing set are paid by the fixed-set price `sel:price`
(`FixedBounds.price` on `[0, tf]`), since the growing set is contained in `A` and all terms are
nonnegative; integrability follows from the continuity of the positions on `[0, tf]`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Filter Topology
open ChaosF ChaosF.Work
open Classical

theorem wb_price : wb_priceStmt := by
  intro N ζ P Δ C₀ D A entry γ tf Λ hd hΛ hfb
  have hpos : 0 < P.ε := hd.pos.2.1
  have hT0 : 0 ≤ tf := hd.horizon.1
  have hk : 0 ≤ P.k ^ 2 := sq_nonneg _
  have hGnn : ∀ u i l, 0 ≤ s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) := by
    intro u i l
    apply mul_nonneg (sq_nonneg _)
    unfold Sparse.mu
    apply inv_nonneg.mpr
    have := div_nonneg (norm_nonneg ((γ u i).1 - (γ u l).1)) hpos.le
    linarith
  have hx : ∀ i, ContinuousOn (fun u => (γ u i).1) (uIcc 0 tf) := by
    intro i
    rw [uIcc_of_le hT0]
    intro u hu
    exact (hd.system.position i (mem_univ i) u hu).continuousWithinAt
  have hcG : ∀ i l, ContinuousOn (fun u => s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) (uIcc 0 tf) := by
    intro i l
    unfold Sparse.mu
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (continuousOn_const.add (((hx i).sub (hx l)).norm.div_const P.ε))
    intro u _
    have := div_nonneg (norm_nonneg ((γ u i).1 - (γ u l).1)) hpos.le
    show (1 : ℝ) + ‖(γ u i).1 - (γ u l).1‖ / P.ε ≠ 0
    exact ne_of_gt (by linarith)
  have hGA_int : IntervalIntegrable (fun u => ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l),
      s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) volume 0 tf := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro l _
    exact hcG i l
  have hsplit : ∀ u, ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
      s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) =
      ∑ i ∈ A, ∑ l ∈ A, (if (i < l ∧ entry i ≤ u ∧ entry l ≤ u) then
        s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) else 0) := by
    intro u
    unfold Sparse.members
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : entry i ≤ u
    · simp only [hi, ite_true]
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : i < l <;> by_cases hl : entry l ≤ u <;> simp [h, hl, hi]
    · simp [hi]
  have hmeasT : ∀ i l, AEStronglyMeasurable (fun u => if (i < l ∧ entry i ≤ u ∧ entry l ≤ u) then
      s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) else 0) (volume.restrict (uIoc 0 tf)) := by
    intro i l
    have hS : MeasurableSet {u : ℝ | i < l ∧ entry i ≤ u ∧ entry l ≤ u} := by
      rw [Set.setOf_and, Set.setOf_and]
      exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_const measurable_id))
    have hf := (hcG i l).aestronglyMeasurable (μ := volume) measurableSet_uIcc
    have hind := hf.indicator hS
    have heq : (fun u => if (i < l ∧ entry i ≤ u ∧ entry l ≤ u) then
        s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) else 0) =
        {u : ℝ | i < l ∧ entry i ≤ u ∧ entry l ≤ u}.indicator
          (fun u => s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) := by
      funext u
      by_cases h : (i < l ∧ entry i ≤ u ∧ entry l ≤ u) <;> simp [Set.indicator, h]
    rw [heq]
    exact hind.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
  have hMle : ∀ u, ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
      s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) ≤
      ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l), s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) := by
    intro u
    calc _ ≤ ∑ i ∈ Sparse.members A entry u, ∑ l ∈ A.filter (fun l => i < l),
          s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            rw [Finset.mem_filter] at hl ⊢
            exact ⟨(Finset.mem_filter.mp hl.1).1, hl.2⟩
          · intro l _ _
            exact hGnn u i l
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (show Sparse.members A entry u ⊆ A from Finset.filter_subset _ _)
          intro i _ _
          exact Finset.sum_nonneg fun l _ => hGnn u i l
  have hM_int : IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
        s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) volume 0 tf := by
    refine hGA_int.mono_fun' ?_ ?_
    · exact ((Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _
        (fun l _ => hmeasT i l)).congr (ae_of_all _ (fun u => (hsplit u).symm)))
    · refine ae_restrict_of_forall_mem measurableSet_uIoc (fun u _ => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hGnn u i l)]
      exact hMle u
  have hpair : Work.pairs (Sparse.members A entry) tf
      (fun u i l => s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) ≤
      ∫ u in (0 : ℝ)..tf, ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l),
        s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) := by
    unfold Work.pairs
    exact intervalIntegral.integral_mono_on hT0 hM_int hGA_int (fun u _ => hMle u)
  have hprice := hfb.price 0 ⟨le_rfl, hT0⟩ tf ⟨hT0, le_rfl⟩
  refine ⟨hM_int, ?_⟩
  calc _ ≤ _ := hpair
    _ ≤ Λ * P.k ^ 2 * min (s P N ^ 2 * (tf - 0)) (Real.sqrt (charge N * P.U * (tf - 0))) := hprice
    _ ≤ Λ * P.k ^ 2 * (s P N ^ 2 * (tf - 0)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hΛ hk)
    _ = Λ * P.k ^ 2 * s P N ^ 2 * tf := by ring

end ChaosF.Proofs


