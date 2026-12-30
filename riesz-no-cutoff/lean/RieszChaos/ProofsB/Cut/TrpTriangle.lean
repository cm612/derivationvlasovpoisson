module

public import RieszChaos.ProofsB.Cut.TrpSymm
public import RieszChaos.ProofsB.Cut.TrpIncidentLabels
public import RieszChaos.ProofsB.Cut.TrpIncidentTime
public import RieszChaos.ProofsB.Sign.SignSwitchGeom

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

theorem cut_triple_switch_le_one (r : ScalesRow) (N : ℕ) (z w : Phase) :
    0 ≤ switchS r N z w ∧ switchS r N z w ≤ 1 := by
  unfold switchS
  split_ifs <;> norm_num

/-- The second switch factor can be dropped pointwise since it is bounded by one. -/
theorem cut_triple_drop_switch (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (a b : CutTripleIndex N) (Θ : Phase → Phase → ℝ) (u v : ℝ)
    (hΘ : ∀ z w, |Θ z w| ≤ switchS D.row N z w)
    (hi : Integrable (fun Z => |cut_raw D n N s a.i a.j u Z| * |cut_raw D n N s b.i b.j v Z|)
      (productLaw (D.F N) s N)) :
    |∫ Z, cut_triple_value D n N s Θ a u Z * cut_triple_value D n N s Θ b v Z
      ∂productLaw (D.F N) s N| ≤
    ∫ Z, |cut_raw D n N s a.i a.j u Z| * |cut_raw D n N s b.i b.j v Z| *
      switchS D.row N (Z a.i) (Z a.k) ∂productLaw (D.F N) s N := by
  let μ := productLaw (D.F N) s N
  let B := fun Z => |cut_raw D n N s a.i a.j u Z| * |cut_raw D n N s b.i b.j v Z|
  let S := fun (Z : Config N) => switchS D.row N (Z a.i) (Z a.k)
  have hm : Measurable S := by
    have hm : Measurable (fun Z : Config N => (Z a.i, Z a.k)) :=
      (measurable_pi_apply a.i).prodMk (measurable_pi_apply a.k)
    simpa only [S, Function.comp_def] using (measurable_switchS D.row hN).comp hm
  have hB Z : 0 ≤ B Z := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hS (Z : Config N) := cut_triple_switch_le_one D.row N (Z a.i) (Z a.k)
  have hy : Integrable (fun Z => B Z * S Z) μ := by
    refine hi.mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hB Z) (hS Z).1)]
    exact mul_le_of_le_one_right (hB Z) (hS Z).2
  refine (abs_integral_le_integral_abs (f := fun Z =>
    cut_triple_value D n N s Θ a u Z * cut_triple_value D n N s Θ b v Z)).trans ?_
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hy
  filter_upwards with Z
  simp only [cut_triple_value, abs_mul]
  calc
    _ = B Z * (|Θ (Z a.i) (Z a.k)| * |Θ (Z b.i) (Z b.k)|) := by unfold B; ring
    _ ≤ B Z * S Z := by
      apply mul_le_mul_of_nonneg_left _ (hB Z)
      exact (mul_le_of_le_one_right (abs_nonneg _) ((hΘ _ _).trans
        (cut_triple_switch_le_one D.row N _ _).2)).trans (hΘ _ _)

/-- At three labels and distinct predictions either the retained switch closes
the triangle or it repeats the second predicted edge. Both cases are E2. -/
theorem cut_triple_triangle_fixed (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (a b : CutTripleIndex N) (hc : cut_six_count (a,b) = 3)
    (hneq : ¬cut_triple_same_prediction a b)
    (Θ : Phase → Phase → ℝ) (hΘ : ∀ z w, |Θ z w| ≤ switchS D.row N z w)
    (u v : ℝ)
    (hi : Integrable (fun Z => |cut_raw D n N s a.i a.j u Z| * |cut_raw D n N s b.i b.j v Z|)
      (productLaw (D.F N) s N)) {B : ℝ}
    (H : ∀ i j k : Fin N, i ≠ j → k ∈ predictionIndexSet i j →
      ∀ t t' : ℝ, (t = u ∧ t' = v) ∨ (t = v ∧ t' = u) →
      let L := fun l τ Z => |cut_raw D n N s i l τ Z|
      let V := fun x y (Z : Config N) => switchS D.row N (Z x) (Z y)
      let μ := productLaw (D.F N) s N
      (∫ Z, L j t Z * L k t' Z * V j k Z ∂μ) ≤ B ∧
      (∫ Z, L j t Z * L k t' Z * V i j Z ∂μ) ≤ B) :
    |∫ Z, cut_triple_value D n N s Θ a u Z * cut_triple_value D n N s Θ b v Z
      ∂productLaw (D.F N) s N| ≤ B := by
  refine (cut_triple_drop_switch D n N hN s a b Θ u v hΘ hi).trans ?_
  obtain ⟨hi',hj'⟩ := mem_predictionIndexSet.mp a.hk
  have hkj : a.j ∈ predictionIndexSet a.i a.k := mem_predictionIndexSet.mpr ⟨a.hij.symm,hj'.symm⟩
  have hjk : a.k ∈ predictionIndexSet a.j a.i := mem_predictionIndexSet.mpr ⟨hj',hi'⟩
  have hrep := (H a.i a.k a.j hi'.symm hkj v u (Or.inr ⟨rfl,rfl⟩)).2
  have htri := (H a.j a.i a.k a.hij.symm hjk u v (Or.inl ⟨rfl,rfl⟩)).1
  rcases cut_triple_three_distinct_predictions a b hc hneq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simpa only [h₁,h₂,mul_comm |cut_raw D n N s a.i a.k v _|] using hrep
  · simp only [h₁,h₂,cut_triple_raw_symm D n N s a.k a.i]
    simpa only [mul_comm |cut_raw D n N s a.i a.k v _|] using hrep
  · simpa only [h₁,h₂,cut_triple_raw_symm D n N s a.j a.i] using htri
  · simp only [h₁,h₂,cut_triple_raw_symm D n N s a.k a.j]
    simpa only [cut_triple_raw_symm D n N s a.j a.i] using htri

end RieszChaos.ProofsB
