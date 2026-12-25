module

public import ChaosF.Section2.Proofs.ImpInst

/-! # Concentration after discarding large individual impulses -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

noncomputable def out_imp_trim (X : Phase → Phase → Pos) (b : ℝ) (z w : Phase) : Pos :=
  if b < ‖X z w‖ then 0 else X z w

theorem out_imp_concentrate (μ : Measure Phase) [IsProbabilityMeasure μ]
    (X : Phase → Phase → Pos) (hm : Measurable (fun p : Phase × Phase => X p.1 p.2))
    {M b V : ℝ} (hM : ∀ z w, ‖X z w‖ ≤ M) (hb : 0 < b) (hV : 0 < V)
    (hsecond : ∀ z, ∫ w, ‖X z w‖ ^ 2 ∂μ ≤ V)
    {N : ℕ} (hN : 2 ≤ N) {Q : ℝ} (hQ : 0 < Q) (hlog : Real.log (6 * (N : ℝ)) ≤ Q) :
    ∃ G : Set (Config N), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(2 * Q))) ∧
      ∀ Z ∈ G, ∀ i, ‖∑ k ∈ Finset.univ.erase i, ii_Y μ X (Z i) (Z k)‖ ≤
        5 * (Real.sqrt (N * (4*V) * Q) + (b+b) * Q) + N * (V/b) +
          ∑ k ∈ (Finset.univ.erase i).filter (fun k => b < ‖X (Z i) (Z k)‖), ‖X (Z i) (Z k)‖ := by
  let Y := out_imp_trim X b
  have hym : Measurable (fun p : Phase × Phase => Y p.1 p.2) :=
    Measurable.ite (measurableSet_lt measurable_const hm.norm) measurable_const hm
  have hy (z w : Phase) : ‖Y z w‖ ≤ b ∧ ‖Y z w‖ ≤ ‖X z w‖ := by
    unfold Y out_imp_trim
    split
    · rw [norm_zero]
      exact ⟨hb.le,norm_nonneg _⟩
    · exact ⟨le_of_not_gt (by assumption),le_rfl⟩
  have hyb (z w : Phase) := (hy z w).1
  have hi (z : Phase) : Integrable (fun w => ‖X z w‖ ^ 2) μ :=
    xm_int_of_bdd (C:=M^2) ((hm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2)
      (fun w => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hM z w) _)
  have hyv (z : Phase) : ∫ w, ‖Y z w‖ ^ 2 ∂μ ≤ V :=
    (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi z)
      (ae_of_all _ fun w => pow_le_pow_left₀ (norm_nonneg _) (hy z w).2 2)).trans (hsecond z)
  obtain ⟨G,hG,hbad,hgood⟩ := ia_row_all μ (ii_Y_meas hym) (ii_Y_norm_le hyb) (by positivity)
    (ii_Y_mean_zero hyb hym) (by positivity : 0<4*V) (ii_Y_row_L2 hyb hym hyv) hN hQ hlog Finset.univ
  have hbias (z : Phase) : ‖ii_mean μ X z - ii_mean μ Y z‖ ≤ V/b := by
    unfold ii_mean
    rw [← integral_sub (ia_int_Y μ hm hM z) (ia_int_Y μ hym hyb z)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hr := (hi z).div_const b
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hr
      (ae_of_all _ fun w => ?_)).trans ?_
    · change ‖X z w - Y z w‖ ≤ ‖X z w‖^2/b
      unfold Y out_imp_trim
      split
      · rw [sub_zero,le_div_iff₀ hb,sq]
        exact mul_le_mul_of_nonneg_left (by exact le_of_lt (by assumption)) (norm_nonneg _)
      · rw [sub_self,norm_zero]; positivity
    · rw [integral_div]
      exact div_le_div_of_nonneg_right (hsecond z) hb.le
  refine ⟨G,hG,hbad,?_⟩
  intro Z hZ i
  let S := Finset.univ.erase i
  have hsplit : ∑ k ∈ S, ii_Y μ X (Z i) (Z k) =
      (∑ k ∈ S, ii_Y μ Y (Z i) (Z k)) - (∑ _k ∈ S, (ii_mean μ X (Z i) - ii_mean μ Y (Z i))) +
        ∑ k ∈ S, (X (Z i) (Z k) - Y (Z i) (Z k)) := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold ii_Y
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hgood Z hZ i) ?_)) ?_)
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun _ _ => hbias (Z i))).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simp [S])) (by positivity)
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro k _
    simp only [Y,out_imp_trim]
    split <;> simp_all only [sub_zero,sub_self,norm_zero,le_refl]

end ChaosF.Proofs
