module
public import RepulsiveChaos.Restart.Variation.SignedEvent

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- A symmetric nonnegative kernel: the diagonal terms dominate the off-diagonal ones. -/
theorem pair_sum_le_diag {ι : Type*} (A : Finset ι) (c : ι → ℝ) (G : ι → ι → ℝ)
    (hG0 : ∀ i j, 0 ≤ G i j) (hGs : ∀ i j, G i j = G j i) :
    ∑ i ∈ A, ∑ j ∈ A, c i * c j * G i j ≤ ∑ i ∈ A, c i ^ 2 * ∑ j ∈ A, G i j := by
  have h1 : 2 * ∑ i ∈ A, ∑ j ∈ A, c i * c j * G i j ≤
      ∑ i ∈ A, ∑ j ∈ A, c i ^ 2 * G i j + ∑ i ∈ A, ∑ j ∈ A, c j ^ 2 * G i j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (sq_nonneg (c i - c j)) (hG0 i j)]
  have h2 : ∑ i ∈ A, ∑ j ∈ A, c j ^ 2 * G i j = ∑ i ∈ A, ∑ j ∈ A, c i ^ 2 * G i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hGs]
  have h3 : ∑ i ∈ A, c i ^ 2 * ∑ j ∈ A, G i j = ∑ i ∈ A, ∑ j ∈ A, c i ^ 2 * G i j :=
    Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  linarith

/-- (VT5-4) The fibre variables of the signed test are measurable, bounded, integrable, square
integrable and centred. -/
theorem signed_fibre_variable {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (g : Phase → Phase → Phase →L[ℝ] ℝ)
    (hg : Measurable (Function.uncurry g)) (hgb : ∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M)
    (hcen : ∀ z, (∫ z', g z z' ∂μ) = 0)
    (I J S : Finset (Fin N)) (Y : Config N) (cY : Fin N → Phase) (j : Fin N) :
    let X : Phase → ℝ := fun w => if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) w (cY i) else 0
    Measurable X ∧ Integrable X μ ∧ Integrable (fun w => (X w)^2) μ ∧ (∫ w, X w ∂μ) = 0 := by
  obtain ⟨M, hM⟩ := hgb
  dsimp only
  have hmeasG : ∀ z, Measurable (fun w => g z w) := fun z =>
    measurable_uncurry_apply (u := fun _ => z) (v := id) hg measurable_const measurable_id
  have hintG : ∀ z, Integrable (fun w => g z w) μ := fun z =>
    integrable_of_norm_le' (hmeasG z).aestronglyMeasurable |M|
      (fun w => (hM z w).trans (le_abs_self M))
  have hbd : ∀ w i, ‖g (Y i) w (cY i)‖ ≤ |M| * ‖cY i‖ := fun w i => by
    calc ‖g (Y i) w (cY i)‖ ≤ ‖g (Y i) w‖ * ‖cY i‖ := (g (Y i) w).le_opNorm (cY i)
      _ ≤ |M| * ‖cY i‖ :=
        mul_le_mul_of_nonneg_right ((hM (Y i) w).trans (le_abs_self M)) (norm_nonneg _)
  have hK0 : 0 ≤ ∑ i ∈ I ∩ S, |M| * ‖cY i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hsumbd : ∀ w, ‖∑ i ∈ I ∩ S, g (Y i) w (cY i)‖ ≤ ∑ i ∈ I ∩ S, |M| * ‖cY i‖ := fun w =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hbd w i)
  have hXbd : ∀ w, ‖(if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) w (cY i) else 0)‖ ≤
      ∑ i ∈ I ∩ S, |M| * ‖cY i‖ := by
    intro w
    split_ifs
    · exact hsumbd w
    · rw [norm_zero]; exact hK0
  have hint_i : ∀ i, Integrable (fun w => g (Y i) w (cY i)) μ := fun i =>
    integrable_of_norm_le'
      (measurable_eval_clm (F := fun w => g (Y i) w) (v := fun _ => cY i) (hmeasG (Y i))
        measurable_const).aestronglyMeasurable (|M| * ‖cY i‖) (fun w => hbd w i)
  have hXm : Measurable (fun w => if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) w (cY i) else 0) := by
    by_cases hj : j ∈ J ∩ S
    · simp only [hj, ite_true]
      exact Finset.measurable_sum _ fun i _ =>
        measurable_eval_clm (F := fun w => g (Y i) w) (v := fun _ => cY i) (hmeasG (Y i))
          measurable_const
    · simp only [hj, ite_false]
      exact measurable_const
  have hXint : Integrable (fun w => if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) w (cY i) else 0) μ :=
    integrable_of_norm_le' hXm.aestronglyMeasurable _ hXbd
  refine ⟨hXm, hXint, integrable_of_norm_le' (hXm.pow_const 2).aestronglyMeasurable
    ((∑ i ∈ I ∩ S, |M| * ‖cY i‖)^2) (fun w => ?_), ?_⟩
  · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hXbd w) 2
  · by_cases hj : j ∈ J ∩ S
    · simp only [hj, ite_true]
      rw [integral_finsetSum _ fun i _ => hint_i i]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hv := ContinuousLinearMap.integral_apply (hintG (Y i)) (cY i)
      rw [hcen (Y i), show ((0 : Phase →L[ℝ] ℝ) (cY i)) = 0 from rfl] at hv
      exact hv.symm
    · simp only [hj, ite_false, integral_zero]

/-- The gradient Gram kernel is nonnegative. -/
theorem gradGram_nonneg {N : ℕ} (μ : Measure Phase) (g : Phase → Phase → Phase →L[ℝ] ℝ) (z z' : Phase) :
    0 ≤ gradGram N μ g z z' := by
  unfold gradGram
  exact mul_nonneg (Nat.cast_nonneg N)
    (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The gradient Gram kernel is symmetric. -/
theorem gradGram_comm {N : ℕ} (μ : Measure Phase) (g : Phase → Phase → Phase →L[ℝ] ℝ) (z z' : Phase) :
    gradGram N μ g z z' = gradGram N μ g z' z := by
  unfold gradGram
  congr 1
  exact integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)

/-- (VT5-5) Fibre variance: the sum over the fibre variables of the second moments is bounded by the
variance premise of `signed_fibre_bound`. -/
theorem signed_fibre_variance {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (g : Phase → Phase → Phase →L[ℝ] ℝ)
    (hg : Measurable (Function.uncurry g)) (hgb : ∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M)
    (I J S : Finset (Fin N)) (Y : Config N) (cY : Fin N → Phase) :
    (∑ j : Fin N, ∫ w, (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) w (cY i) else 0)^2 ∂μ) ≤
      ∑ i ∈ I ∩ S, ‖cY i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Y i) (Y i') := by
  obtain ⟨M, hM⟩ := hgb
  have hmeasG : ∀ z, Measurable (fun w => g z w) := fun z =>
    measurable_uncurry_apply (u := fun _ => z) (v := id) hg measurable_const measurable_id
  have hgn : ∀ z, Measurable (fun w => ‖g z w‖) := fun z => (hmeasG z).norm
  have hnb : ∀ z w, ‖g z w‖ ≤ |M| := fun z w => (hM z w).trans (le_abs_self M)
  have hN0 : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt : ∀ w, (∑ i ∈ I ∩ S, g (Y i) w (cY i))^2 ≤
      ∑ i ∈ I ∩ S, ∑ i' ∈ I ∩ S, (‖g (Y i) w‖ * ‖cY i‖) * (‖g (Y i') w‖ * ‖cY i'‖) := by
    intro w
    have h1 : ∀ i, |g (Y i) w (cY i)| ≤ ‖g (Y i) w‖ * ‖cY i‖ := fun i => by
      rw [← Real.norm_eq_abs]; exact (g (Y i) w).le_opNorm (cY i)
    calc (∑ i ∈ I ∩ S, g (Y i) w (cY i))^2 = |∑ i ∈ I ∩ S, g (Y i) w (cY i)|^2 := (sq_abs _).symm
      _ ≤ (∑ i ∈ I ∩ S, |g (Y i) w (cY i)|)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
      _ = ∑ i ∈ I ∩ S, ∑ i' ∈ I ∩ S, |g (Y i) w (cY i)| * |g (Y i') w (cY i')| := by
        rw [sq, Finset.sum_mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ =>
        mul_le_mul (h1 i) (h1 i') (abs_nonneg _) (by positivity)
  have hterm_int : ∀ i i', Integrable (fun w => (‖g (Y i) w‖ * ‖cY i‖) * (‖g (Y i') w‖ * ‖cY i'‖)) μ :=
    fun i i' => integrable_of_norm_le'
      ((((hgn (Y i)).mul_const _).mul ((hgn (Y i')).mul_const _)).aestronglyMeasurable)
      (|M| * ‖cY i‖ * (|M| * ‖cY i'‖)) (fun w => by
        simp only [norm_mul, norm_norm]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hnb _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hnb _ _) (norm_nonneg _)) (by positivity) (by positivity))
  have hval : ∀ i i', ∫ w, (‖g (Y i) w‖ * ‖cY i‖) * (‖g (Y i') w‖ * ‖cY i'‖) ∂μ =
      ‖cY i‖ * ‖cY i'‖ * (gradGram N μ g (Y i) (Y i') / N) := by
    intro i i'
    have hf : (fun w => (‖g (Y i) w‖ * ‖cY i‖) * (‖g (Y i') w‖ * ‖cY i'‖)) =
        fun w => (‖cY i‖ * ‖cY i'‖) * (‖g (Y i) w‖ * ‖g (Y i') w‖) := by
      funext w; ring
    rw [hf, integral_const_mul]
    congr 1
    unfold gradGram
    rw [mul_div_cancel_left₀ _ hN0]
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = ∑ i ∈ I ∩ S, ∑ i' ∈ I ∩ S,
      ‖cY i‖ * ‖cY i'‖ * (gradGram N μ g (Y i) (Y i') / N) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQdef]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (div_nonneg (gradGram_nonneg μ g _ _) (Nat.cast_nonneg N))
  have hintQ : ∫ w, ∑ i ∈ I ∩ S, ∑ i' ∈ I ∩ S, (‖g (Y i) w‖ * ‖cY i‖) * (‖g (Y i') w‖ * ‖cY i'‖) ∂μ = Q := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun i' _ => hterm_int i i')), hQdef]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun i' _ => hterm_int i i')]
    exact Finset.sum_congr rfl fun i' _ => hval i i'
  have hjbd : ∀ j : Fin N, ∫ w, (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) w (cY i) else 0)^2 ∂μ ≤
      if j ∈ J ∩ S then Q else 0 := by
    intro j
    by_cases hj : j ∈ J ∩ S
    · simp only [hj, ite_true]
      rw [← hintQ]
      exact integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _)
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hterm_int i i')
        (ae_of_all _ hpt)
    · simp only [hj, ite_false]
      simp
  have hcard : ((J ∩ S).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin N))
  calc (∑ j : Fin N, ∫ w, (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) w (cY i) else 0)^2 ∂μ)
      ≤ ∑ j : Fin N, (if j ∈ J ∩ S then Q else 0) := Finset.sum_le_sum fun j _ => hjbd j
    _ = ((J ∩ S).card : ℝ) * Q := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N:ℝ) * Q := mul_le_mul_of_nonneg_right hcard hQ0
    _ = ∑ i ∈ I ∩ S, ∑ i' ∈ I ∩ S, ‖cY i‖ * ‖cY i'‖ * gradGram N μ g (Y i) (Y i') := by
        rw [hQdef, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        field_simp
    _ ≤ ∑ i ∈ I ∩ S, ‖cY i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Y i) (Y i') :=
        pair_sum_le_diag (I ∩ S) (fun i => ‖cY i‖) (fun i i' => gradGram N μ g (Y i) (Y i'))
          (fun i i' => gradGram_nonneg μ g _ _) (fun i i' => gradGram_comm μ g _ _)

end RepulsiveChaos
