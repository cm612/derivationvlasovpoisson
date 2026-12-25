module
public import RepulsiveChaos.Stress.Pressure.BudgetBNear

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

noncomputable def pressureMuRow {n : ℕ} (a : StressPaths n) : ℝ → Fin n → ℝ :=
  pressureRow a (fun r _ => stressMu r)

noncomputable def pressureForceRow {n : ℕ} (p : StressParams) (a : StressPaths n) : ℝ → Fin n → ℝ :=
  pressureRow a (fun r _ => pressureClampedForce p r)

noncomputable def pressureFastForceRow {n : ℕ} (p : StressParams) (a : StressPaths n) : ℝ → Fin n → ℝ :=
  pressureRestrictedRow a (pressureClampedForce p) (fun _ v => 1 < v)

noncomputable def pressureTinyForceRow {n : ℕ} (p : StressParams) (a : StressPaths n) (e : ℝ) : ℝ → Fin n → ℝ :=
  pressureRestrictedRow a (pressureClampedForce p) (fun r v => r ≤ e ∧ v ≤ 1)

theorem pressure_muRow_split {n : ℕ} (a : StressPaths n) (t : ℝ) (i : Fin n) :
    pressureMuRow a t i = pressureFastMuRow a t i+pressureFarMuRow a t i+pressureNearMuRow a t i := by
  unfold pressureMuRow pressureFastMuRow pressureFarMuRow pressureNearMuRow pressureRestrictedRow pressureRow pressureFastMuKernel
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hv : 1 < ‖relV a t i j‖
  · simp [hv,not_le_of_gt hv]
  · by_cases hr : 1 < relR a t i j
    · simp [hv,hr,le_of_not_gt hv,not_le_of_gt hr]
    · simp [hv,hr,le_of_not_gt hv,le_of_not_gt hr]

theorem pressure_forceRow_split {n : ℕ} (p : StressParams) (a : StressPaths n) (e t : ℝ) (i : Fin n) :
    pressureForceRow p a t i = pressureFastForceRow p a t i+pressureTinyForceRow p a e t i+
      pressureCoveredForceRow p a e t i := by
  unfold pressureForceRow pressureFastForceRow pressureTinyForceRow pressureCoveredForceRow pressureRestrictedRow pressureRow
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hv : 1 < ‖relV a t i j‖
  · simp [hv,not_le_of_gt hv]
  · by_cases hr : e < relR a t i j
    · simp [hv,hr,le_of_not_gt hv,not_le_of_gt hr]
    · simp [hv,hr,le_of_not_gt hv,le_of_not_gt hr]

theorem pressure_muRow_le_k {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (t : ℝ) (i : Fin n) : pressureMuRow a t i ≤ p.k := by
  unfold pressureMuRow pressureRow
  calc
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≠ j), (1:ℝ) :=
      Finset.sum_le_sum fun j _ => (stressMu_pos_le_one _).2
    _ ≤ ∑ j : Fin n, (1:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
    _ ≤ _ := by simpa using (show (n:ℝ) ≤ p.k by exact_mod_cast ha.count)

theorem pressure_fastForceRow_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (t : ℝ) (i : Fin n) :
    pressureFastForceRow p a t i ≤ 4*ProfileFamily.Cg*p.lam*pressureRow a pressureFastMu t i := by
  unfold pressureFastForceRow pressureRestrictedRow pressureRow pressureFastMu
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : 1 < ‖relV a t i j‖
  · simp only [h,if_true,pressureClampedForce,max_eq_right (show 0 ≤ relR a t i j from norm_nonneg _)]
    have := pressure_dimForce_le_mu_sq p ha.valid (relR a t i j) (norm_nonneg _)
    simpa [mul_assoc] using this
  · simp [h]

theorem pressure_tinyForceRow_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (e : ℝ) (he : 0 < e) (he' : e ≤ 1) (t : ℝ) (ht : t ∈ Icc 0 p.T) (i : Fin n) :
    pressureTinyForceRow p a e t i ≤ (p.k:ℝ)*(ProfileFamily.Cg*(p.lam*e^(1-p.sigma))) := by
  have hL := ha.valid.2.2.2.2.2.2.2.1
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have hF : 0 ≤ ProfileFamily.Cg*(p.lam*e^(1-p.sigma)) := by positivity
  unfold pressureTinyForceRow pressureRestrictedRow pressureRow
  calc
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≠ j), ProfileFamily.Cg*(p.lam*e^(1-p.sigma)) := by
      apply Finset.sum_le_sum
      intro j hj
      dsimp only
      split
      · rename_i h
        unfold pressureClampedForce
        rw [max_eq_right (show 0 ≤ relR a t i j from norm_nonneg _)]
        refine (pressure_dimForce_core_le p ha.valid _ (ha.distinct t ht i j (Finset.mem_filter.mp hj).2)).trans ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h.1
          (by linarith [ha.valid.2.2.2.2.2.2.1])) hL.le) hCg.le
      · exact hF
    _ ≤ ∑ j : Fin n, ProfileFamily.Cg*(p.lam*e^(1-p.sigma)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hF)
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.count) hF

theorem pressure_forceRow_piece_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (e t : ℝ) (i : Fin n) :
    0 ≤ pressureFastForceRow p a t i ∧ 0 ≤ pressureTinyForceRow p a e t i ∧
      0 ≤ pressureCoveredForceRow p a e t i := by
  unfold pressureFastForceRow pressureTinyForceRow pressureCoveredForceRow pressureRestrictedRow pressureRow
  refine ⟨Finset.sum_nonneg ?_,Finset.sum_nonneg ?_,Finset.sum_nonneg ?_⟩ <;>
    intro j _ <;> dsimp only <;> split <;> first | exact (pressure_clampedForce_bound p ha.valid _).1 | norm_num

theorem pressure_budgetB_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (e : ℝ) (he : 0 < e) (he' : e ≤ 1) (t : ℝ) (ht : t ∈ Icc 0 p.T) :
    (∑ i, pressureMuRow a t i*pressureForceRow p a t i) ≤
      8*ProfileFamily.Cg*(p.k:ℝ)*p.lam*pressurePairSum a pressureFastMu t+(p.k:ℝ)^3*(ProfileFamily.Cg*(p.lam*e^(1-p.sigma)))+
      (∑ i, pressureFastMuRow a t i*pressureCoveredForceRow p a e t i)+
      (∑ i, pressureFarMuRow a t i*pressureCoveredForceRow p a e t i)+
      (∑ i, pressureNearMuRow a t i*pressureCoveredForceRow p a e t i) := by
  have hk : 0 ≤ (p.k:ℝ) := by positivity
  have hL := ha.valid.2.2.2.2.2.2.2.1
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have hF : 0 ≤ ProfileFamily.Cg*(p.lam*e^(1-p.sigma)) := by positivity
  have hpoint (i : Fin n) :
      pressureMuRow a t i*pressureForceRow p a t i ≤
      (p.k:ℝ)*(4*ProfileFamily.Cg*p.lam*pressureRow a pressureFastMu t i)+(p.k:ℝ)^2*(ProfileFamily.Cg*(p.lam*e^(1-p.sigma)))+
      pressureFastMuRow a t i*pressureCoveredForceRow p a e t i+
      pressureFarMuRow a t i*pressureCoveredForceRow p a e t i+
      pressureNearMuRow a t i*pressureCoveredForceRow p a e t i := by
    have hpieces := pressure_forceRow_piece_nonneg p a ha e t i
    have hμ := pressure_muRow_le_k p a ha t i
    have hfast := pressure_fastForceRow_le p a ha t i
    have htiny := pressure_tinyForceRow_le p a ha e he he' t ht i
    have hμfast := mul_le_mul_of_nonneg_right hμ hpieces.1
    have hμtiny := mul_le_mul_of_nonneg_right hμ hpieces.2.1
    have hfast' := mul_le_mul_of_nonneg_left hfast hk
    have htiny' := mul_le_mul_of_nonneg_left htiny hk
    rw [pressure_forceRow_split]
    rw [show pressureMuRow a t i*(pressureFastForceRow p a t i+pressureTinyForceRow p a e t i+
      pressureCoveredForceRow p a e t i) =
      pressureMuRow a t i*pressureFastForceRow p a t i+pressureMuRow a t i*pressureTinyForceRow p a e t i+
      pressureMuRow a t i*pressureCoveredForceRow p a e t i by ring]
    rw [pressure_muRow_split a t i] at hμfast hμtiny ⊢
    nlinarith only [hμfast,hμtiny,hfast',htiny']
  refine (Finset.sum_le_sum fun i _ => hpoint i).trans ?_
  simp only [Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [pressure_row_sum_eq_pairSum]
  have hn : (n:ℝ) ≤ p.k := by exact_mod_cast ha.count
  have hh := mul_le_mul_of_nonneg_right hn (show 0 ≤ (p.k:ℝ)^2*(ProfileFamily.Cg*(p.lam*e^(1-p.sigma))) by positivity)
  nlinarith

end RepulsiveChaos
