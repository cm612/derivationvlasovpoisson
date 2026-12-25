module
public import RepulsiveChaos.Stress.Rest.Weight
public import RepulsiveChaos.Stress.Chord.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Integral on a closed prefix of an integrable function is continuous. -/
theorem budget_primitive_cont {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hI : IntegrableOn f (Icc 0 T) volume) :
    ContinuousOn (fun s => ∫ t in Icc 0 s,f t) (Icc 0 T) := by
  have hII := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hI
  have h := intervalIntegral.continuousOn_primitive_interval' (a:=0) hII left_mem_uIcc
  rw [uIcc_of_le hT] at h
  refine h.congr (fun s hs => ?_)
  change (∫ t in Icc 0 s, f t) = ∫ t in (0:ℝ)..s, f t
  rw [intervalIntegral.integral_of_le hs.1,integral_Icc_eq_integral_Ioc]

/-- Continuous force and direction for each distinct pair on the whole physical interval. -/
theorem budget_pair_cont {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (i j : Fin n) (hij : i ≠ j) :
    ContinuousOn (fun t => dimForce p (relR a t i j)) (Icc 0 p.T) ∧
    ContinuousOn (fun t => stressMu (relR a t i j)) (Icc 0 p.T) ∧
    ContinuousOn (fun t => relV a t i j) (Icc 0 p.T) ∧
    ContinuousOn (fun t => perpV a t i j) (Icc 0 p.T) := by
  have hX : ContinuousOn (fun t => relX a t i j) (Icc 0 p.T) :=
    (ha.continuous_x i).sub (ha.continuous_x j)
  have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) := hX.norm
  have hV : ContinuousOn (fun t => relV a t i j) (Icc 0 p.T) :=
    (ha.continuous_v i).sub (ha.continuous_v j)
  have hN : ContinuousOn (fun t => relN a t i j) (Icc 0 p.T) :=
    (hR.inv₀ (fun t ht => (ha.distinct t ht i j hij).ne')).smul hX
  have hinner : ContinuousOn (fun t => inner ℝ (relV a t i j) (relN a t i j)) (Icc 0 p.T) :=
    hV.inner hN
  refine ⟨(dimForce_continuousOn p).comp hR (fun t ht => ha.distinct t ht i j hij),
    stressMu_continuous.comp_continuousOn hR,hV,?_⟩
  exact hV.sub (hinner.smul hN)

/-- All budget integrands are integrable on the full time interval. -/
theorem budget_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) :
    IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j)*‖relV a t i j‖*min 1 ‖relV a t i j‖) (Icc 0 p.T) volume ∧
    IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i,
      if ‖relV a t i j‖ ≤ 1 then dimForce p (relR a t i j)*‖perpV a t i j‖ else 0) (Icc 0 p.T) volume ∧
    IntegrableOn (fun t => ∑ i,
      (∑ j ∈ Finset.univ.filter (fun j => i ≠ j), stressMu (relR a t i j)) *
        (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), dimForce p (relR a t i l))) (Icc 0 p.T) volume := by
  have hT := ha.valid.2.2.1
  have hW : ContinuousOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j)*‖relV a t i j‖*min 1 ‖relV a t i j‖) (Icc 0 p.T) := by
    apply continuousOn_finsetSum
    intro i hi
    apply continuousOn_finsetSum
    intro j hj
    obtain ⟨hF,_,hV,_⟩ := budget_pair_cont p a ha i j (Finset.mem_Ioi.mp hj).ne
    have hM : ContinuousOn (fun t => min 1 ‖relV a t i j‖) (Icc 0 p.T) :=
      continuous_min.comp_continuousOn (continuousOn_const.prodMk hV.norm)
    exact (hF.mul hV.norm).mul hM
  have hB : ContinuousOn (fun t => ∑ i,
      (∑ j ∈ Finset.univ.filter (fun j => i ≠ j), stressMu (relR a t i j)) *
        (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), dimForce p (relR a t i l))) (Icc 0 p.T) := by
    apply continuousOn_finsetSum
    intro i hi
    apply ContinuousOn.mul
    · apply continuousOn_finsetSum
      intro j hj
      exact (budget_pair_cont p a ha i j (Finset.mem_filter.mp hj).2).2.1
    · apply continuousOn_finsetSum
      intro l hl
      exact (budget_pair_cont p a ha i l (Finset.mem_filter.mp hl).2).1
  have hTpair (i j : Fin n) (hij : i ≠ j) : IntegrableOn (fun t =>
      if ‖relV a t i j‖ ≤ 1 then dimForce p (relR a t i j)*‖perpV a t i j‖ else 0) (Icc 0 p.T) volume := by
    obtain ⟨hF,_,hV,hP⟩ := budget_pair_cont p a ha i j hij
    let U := fun t => dimForce p (relR a t i j)*‖perpV a t i j‖
    have hU : IntegrableOn U (Icc 0 p.T) volume := (hF.mul hP.norm).integrableOn_compact isCompact_Icc
    let A : Set ℝ := {t | ‖relV a (restClamp p.T t) i j‖ ≤ 1}
    have hC : Continuous (fun t => relV a (restClamp p.T t) i j) :=
      hV.comp_continuous (restClamp_cont _) (restClamp_mem hT)
    have hA : MeasurableSet A := measurableSet_le hC.norm.measurable measurable_const
    refine (hU.indicator hA).congr_fun (fun t ht => ?_) measurableSet_Icc
    by_cases he : ‖relV a t i j‖ ≤ 1
    · have heA : t ∈ A := by simpa only [A,mem_setOf_eq,restClamp_eq ht] using he
      rw [indicator_of_mem heA,if_pos he]
    · have heA : t ∉ A := by simpa only [A,mem_setOf_eq,restClamp_eq ht] using he
      rw [indicator_of_notMem heA,if_neg he]
  refine ⟨hW.integrableOn_compact isCompact_Icc, ?_, hB.integrableOn_compact isCompact_Icc⟩
  apply integrable_finsetSum
  intro i hi
  apply integrable_finsetSum
  intro j hj
  exact hTpair i j (Finset.mem_Ioi.mp hj).ne

/-- The external-force norm sum is integrable on the full interval. -/
theorem budgetE_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) :
    IntegrableOn (fun t => ∑ i, ‖a.f t i‖) (Icc 0 p.T) volume := by
  apply integrable_finsetSum
  intro i hi
  exact (ha.ext_int i).norm

/-- A11. Positivity and continuity of the physical real budgets. -/
theorem budgets_continuous_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) :
    ContinuousOn (budgetW p a) (Icc 0 p.T) ∧ ContinuousOn (budgetT p a) (Icc 0 p.T) ∧
    ContinuousOn (budgetB p a) (Icc 0 p.T) ∧
    (∀ s ∈ Icc 0 p.T, 0 ≤ budgetW p a s ∧ 0 ≤ budgetT p a s ∧ 0 ≤ budgetB p a s ∧ 0 ≤ budgetE a s) ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ p.T → budgetE a s ≤ budgetE a t) := by
  obtain ⟨hW,hT,hB⟩ := budget_integrable p a ha
  have hT0 := ha.valid.2.2.1
  have hlam := ha.valid.2.2.2.2.2.2.2.1
  have hF (u : ℝ) (i j : Fin n) : 0 ≤ dimForce p (relR a u i j) :=
    dimForce_nonneg hlam.le (norm_nonneg _)
  refine ⟨budget_primitive_cont hT0 hW,budget_primitive_cont hT0 hT,
    budget_primitive_cont hT0 hB,?_,?_⟩
  · intro s hs
    refine ⟨?_,?_,?_,?_⟩
    · unfold budgetW
      apply integral_nonneg
      intro u
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hF u i j) (norm_nonneg _)) (le_min zero_le_one (norm_nonneg _)))
    · unfold budgetT
      apply integral_nonneg
      intro u
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      split
      · exact mul_nonneg (hF u i j) (norm_nonneg _)
      · exact le_rfl
    · unfold budgetB
      apply integral_nonneg
      intro u
      exact Finset.sum_nonneg fun i _ => mul_nonneg
        (Finset.sum_nonneg fun j _ => (stressMu_pos_le_one _).1.le)
        (Finset.sum_nonneg fun l _ => hF u i l)
    · unfold budgetE
      exact integral_nonneg fun u => Finset.sum_nonneg fun i _ => norm_nonneg _
  · intro s t hs hst ht
    unfold budgetE
    apply setIntegral_mono_set
    · exact (budgetE_integrable p a ha).mono_set (Icc_subset_Icc_right ht)
    · exact Eventually.of_forall fun u => Finset.sum_nonneg fun i _ => norm_nonneg _
    · exact Eventually.of_forall (Icc_subset_Icc_right hst)

/-- A12. External force budget is bounded by the assumed full launch budget. -/
theorem budgetE_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {s : ℝ}
    (hs : s ∈ Icc 0 p.T) : budgetE a s ≤ p.extBound * p.k := by
  have h := (budgets_continuous_nonneg p a ha).2.2.2.2 s p.T hs.1 hs.2 le_rfl
  exact h.trans ha.ext_sum

/-- No deep excursion fits in the degenerate prefix. -/
theorem levelBudget_zero {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H rho : ℝ) (c : FrameTests d)
    (select : Fin n → Fin n → ℝ × ℝ → Prop) :
    levelBudget p a P H 0 rho c select = 0 := by
  classical
  have h (i j : Fin n) (e : ℝ × ℝ) : ¬ retainedExcursion a H 0 rho i j e := by
    intro he
    have hx := he.1.1
    have hy := he.1.2.1
    have hz := he.1.2.2.1
    rw [mul_zero] at hz
    linarith
  unfold levelBudget
  simp [h]

theorem excursionBudget_zero {n : ℕ} (p : StressParams) (a : StressPaths n) :
    excursionBudget p a 0 = 0 := by
  apply le_antisymm _ bot_le
  unfold excursionBudget
  apply sSup_le
  rintro M ⟨d,hd,P,H,c,hH,hc,rfl⟩
  simp [levelBudget_zero]

/-- A13. Initial budget equals the number of labels allowed. -/
theorem budgetZ_zero {n : ℕ} (p : StressParams) (a : StressPaths n) : budgetZ p a 0 = p.k := by
  unfold budgetZ budgetW budgetT budgetB
  rw [excursionBudget_zero]
  simp

end RepulsiveChaos.StressRest
