module
public import RepulsiveChaos.Stress.Pressure.Defs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

/-- Dyadic selection, with an explicit finite index cap. -/
theorem pressure_dyadic_select (m : ℕ) (x : ℝ) (hx : 1 < x) (hm : x ≤ (2:ℝ)^m) :
    ∃ j < m, (2:ℝ)^j < x ∧ x ≤ 2^(j+1) := by
  induction m with
  | zero => simp at hm; linarith
  | succ m ih =>
    by_cases hh : x ≤ (2:ℝ)^m
    · obtain ⟨j,hj,h₁,h₂⟩ := ih hh
      exact ⟨j, Nat.lt_succ_of_lt hj,h₁,h₂⟩
    · exact ⟨m,Nat.lt_succ_self _,lt_of_not_ge hh,hm⟩

theorem pressure_dyadic_cap (x : ℝ) : ∃ m : ℕ, x ≤ (2:ℝ)^m := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ)<2)
  exact ⟨m,hm.le⟩

theorem pressure_geo_sum (m : ℕ) : (∑ j ∈ Finset.range m, ((2:ℝ)^j)⁻¹) ≤ 2 := by
  have h : (∑ j ∈ Finset.range m, ((2:ℝ)^j)⁻¹) = 2 - 2*((2:ℝ)^m)⁻¹ := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      have h0 : (2:ℝ)^m ≠ 0 := by positivity
      field_simp
      <;> ring
  exact h.le.trans (sub_le_self _ (by positivity))

theorem pressure_rel_speed_cap {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (t : ℝ) (ht : t ∈ Icc 0 p.T) (i j : Fin n) :
    ‖relV a t i j‖ ≤ 2*(p.N:ℝ)^p.D := by
  have hi := ha.polyBound t ht i j
  have hj := ha.polyBound t ht j i
  have hk : 0 ≤ (p.k:ℝ) := by positivity
  have hT := ha.valid.2.2.1
  have hri : 0 ≤ relR a t i j := norm_nonneg _
  have hrj : 0 ≤ relR a t j i := norm_nonneg _
  unfold relV
  exact (norm_sub_le _ _).trans (by linarith)

theorem pressure_selected_speedScale (p : StressParams) (hp : p.Valid)
    (j : ℕ) (v : ℝ) (h₁ : (2:ℝ)^j < v) (hv : v ≤ 2*(p.N:ℝ)^p.D) :
    speedScale p ((2:ℝ)^(j+1)) := by
  refine ⟨j+1,rfl,?_,?_⟩
  · exact one_le_pow₀ (by norm_num)
  · rw [pow_succ]
    have hN : 0 ≤ (p.N:ℝ)^p.D := Real.rpow_nonneg (by positivity) _
    linarith

noncomputable def pressurePairSum {n : ℕ} (a : StressPaths n) (g : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, g (relR a t i j) ‖relV a t i j‖

theorem pressure_pairSum_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (g : ℝ → ℝ → ℝ)
    (hg : Measurable (fun z : ℝ × ℝ => g z.1 z.2)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ r v, ‖g r v‖ ≤ A) :
    IntegrableOn (pressurePairSum a g) (Icc 0 s) := by
  let cl (t : ℝ) := max 0 (min t s)
  have hc : Continuous cl := by unfold cl; fun_prop
  have hm t : cl t ∈ Icc 0 p.T := ⟨le_max_left _ _,max_le (by linarith [hs.2, hs.1]) ((min_le_right _ _).trans hs.2)⟩
  have hx i := (ha.continuous_x i).comp_continuous hc hm
  have hv i := (ha.continuous_v i).comp_continuous hc hm
  have hf : Measurable (fun t => pressurePairSum a g (cl t)) := by
    unfold pressurePairSum
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    have hr : Continuous (fun t => relR a (cl t) i j) := ((hx i).sub (hx j)).norm
    have hV : Continuous (fun t => ‖relV a (cl t) i j‖) := ((hv i).sub (hv j)).norm
    exact hg.comp (hr.measurable.prodMk hV.measurable)
  have hmeas : AEMeasurable (pressurePairSum a g) (volume.restrict (Icc 0 s)) := by
    apply hf.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
    rw [show cl t = t by unfold cl; rw [min_eq_left ht.2,max_eq_right ht.1]]
  apply (integrableOn_const (C:=(n:ℝ)^2*A) isCompact_Icc.measure_ne_top).mono'
    hmeas.aestronglyMeasurable
  filter_upwards with t
  unfold pressurePairSum
  calc
    _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ‖g (relR a t i j) ‖relV a t i j‖‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, A :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hb _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, A :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp [hA])
    _ = _ := by simp [pow_two]; ring

noncomputable def pressureFastShell (H u r v : ℝ) : ℝ :=
  if r ≤ u ∧ H/2 < v ∧ v ≤ H then v else 0

noncomputable def pressureFastCount (u r v : ℝ) : ℝ :=
  if r ≤ u ∧ 1 < v then 1 else 0

theorem pressure_fastShell_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (H u : ℝ) (hH : 0 ≤ H) :
    IntegrableOn (pressurePairSum a (pressureFastShell H u)) (Icc 0 s) := by
  refine pressure_pairSum_integrable p a ha s hs _ ?_ H hH ?_
  · unfold pressureFastShell
    have hf : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
    have hv : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
    exact hv.ite ((measurableSet_le hf measurable_const).inter
      ((measurableSet_lt measurable_const hv).inter (measurableSet_le hv measurable_const))) measurable_const
  · intro r v
    unfold pressureFastShell
    split
    · rename_i hh
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [hh.2.1])]
      exact hh.2.2
    · simpa

theorem pressure_fastCount_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (u : ℝ) :
    IntegrableOn (pressurePairSum a (pressureFastCount u)) (Icc 0 s) := by
  refine pressure_pairSum_integrable p a ha s hs _ ?_ 1 (by norm_num) ?_
  · unfold pressureFastCount
    have hf : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
    have hv : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
    exact measurable_const.ite ((measurableSet_le hf measurable_const).inter
      (measurableSet_lt measurable_const hv)) measurable_const
  · intro r v
    unfold pressureFastCount
    split <;> norm_num

end RepulsiveChaos
