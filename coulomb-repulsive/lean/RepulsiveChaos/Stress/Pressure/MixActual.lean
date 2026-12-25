module
public import RepulsiveChaos.Stress.Pressure.MixGrid

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

noncomputable def pressureMixWeight {n : ℕ} (p : StressParams) (a : StressPaths n)
    (u t : ℝ) (i j l : Fin n) : ℝ :=
  if (i ≠ j ∧ u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1) ∧
     (i ≠ l ∧ relR a t i l ≤ u ∧ ‖relV a t i l‖ ≤ 1)
  then u*dimForce p u/(4*ProfileFamily.Cg^2) else 0

theorem pressure_mixWeight_nonneg {n : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n)
    (u t : ℝ) (hu : 0 < u) (i j l : Fin n) : 0 ≤ pressureMixWeight p a u t i j l := by
  have hl := hp.2.2.2.2.2.2.2.1
  have hF := dimForce_nonneg hl.le hu.le
  have hC : 0 < ProfileFamily.Cg^2 := by have := ProfileFamily.one_le; positivity
  unfold pressureMixWeight
  split
  · exact div_nonneg (mul_nonneg hu.le hF) (by positivity)
  · exact le_rfl

theorem pressure_mixWeight_cube {n : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n)
    (u t : ℝ) (hu : 0 < u) (i j l : Fin n) :
    pressureMixWeight p a u t i j l ≤ if i ≠ j then scaledStress p a 1 t i j else 0 := by
  unfold pressureMixWeight
  split
  · rename_i h
    rw [if_pos h.1.1]
    have hh := pressure_force_shell_lower p hp u (relR a t i j) hu h.1.2.1 h.1.2.2.1
    simpa [scaledStress,scaledForce,scaledR,dimStress] using hh
  · split
    · exact pressure_scaledStress_nonneg p a hp 1 t i j
    · rfl

theorem pressure_mixWeight_geom {n : ℕ} (p : StressParams) (a : StressPaths n)
    (u t : ℝ) (i j l : Fin n) (h : 0 < pressureMixWeight p a u t i j l) :
    (‖scaledW a 1 t i j‖ ≤ 1 ∧ ‖scaledW a 1 t i l‖ ≤ 1) ∧
    (scaledR a 1 t i j ≤ (8*u)/8 ∧ scaledR a 1 t i l ≤ (8*u)/8) := by
  unfold pressureMixWeight at h
  split at h
  · rename_i hh
    constructor
    · simpa [scaledW,scaledV,relV] using And.intro hh.1.2.2.2 hh.2.2.2
    · simpa [scaledR] using And.intro hh.1.2.2.1 hh.2.2.1
  · exact (lt_irrefl _ h).elim

theorem pressure_mixWeight_sum {n : ℕ} (p : StressParams) (a : StressPaths n)
    (u t : ℝ) :
    (∑ i, ∑ j, ∑ l, pressureMixWeight p a u t i j l) =
      (u*dimForce p u/(4*ProfileFamily.Cg^2)) * (∑ i, (slowShellCount a t u i:ℝ)*(slowCount a t u i:ℝ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let A := Finset.univ.filter (fun j => i ≠ j ∧ u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1)
  let B := Finset.univ.filter (fun l => i ≠ l ∧ relR a t i l ≤ u ∧ ‖relV a t i l‖ ≤ 1)
  have h : (∑ j, ∑ l, pressureMixWeight p a u t i j l) = ∑ _j ∈ A, ∑ _l ∈ B, u*dimForce p u/(4*ProfileFamily.Cg^2) := by
    rw [pressure_sum_mem A]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ A
    · rw [if_pos hj,pressure_sum_mem B]
      apply Finset.sum_congr rfl
      intro l _
      have hj' := (Finset.mem_filter.mp hj).2
      by_cases hl : l ∈ B
      · have hl' := (Finset.mem_filter.mp hl).2
        rw [if_pos hl,pressureMixWeight,if_pos ⟨hj',hl'⟩]
      · have hl' : ¬(i ≠ l ∧ relR a t i l ≤ u ∧ ‖relV a t i l‖ ≤ 1) :=
          fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        rw [if_neg hl,pressureMixWeight,if_neg (fun h => hl' h.2)]
    · have hj' : ¬(i ≠ j ∧ u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1) :=
        fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro l _
      rw [pressureMixWeight,if_neg (fun h => hj' h.1)]
  rw [h]
  simp only [Finset.sum_const,nsmul_eq_mul,slowCount,slowShellCount]
  change (A.card:ℝ)*((B.card:ℝ)*(u*dimForce p u/(4*ProfileFamily.Cg^2))) = _
  ring

theorem pressure_mixWeight_aemeasurable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (u : ℝ) (i j l : Fin n) :
    AEMeasurable (fun t => pressureMixWeight p a u t i j l) (volume.restrict (Icc 0 s)) := by
  let cl (t : ℝ) := max 0 (min t s)
  have hc : Continuous cl := by unfold cl; fun_prop
  have hm t : cl t ∈ Icc 0 p.T := ⟨le_max_left _ _,max_le (by linarith [hs.2, hs.1]) ((min_le_right _ _).trans hs.2)⟩
  have hx k := (ha.continuous_x k).comp_continuous hc hm
  have hv k := (ha.continuous_v k).comp_continuous hc hm
  have hr k : Continuous (fun t => relR a (cl t) i k) := ((hx i).sub (hx k)).norm
  have hV k : Continuous (fun t => ‖relV a (cl t) i k‖) := ((hv i).sub (hv k)).norm
  have hf : Measurable (fun t => pressureMixWeight p a u (cl t) i j l) := by
    unfold pressureMixWeight
    apply measurable_const.ite _ measurable_const
    exact ((MeasurableSet.const _).inter ((measurableSet_lt measurable_const (hr j).measurable).inter
      ((measurableSet_le (hr j).measurable measurable_const).inter
      (measurableSet_le (hV j).measurable measurable_const)))).inter
      ((MeasurableSet.const _).inter ((measurableSet_le (hr l).measurable measurable_const).inter
      (measurableSet_le (hV l).measurable measurable_const)))
  apply hf.aemeasurable.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
  rw [show cl t=t by unfold cl; rw [min_eq_left ht.2,max_eq_right ht.1]]

theorem pressure_mixWeight_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (u : ℝ) (hu : 0 < u) :
    IntegrableOn (fun t => ∑ i, ∑ j, ∑ l, pressureMixWeight p a u t i j l) (Icc 0 s) := by
  have hF : 0 ≤ u*dimForce p u/(4*ProfileFamily.Cg^2) := by
    have h := ha.valid.2.2.2.2.2.2.2.1
    have := dimForce_nonneg h.le hu.le (p := p)
    have hC : 0 < ProfileFamily.Cg^2 := by have := ProfileFamily.one_le; positivity
    positivity
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro l _
  apply (integrableOn_const (C:=u*dimForce p u/(4*ProfileFamily.Cg^2)) isCompact_Icc.measure_ne_top).mono'
    (pressure_mixWeight_aemeasurable p a ha s hs u i j l).aestronglyMeasurable
  filter_upwards with t
  unfold pressureMixWeight
  split
  · rw [Real.norm_eq_abs,abs_of_nonneg hF]
  · simpa

theorem pressure_mix_actual {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (s : ℝ) (hs : s ∈ Icc 0 p.T) (u : ℝ) (hu : 0 < u) (C : ℝ) (hC : 0 ≤ C)
    (hCube : ∀ k : Fin 3, ∀ offset : Pos, (∫⁻ τ in Icc 0 s, ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressureAxis k) 1 τ b (cubeLabels a 1 τ (8*u) offset b Q)).det)) ≤
      ENNReal.ofReal (C*(8*u)*(stressJReal p a s)^2)) :
    dimForce p u*(∫ t in Icc 0 s, ∑ i, (slowShellCount a t u i:ℝ)*(slowCount a t u i:ℝ)) ≤
      ProfileFamily.Cg^2*(768*C*(stressJReal p a s)^2) := by
  have hh := pressure_triple_grid_time p a ha 1 s (8*u) (by positivity)
    (pressure_speed_one p ha.valid) hs C hC (by simpa using hCube)
    (pressureMixWeight p a u)
    (fun τ _ => pressure_mixWeight_nonneg p ha.valid a u τ hu)
    (fun τ _ => pressure_mixWeight_cube p ha.valid a u τ hu)
    (fun τ _ i j l h => (pressure_mixWeight_geom p a u τ i j l h).1)
    (fun τ _ i j l h => (pressure_mixWeight_geom p a u τ i j l h).2)
  rw [one_mul] at hh
  have hnon t : 0 ≤ ∑ i, ∑ j, ∑ l, pressureMixWeight p a u t i j l :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      pressure_mixWeight_nonneg p ha.valid a u t hu i j l
  have hi := pressure_mixWeight_integrable p a ha s hs u hu
  rw [show (fun t => ∑ i, ∑ j, ∑ l, ENNReal.ofReal (pressureMixWeight p a u t i j l)) =
      (fun t => ENNReal.ofReal (∑ i, ∑ j, ∑ l, pressureMixWeight p a u t i j l)) by
    funext t
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => pressure_mixWeight_nonneg p ha.valid a u t hu _ _ l),
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun l _ => pressure_mixWeight_nonneg p ha.valid a u t hu _ j l),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
        pressure_mixWeight_nonneg p ha.valid a u t hu i j l)]] at hh
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnon)] at hh
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  simp_rw [pressure_mixWeight_sum] at hreal
  rw [integral_const_mul] at hreal
  have hCg : 0 < ProfileFamily.Cg^2 := by
    have := ProfileFamily.one_le; positivity
  have hle : u/(4*ProfileFamily.Cg^2)*(dimForce p u*(∫ t in Icc 0 s, ∑ i, (slowShellCount a t u i:ℝ)*(slowCount a t u i:ℝ))) ≤
      u/(4*ProfileFamily.Cg^2)*(ProfileFamily.Cg^2*(768*C*(stressJReal p a s)^2)) := by
    have e : u/(4*ProfileFamily.Cg^2)*(ProfileFamily.Cg^2*(768*C*(stressJReal p a s)^2)) =
        u/4*(768*C*(stressJReal p a s)^2) := by
      have hne : ProfileFamily.Cg ≠ 0 := (by linarith [ProfileFamily.one_le] : (0:ℝ) < ProfileFamily.Cg).ne'
      field_simp
    have h2 : u/(4*ProfileFamily.Cg^2)*(dimForce p u*(∫ t in Icc 0 s, ∑ i, (slowShellCount a t u i:ℝ)*(slowCount a t u i:ℝ))) =
        (u*dimForce p u/(4*ProfileFamily.Cg^2))*(∫ t in Icc 0 s, ∑ i, (slowShellCount a t u i:ℝ)*(slowCount a t u i:ℝ)) := by ring
    rw [e, h2]; linarith
  exact le_of_mul_le_mul_left hle (by positivity)

end RepulsiveChaos
