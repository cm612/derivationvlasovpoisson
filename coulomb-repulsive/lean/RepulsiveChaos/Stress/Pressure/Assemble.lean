module
public import RepulsiveChaos.Stress.Pressure.Convolution

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

theorem pressure_spaceTime_time {d : ℕ} (t : ℝ) (y : Space d) :
    timeCoord (spaceTimeVector t y) = t := by
  unfold timeCoord
  rw [pressure_spaceTime_apply]
  rfl

theorem pressure_spaceTime_space {d : ℕ} (t : ℝ) (y : Space d) :
    spaceCoord (spaceTimeVector t y) = y := by
  ext i
  change spaceTimeVector t y i.succ = y i
  rw [pressure_spaceTime_apply]
  rfl

theorem pressure_raw_trace {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H R : ℝ) (b : Frame)
    (φ : Space (d+1) → ℝ) (τ : ℝ) (y : Space d) :
    pairTrace (pressureRaw p a P H R b (spaceTimeVector τ y))
      (hessianMatrix φ (spaceTimeVector τ y)) =
      (∑ i, pressureK a P H R b φ i τ y) +
        ∑ i, ∑ j ∈ Finset.Ioi i, ∫ u in Icc (0:ℝ) 1, pressureP p a P H R b φ i j τ u y := by
  unfold pressureRaw
  simp only [pressure_spaceTime_time,pressure_spaceTime_space,pressure_pairTrace_add,
    pressure_pairTrace_sum,pressure_pairTrace_smul,pressure_pairTrace_outer]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold pressureP pressureChordWeight
  rw [← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  ring

theorem pressure_trace_on_slab {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s R : ℝ) (b : Frame) (φ : Space (d+1) → ℝ)
    (τ : ℝ) (y : Space d) :
    pairTrace (projectedStress p a P H s R b (spaceTimeVector τ y))
      (hessianMatrix φ (spaceTimeVector τ y)) =
      (Icc 0 (H*s)).indicator (fun τ =>
        (∑ i, pressureK a P H R b φ i τ y) +
          ∑ i, ∑ j ∈ Finset.Ioi i, ∫ u in Icc (0:ℝ) 1,
            pressureP p a P H R b φ i j τ u y) τ := by
  classical
  by_cases ht : τ ∈ Icc 0 (H*s)
  · have h : projectedStress p a P H s R b (spaceTimeVector τ y) =
        pressureRaw p a P H R b (spaceTimeVector τ y) := by
      unfold projectedStress
      dsimp only
      rw [if_pos (by simpa only [pressure_spaceTime_time] using ht)]
      rfl
    rw [h,indicator_of_mem ht,pressure_raw_trace]
  · have h : projectedStress p a P H s R b (spaceTimeVector τ y) = 0 := by
      unfold projectedStress
      dsimp only
      rw [if_neg (by simpa only [pressure_spaceTime_time] using ht)]
    rw [h,indicator_of_notMem ht]
    simp [pairTrace]

theorem pressureK_y_integrable {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H R : ℝ) (hR : 0 < R) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ)
    (i : Fin n) (τ : ℝ) : Integrable (fun y => pressureK a P H R b φ i τ y) := by
  simpa only [pressureK,pressure_frameZ_time] using
    pressure_shift_integrable φ hφ R hR (frameZ a P H τ b i) (frameH a P H τ b i) (frameChi a H τ b i)

theorem pressure_raw_y_integral {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s R : ℝ) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (τ : ℝ) :
    (∫ y, (∑ i, pressureK a P H R b φ i τ y) +
      ∑ i, ∑ j ∈ Finset.Ioi i, ∫ u in Icc (0:ℝ) 1, pressureP p a P H R b φ i j τ u y) =
      (∑ i, ∫ y, pressureK a P H R b φ i τ y) +
      ∑ i, ∑ j ∈ Finset.Ioi i, ∫ y, ∫ u in Icc (0:ℝ) 1,
        pressureP p a P H R b φ i j τ u y := by
  have hk i := pressureK_y_integrable a P H R hR b φ hφ i τ
  have hp i j := (pressureP_slice_integrable p a P H s R hR b φ hφ i j τ).integral_prod_right
  rw [integral_add (integrable_finsetSum _ fun i _ => hk i)
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hp i j),
    integral_finsetSum _ (fun i _ => hk i),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hp i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hp _ j)]

theorem pressure_action_expansion {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) :
    (∫ τ in Icc 0 (H*s), actionDensity p a P H τ b φ) =
      (∑ i, ∫ τ in Icc 0 (H*s), kineticTerm a P H τ b φ i) +
      (∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H*s), pressureTerm p a P H τ b φ i j) := by
  have hk i := (kinetic_cont ha P hH.choose_spec.2.1 hs b hφ.2.1 i).integrableOn_Icc (μ:=volume)
  have hp i j (hij : i < j) := (pressure_cont ha P hH.choose_spec.2.1 hs b hφ.2.1 (ne_of_lt hij)).integrableOn_Icc (μ:=volume)
  unfold actionDensity
  rw [integral_add (integrable_finsetSum _ fun i _ => hk i)
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => hp i j (Finset.mem_Ioi.mp hj)),
    integral_finsetSum _ (fun i _ => hk i),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j hj => hp i j (Finset.mem_Ioi.mp hj))]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ fun j hj => hp i j (Finset.mem_Ioi.mp hj)

theorem pressure_convolution_identity {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) :
    (∫ z, pairTrace (projectedStress p a P H s R b z) (hessianMatrix φ z)) =
      ∫ y : Space d, spatialKernel R y * ∫ τ in Icc 0 (H*s),
        actionDensity p a P H τ b (fun q => φ (q+spaceTimeVector 0 y)) := by
  classical
  rw [pressure_time_space_integral _ (pressure_trace_integrable p a ha P H s R hH hs hR b φ hφ)]
  have he : (fun τ : ℝ => ∫ y : Space d, pairTrace
      (projectedStress p a P H s R b (spaceTimeVector τ y))
      (hessianMatrix φ (spaceTimeVector τ y))) =
      (Icc 0 (H*s)).indicator (fun τ =>
        (∑ i, ∫ y, pressureK a P H R b φ i τ y) +
        ∑ i, ∑ j ∈ Finset.Ioi i, ∫ y, ∫ u in Icc (0:ℝ) 1,
          pressureP p a P H R b φ i j τ u y) := by
    funext τ
    by_cases ht : τ ∈ Icc 0 (H*s)
    · rw [indicator_of_mem ht]
      simp_rw [pressure_trace_on_slab, indicator_of_mem ht]
      exact pressure_raw_y_integral p a P H s R hR b φ hφ τ
    · rw [indicator_of_notMem ht]
      simp_rw [pressure_trace_on_slab, indicator_of_notMem ht]
      simp 
  rw [he, integral_indicator measurableSet_Icc]
  have hk i := pressureK_integrable p a ha P H s R hH hs hR b φ hφ i
  have hp i j (hij : i < j) := pressureP_time_integrable p a ha P H s R hH hs hR b φ hφ i j (ne_of_lt hij)
  rw [integral_add (integrable_finsetSum _ fun i _ => hk i)
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => hp i j (Finset.mem_Ioi.mp hj)),
    integral_finsetSum _ (fun i _ => hk i),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j hj => hp i j (Finset.mem_Ioi.mp hj))]
  have hpsum (i : Fin n) :
      (∫ τ in Icc 0 (H*s), ∑ j ∈ Finset.Ioi i, ∫ y, ∫ u in Icc (0:ℝ) 1,
        pressureP p a P H R b φ i j τ u y) =
      ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H*s), ∫ y, ∫ u in Icc (0:ℝ) 1,
        pressureP p a P H R b φ i j τ u y :=
    integral_finsetSum _ fun j hj => hp i j (Finset.mem_Ioi.mp hj)
  simp_rw [hpsum, pressureK_action p a ha P H s R hH hs hR b φ hφ]
  have hpaction (i : Fin n) :
      (∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H*s), ∫ y, ∫ u in Icc (0:ℝ) 1,
        pressureP p a P H R b φ i j τ u y) =
      ∑ j ∈ Finset.Ioi i, ∫ y, spatialKernel R y * ∫ τ in Icc 0 (H*s),
        pressureTerm p a P H τ b (fun q => φ (q+spaceTimeVector 0 y)) i j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact pressureP_action p a ha P H s R hH hs hR b φ hφ i j (ne_of_lt (Finset.mem_Ioi.mp hj))
  simp_rw [hpaction]
  have hk' i := pressureK_translated_integrable p a ha P H s R hH hs hR b φ hφ i
  have hp' i j (hij : i < j) := pressureP_translated_integrable p a ha P H s R hH hs hR b φ hφ i j (ne_of_lt hij)
  have hsumP (i : Fin n) :
      (∑ j ∈ Finset.Ioi i, ∫ y, spatialKernel R y * ∫ τ in Icc 0 (H*s),
        pressureTerm p a P H τ b (fun q => φ (q+spaceTimeVector 0 y)) i j) =
      ∫ y, ∑ j ∈ Finset.Ioi i, spatialKernel R y * ∫ τ in Icc 0 (H*s),
        pressureTerm p a P H τ b (fun q => φ (q+spaceTimeVector 0 y)) i j :=
    (integral_finsetSum _ fun j hj => hp' i j (Finset.mem_Ioi.mp hj)).symm
  simp_rw [hsumP]
  rw [← integral_finsetSum _ (fun i _ => hk' i),
      ← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j hj => hp' i j (Finset.mem_Ioi.mp hj)),
      ← integral_add (integrable_finsetSum _ fun i _ => hk' i)
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => hp' i j (Finset.mem_Ioi.mp hj))]
  apply integral_congr_ae
  filter_upwards with y
  rw [pressure_action_expansion p a ha P H s hH hs b _
    (pressure_translate_test φ hφ (spaceTimeVector 0 y))]
  simp only [mul_add,Finset.mul_sum]

theorem projected_stress_action_proof {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) :
    ENNReal.ofReal (∫ z, pairTrace (projectedStress p a P H s R b z) (hessianMatrix φ z)) ≤
      frameActionSup p a P H s b := by
  by_cases ht : frameActionSup p a P H s b = ⊤
  · simp [ht]
  rw [pressure_convolution_identity p a ha P H s R hH hs hR b φ hφ]
  have hle y := pressure_action_integral_le p a ha P H s hH hs b
    (fun q => φ (q+spaceTimeVector 0 y)) (pressure_translate_test φ hφ _) ht
  apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
  have h := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y : Space d =>
      mul_nonneg (pressure_kernel_nonneg R y) (hle y).1)
    ((pressure_kernel_integrable hR).mul_const (frameActionSup p a P H s b).toReal)
    (Filter.Eventually.of_forall fun y : Space d =>
      mul_le_mul_of_nonneg_left (hle y).2 (pressure_kernel_nonneg R y))
  rwa [integral_mul_const,pressure_kernel_mass hR,one_mul] at h

end RepulsiveChaos
