module
public import RepulsiveChaos.Stress.Pressure.Cube

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Metric
open scoped ENNReal

@[fun_prop] theorem pressure_timeCoord_cont {d : ℕ} :
    Continuous (timeCoord (d:=d)) := PiLp.continuous_apply _ _ _

@[fun_prop] theorem pressure_spaceCoord_cont {d : ℕ} :
    Continuous (spaceCoord (d:=d)) := by
  unfold spaceCoord
  exact PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun i =>
    PiLp.continuous_apply _ _ _)

@[fun_prop] theorem pressure_projection_cont {d : ℕ} (P : CoordinateProj d) :
    Continuous (projection P) := by
  unfold projection
  exact PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun i =>
    PiLp.continuous_apply _ _ _)

@[fun_prop] theorem pressure_spaceTime_cont {d : ℕ} :
    Continuous (fun q : ℝ × Space d => spaceTimeVector q.1 q.2) := by
  have h : Continuous (fun q : ℝ × Space d => WithLp.toLp 2 (fun i : Fin (d+1) =>
      Fin.cases (motive := fun _ => ℝ) q.1 (fun j => q.2 j) i)) := by
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    cases i using Fin.cases
    · exact continuous_fst
    · exact (PiLp.continuous_apply _ _ _).comp continuous_snd
  convert h using 1
  ext q i
  exact pressure_spaceTime_apply _ _ _

@[fun_prop] theorem pressure_velocityWeight_cont :
    Continuous velocityWeight := by
  unfold velocityWeight
  fun_prop

@[fun_prop] theorem pressure_stressPsi_cont :
    Continuous stressPsi := by
  unfold stressPsi
  simp only [smoothSwitch_eq_smoothTransition]
  exact continuous_const.sub (Real.smoothTransition.continuous.comp (continuous_norm.sub continuous_const))

theorem pressure_velocityWeight_le_one (v : Pos) : velocityWeight v ≤ 1 := by
  unfold velocityWeight
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))

theorem pressure_kernel_upper {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Space d) :
    spatialKernel R x ≤ (∫ y : Space d, spatialBump R y)⁻¹ := by
  unfold spatialKernel
  rw [← one_div]
  apply div_le_div_of_nonneg_right _ (pressure_bump_integral_pos (d:=d) hR).le
  unfold spatialBump
  linarith [(pressure_switch_bounds (‖x‖/R-4)).1]

theorem pressure_scaled_time_mem (p : StressParams) (H s : ℝ)
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) {τ : ℝ}
    (hτ : τ ∈ Icc 0 (H*s)) : τ/H ∈ Icc 0 p.T := by
  have HH : 0 < H := lt_of_lt_of_le zero_lt_one hH.choose_spec.2.1
  exact ⟨div_nonneg hτ.1 HH.le, ((div_le_iff₀ HH).2 (by
    calc τ ≤ H*s := hτ.2
         _ ≤ p.T*H := by rw [mul_comm H s]; gcongr; exact hs.2))⟩

theorem pressure_scaledV_cont {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (i : Fin n) :
    ContinuousOn (fun τ => scaledV a H τ i) (Icc 0 (H*s)) := by
  unfold scaledV
  exact (continuousOn_const (c := H⁻¹)).smul ((ha.continuous_v i).comp
    (continuous_id.div_const H).continuousOn (fun _ ht => pressure_scaled_time_mem p H s hH hs ht))

theorem pressure_scaledR_cont {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (i j : Fin n) :
    ContinuousOn (fun τ => scaledR a H τ i j) (Icc 0 (H*s)) := by
  unfold scaledR relR relX
  exact (((ha.continuous_x i).sub (ha.continuous_x j)).comp
    (continuous_id.div_const H).continuousOn (fun _ ht =>
      pressure_scaled_time_mem p H s hH hs ht)).norm

theorem pressure_scaledN_cont {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (i j : Fin n) (hij : i ≠ j) :
    ContinuousOn (fun τ => scaledN a H τ i j) (Icc 0 (H*s)) := by
  unfold scaledN relN
  apply ((pressure_scaledR_cont p a ha H s hH hs i j).inv₀
    (fun τ hτ => (ha.distinct _ (pressure_scaled_time_mem p H s hH hs hτ) i j hij).ne')).smul
  exact ((ha.continuous_x i).sub (ha.continuous_x j)).comp
    (continuous_id.div_const H).continuousOn (fun _ ht =>
      pressure_scaled_time_mem p H s hH hs ht)

theorem pressure_scaledStress_cont {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (i j : Fin n) (hij : i ≠ j) :
    ContinuousOn (fun τ => scaledStress p a H τ i j) (Icc 0 (H*s)) := by
  unfold scaledStress scaledForce
  apply (pressure_scaledR_cont p a ha H s hH hs i j).mul
  apply ContinuousOn.div_const
  exact (dimForce_continuousOn p).comp (pressure_scaledR_cont p a ha H s hH hs i j)
    (fun τ hτ => ha.distinct _ (pressure_scaled_time_mem p H s hH hs hτ) i j hij)

theorem pressure_frameZ_cont {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (b : Frame) (i : Fin n) :
    ContinuousOn (fun τ => frameZ a P H τ b i) (Icc 0 (H*s)) := by
  unfold frameZ
  have h := (ha.continuous_x i).comp (continuous_id.div_const H).continuousOn
    (fun _ ht => pressure_scaled_time_mem p H s hH hs ht)
  exact pressure_spaceTime_cont.comp_continuousOn
    (continuousOn_id.prodMk ((pressure_projection_cont P).comp_continuousOn
      (h.sub (continuousOn_id.smul (continuousOn_const (c:=frameVec b))))))

theorem pressure_frameH_cont {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (b : Frame) (i : Fin n) :
    ContinuousOn (fun τ => frameH a P H τ b i) (Icc 0 (H*s)) := by
  unfold frameH
  exact pressure_spaceTime_cont.comp_continuousOn
    (continuousOn_const.prodMk ((pressure_projection_cont P).comp_continuousOn
      ((pressure_scaledV_cont p a ha H s hH hs i).sub continuousOn_const)))

theorem pressure_frameP_cont {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (i j : Fin n) (hij : i ≠ j) :
    ContinuousOn (fun τ => frameP a P H τ i j) (Icc 0 (H*s)) := by
  unfold frameP
  exact pressure_spaceTime_cont.comp_continuousOn
    (continuousOn_const.prodMk ((pressure_projection_cont P).comp_continuousOn
      (pressure_scaledN_cont p a ha H s hH hs i j hij)))

theorem pressure_chord_cont {d : ℕ} {X : Type*} [TopologicalSpace X]
    {S : Set X} {u : X → ℝ} {x y : X → Space d}
    (hu : ContinuousOn u S) (hx : ContinuousOn x S) (hy : ContinuousOn y S) :
    ContinuousOn (fun z => chord (u z) (x z) (y z)) S := by
  unfold chord
  exact ((continuousOn_const.sub hu).smul hy).add (hu.smul hx)

theorem pressure_chord_kernel_integral_cont {d : ℕ} {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {S : Set X} {R : ℝ} (hR : 0 < R)
    (b : Frame) {v w : X → Pos} {x y : X → Space (d+1)} {z : X → Space d}
    (hv : ContinuousOn v S) (hw : ContinuousOn w S)
    (hx : ContinuousOn x S) (hy : ContinuousOn y S) (hz : ContinuousOn z S) :
    ContinuousOn (fun q => ∫ u in Icc 0 1,
      velocityWeight (chord u (v q) (w q)-frameVec b) *
        spatialKernel R (z q-spaceCoord (chord u (x q) (y q)))) S := by
  apply continuousOn_of_dominated (bound := fun _ => (∫ y : Space d, spatialBump R y)⁻¹)
  · intro q _
    apply Continuous.aestronglyMeasurable
    have h1 : Continuous (fun u : ℝ => chord u (v q) (w q)) := by unfold chord; fun_prop
    have h2 : Continuous (fun u : ℝ => chord u (x q) (y q)) := by unfold chord; fun_prop
    exact (pressure_velocityWeight_cont.comp (h1.sub continuous_const)).mul
      ((pressure_kernel_continuous R).comp (continuous_const.sub (pressure_spaceCoord_cont.comp h2)))
  · intro q _
    filter_upwards with u
    have hw0 : 0 ≤ velocityWeight (chord u (v q) (w q)-frameVec b) := Real.exp_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (pressure_kernel_nonneg _ _))]
    calc
      _ ≤ 1 * spatialKernel R (z q-spaceCoord (chord u (x q) (y q))) :=
        mul_le_mul_of_nonneg_right (pressure_velocityWeight_le_one _) (pressure_kernel_nonneg _ _)
      _ ≤ _ := by rw [one_mul]; exact pressure_kernel_upper hR _
  · exact integrableOn_const (by simp [Real.volume_Icc])
  · filter_upwards with u
    exact (pressure_velocityWeight_cont.comp_continuousOn
      ((pressure_chord_cont continuousOn_const hv hw).sub continuousOn_const)).mul
      ((pressure_kernel_continuous R).comp_continuousOn
        (hz.sub (pressure_spaceCoord_cont.comp_continuousOn
          (pressure_chord_cont continuousOn_const hx hy))))

noncomputable def pressureSlab {d : ℕ} (H s : ℝ) : Set (Space (d+1)) :=
    timeCoord ⁻¹' Icc 0 (H*s)

noncomputable def pressureRaw {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H R : ℝ) (b : Frame) (z : Space (d+1)) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  let τ := timeCoord z
  let y := spaceCoord z
  (∑ i, (frameChi a H τ b i *
      spatialKernel R (y-spaceCoord (frameZ a P H τ b i))) • outerMatrix (frameH a P H τ b i)) +
    (∑ i, ∑ j ∈ Finset.Ioi i,
      (stressPsi (scaledW a H τ i j) * scaledStress p a H τ i j *
        (∫ u in Icc 0 1, velocityWeight
          (chord u (scaledV a H τ i) (scaledV a H τ j)-frameVec b) *
          spatialKernel R (y-spaceCoord (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))))) •
        outerMatrix (frameP a P H τ i j))

theorem pressureRaw_entry_cont {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame) (k l : Fin (d+1)) :
    ContinuousOn (fun z => pressureRaw p a P H R b z k l) (pressureSlab H s) := by
  classical
  have hτ : MapsTo (timeCoord (d:=d)) (pressureSlab H s) (Icc 0 (H*s)) := fun _ h => h
  have hV i := (pressure_scaledV_cont p a ha H s hH hs i).comp
    pressure_timeCoord_cont.continuousOn hτ
  have hZ i := (pressure_frameZ_cont p a ha P H s hH hs b i).comp
    pressure_timeCoord_cont.continuousOn hτ
  have hh i := (pressure_frameH_cont p a ha P H s hH hs b i).comp
    pressure_timeCoord_cont.continuousOn hτ
  have hP i j (hij : i ≠ j) := (pressure_frameP_cont p a ha P H s hH hs i j hij).comp
    pressure_timeCoord_cont.continuousOn hτ
  have hS i j (hij : i ≠ j) := (pressure_scaledStress_cont p a ha H s hH hs i j hij).comp
    pressure_timeCoord_cont.continuousOn hτ
  have houter {f : Space (d+1) → Space (d+1)} (hf : ContinuousOn f (pressureSlab H s)) :
      ContinuousOn (fun z => outerMatrix (f z) k l) (pressureSlab H s) :=
    ((PiLp.continuous_apply _ _ k).comp_continuousOn hf).mul
      ((PiLp.continuous_apply _ _ l).comp_continuousOn hf)
  unfold pressureRaw
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply ContinuousOn.add
  · apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · exact pressure_velocityWeight_cont.comp_continuousOn ((hV i).sub continuousOn_const)
      · exact (pressure_kernel_continuous R).comp_continuousOn
          (pressure_spaceCoord_cont.continuousOn.sub (pressure_spaceCoord_cont.comp_continuousOn (hZ i)))
    · exact houter (hh i)
  · apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · exact (pressure_stressPsi_cont.comp_continuousOn ((hV i).sub (hV j))).mul (hS i j hij)
      · exact pressure_chord_kernel_integral_cont hR b (hV i) (hV j) (hZ i) (hZ j)
          pressure_spaceCoord_cont.continuousOn
    · exact houter (hP i j hij)

theorem pressure_raw_indicator {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s R : ℝ) (b : Frame) (k l : Fin (d+1)) :
    (fun z => projectedStress p a P H s R b z k l) =
      (pressureSlab H s).indicator (fun z => pressureRaw p a P H R b z k l) := by
  classical
  funext z
  by_cases hz : z ∈ pressureSlab H s
  · rw [indicator_of_mem hz]
    simp [projectedStress, pressureRaw, pressureSlab] at hz ⊢
    simp [hz]
  · rw [indicator_of_notMem hz]
    change ¬ timeCoord z ∈ Icc 0 (H*s) at hz
    unfold projectedStress
    rw [if_neg hz]
    rfl

theorem pressure_entry_measurable {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame) (k l : Fin (d+1)) :
    Measurable (fun z => projectedStress p a P H s R b z k l) := by
  rw [pressure_raw_indicator]
  classical
  exact (pressureRaw_entry_cont p a ha P H s R hH hs hR b k l).measurable_piecewise
    continuousOn_const (measurableSet_Icc.preimage pressure_timeCoord_cont.measurable)

theorem pressure_spaceTime_coords {d : ℕ} (z : Space (d+1)) :
    spaceTimeVector (timeCoord z) (spaceCoord z) = z := by
  ext i
  rw [pressure_spaceTime_apply]
  cases i using Fin.cases <;> rfl

theorem pressure_spaceCoord_chord {d : ℕ} (u : ℝ) (x y : Space (d+1)) :
    spaceCoord (chord u x y) = (1-u) • spaceCoord y + u • spaceCoord x := by
  ext i
  rfl

theorem pressure_frame_bound {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (b : Frame) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Icc 0 (H*s), ∀ i : Fin n,
      ‖spaceCoord (frameZ a P H τ b i)‖ ≤ B := by
  classical
  have hex i := isCompact_Icc.exists_bound_of_continuousOn
    (pressure_spaceCoord_cont.comp_continuousOn (pressure_frameZ_cont p a ha P H s hH hs b i))
  choose B hB using hex
  refine ⟨∑ i, max 0 (B i), by positivity, ?_⟩
  intro τ hτ i
  exact (hB i τ hτ).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (B j)) (Finset.mem_univ i)))

theorem pressure_raw_zero_far {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H R : ℝ) (hR : 0 < R) (b : Frame) (z : Space (d+1))
    (B : ℝ) (hB : 0 ≤ B) (hz : ∀ i, ‖spaceCoord (frameZ a P H (timeCoord z) b i)‖ ≤ B)
    (hfar : B+5*R ≤ ‖spaceCoord z‖) :
    pressureRaw p a P H R b z = 0 := by
  classical
  have hk (x : Space d) (hx : ‖x‖ ≤ B) : spatialKernel R (spaceCoord z-x) = 0 := by
    unfold spatialKernel
    rw [pressure_bump_zero hR, zero_div]
    have ht := norm_sub_rev (spaceCoord z) x
    have h := norm_le_insert x (spaceCoord z)
    linarith
  unfold pressureRaw
  dsimp only
  have hs : ∀ i, spatialKernel R (spaceCoord z-spaceCoord
      (frameZ a P H (timeCoord z) b i)) = 0 := fun i => hk _ (hz i)
  have hp : ∀ i j, (∫ u in Icc (0:ℝ) 1, velocityWeight
        (chord u (scaledV a H (timeCoord z) i) (scaledV a H (timeCoord z) j)-frameVec b) *
        spatialKernel R (spaceCoord z-spaceCoord (chord u
          (frameZ a P H (timeCoord z) b i) (frameZ a P H (timeCoord z) b j)))) = 0 := by
    intro i j
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))]
      with u hu
    have hn : ‖spaceCoord (chord u (frameZ a P H (timeCoord z) b i)
        (frameZ a P H (timeCoord z) b j))‖ ≤ B := by
      rw [pressure_spaceCoord_chord]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1]
      calc
        _ ≤ (1-u)*B+u*B := add_le_add
          (mul_le_mul_of_nonneg_left (hz j) (sub_nonneg.mpr hu.2))
          (mul_le_mul_of_nonneg_left (hz i) hu.1)
        _ = B := by ring
    rw [hk _ hn, mul_zero]
    rfl
  simp [hs, hp]

theorem pressure_entry_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame) (k l : Fin (d+1)) :
    Integrable (fun z => projectedStress p a P H s R b z k l) := by
  classical
  obtain ⟨B,hB,hBound⟩ := pressure_frame_bound p a ha P H s hH hs b
  let K : Set (Space (d+1)) := (fun q : ℝ × Space d => spaceTimeVector q.1 q.2) ''
    (Icc 0 (H*s) ×ˢ closedBall 0 (B+5*R))
  have hc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image pressure_spaceTime_cont
  have hsub : K ⊆ pressureSlab H s := by
    rintro z ⟨q,hq,rfl⟩
    have he : timeCoord (spaceTimeVector q.1 q.2) = q.1 := by
      unfold timeCoord
      rw [pressure_spaceTime_apply]
      rfl
    change timeCoord (spaceTimeVector q.1 q.2) ∈ Icc 0 (H*s)
    rw [he]
    exact hq.1
  have hi := ((pressureRaw_entry_cont p a ha P H s R hH hs hR b k l).mono hsub).integrableOn_compact (μ := volume) hc
  apply ((integrable_indicator_iff hc.measurableSet).2 hi).congr
  filter_upwards with z
  rw [congrFun (pressure_raw_indicator p a P H s R b k l) z]
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, indicator_of_mem (hsub hz)]
  · rw [indicator_of_notMem hz]
    by_cases ht : z ∈ pressureSlab H s
    · rw [indicator_of_mem ht]
      have hfar : B+5*R ≤ ‖spaceCoord z‖ := by
        by_contra! hn
        apply hz
        exact ⟨(timeCoord z,spaceCoord z), ⟨ht, by simpa [mem_closedBall, dist_zero_right] using hn.le⟩,
          pressure_spaceTime_coords z⟩
      rw [pressure_raw_zero_far p a P H R hR b z B hB (hBound _ ht) hfar]
      rfl
    · rw [indicator_of_notMem ht]

end RepulsiveChaos
