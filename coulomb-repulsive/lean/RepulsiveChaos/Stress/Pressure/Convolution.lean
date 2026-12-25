module
public import RepulsiveChaos.Stress.Pressure.Translate
public import RepulsiveChaos.Stress.Pressure.Action

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Metric
open scoped ENNReal

theorem pressure_shift_integrable {d : ℕ} (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ)
    (R : ℝ) (hR : 0 < R) (z h : Space (d+1)) (c : ℝ) :
    Integrable (fun y : Space d => c * spatialKernel R (y-spaceCoord z) *
      quad φ (spaceTimeVector (timeCoord z) y) h) := by
  have hc : Continuous (fun y : Space d => c * spatialKernel R (y-spaceCoord z) *
      quad φ (spaceTimeVector (timeCoord z) y) h) := by
    apply Continuous.mul
    · exact continuous_const.mul ((pressure_kernel_continuous R).comp
        (continuous_id.sub continuous_const))
    · exact (pressure_quad_cont φ hφ).comp
        ((pressure_spaceTime_cont.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (spaceCoord z) (5*R))
  intro y hy
  have hfar : y-spaceCoord z ∉ closedBall 0 (5*R) := by
    simpa [mem_closedBall, dist_zero_right, dist_eq_norm] using hy
  rw [pressure_kernel_zero_far hR hfar, mul_zero, zero_mul]

set_option maxHeartbeats 1000000 in
theorem pressure_original_product_integrable {d : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [T2Space X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {S : Set X} (hS : IsCompact S) {R : ℝ} (hR : 0 < R)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ)
    {z h : X → Space (d+1)} {w : X → ℝ}
    (hz : ContinuousOn z S) (hh : ContinuousOn h S) (hw : ContinuousOn w S) :
    Integrable (fun q : X × Space d => w q.1 * spatialKernel R (q.2-spaceCoord (z q.1)) *
      quad φ (spaceTimeVector (timeCoord (z q.1)) q.2) (h q.1)) ((μ.restrict S).prod volume) := by
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn (pressure_spaceCoord_cont.comp_continuousOn hz)
  have hcont : ContinuousOn (fun q : X × Space d =>
      w q.1 * spatialKernel R (q.2-spaceCoord (z q.1)) *
        quad φ (spaceTimeVector (timeCoord (z q.1)) q.2) (h q.1)) (S ×ˢ univ) := by
    have hf : MapsTo (Prod.fst : X × Space d → X) (S ×ˢ univ) S := fun _ hp => hp.1
    have hZ : ContinuousOn (fun q : X × Space d => z q.1) (S ×ˢ univ) :=
      hz.comp continuous_fst.continuousOn hf
    have hH : ContinuousOn (fun q : X × Space d => h q.1) (S ×ˢ univ) :=
      hh.comp continuous_fst.continuousOn hf
    have hW : ContinuousOn (fun q : X × Space d => w q.1) (S ×ˢ univ) :=
      hw.comp continuous_fst.continuousOn hf
    have hy : ContinuousOn (Prod.snd : X × Space d → Space d) (S ×ˢ univ) :=
      continuous_snd.continuousOn
    have hker : ContinuousOn (fun q : X × Space d => spatialKernel R (q.2-spaceCoord (z q.1))) (S ×ˢ univ) :=
      (pressure_kernel_continuous R).comp_continuousOn
      (hy.sub (pressure_spaceCoord_cont.comp_continuousOn hZ))
    have hpoint : ContinuousOn (fun q : X × Space d => spaceTimeVector
        (timeCoord (z q.1)) q.2) (S ×ˢ univ) :=
      pressure_spaceTime_cont.comp_continuousOn
        ((pressure_timeCoord_cont.comp_continuousOn hZ).prodMk hy)
    exact (hW.mul hker).mul ((pressure_quad_cont φ hφ).comp_continuousOn
      (hpoint.prodMk hH))
  apply (pressure_swap_compact (μ:=μ) (ν:=volume)
    (f:=fun x (y : Space d) => w x * spatialKernel R (y-spaceCoord (z x)) *
      quad φ (spaceTimeVector (timeCoord (z x)) y) (h x)) hS
    (isCompact_closedBall (0 : Space d) (B+5*R)) hcont ?_).1
  intro x hx y hy
  have hfar : y-spaceCoord (z x) ∉ closedBall 0 (5*R) := by
    have h := norm_le_insert (spaceCoord (z x)) y
    have h' := norm_sub_rev y (spaceCoord (z x))
    have hy' : B+5*R < ‖y‖ := by simpa [mem_closedBall,dist_zero_right] using hy
    simp only [mem_closedBall,dist_zero_right,not_le]
    have hB' : ‖spaceCoord (z x)‖ ≤ B := hB x hx
    rw [← h'] at h
    linarith [hB']

  rw [pressure_kernel_zero_far hR hfar, mul_zero, zero_mul]

theorem pressure_hessian_entry_cont {d : ℕ} (φ : Space d → ℝ) (hφ : AdmissibleTest φ)
    (i j : Fin d) : Continuous (fun z => hessianMatrix φ z i j) := by
  have h : Continuous (fderiv ℝ (gradient φ)) :=
    ((pressure_gradient_contDiff φ hφ.2.1).fderiv_right (m:=0) (by simp)).continuous
  unfold hessianMatrix mapMatrix
  exact (PiLp.continuous_apply _ _ _).comp (h.clm_apply continuous_const)

theorem pressure_hessian_entry_bound {d : ℕ} (φ : Space d → ℝ)
    (B : ℝ) (hB : ∀ z, ‖fderiv ℝ (gradient φ) z‖ ≤ B) (z : Space d) (i j : Fin d) :
    ‖hessianMatrix φ z i j‖ ≤ B := by
  unfold hessianMatrix mapMatrix
  let L := fderiv ℝ (gradient φ) z
  have hcoord (u : Space d) : ‖u i‖ ≤ ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun k => ‖u k‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  exact (hcoord _).trans ((ContinuousLinearMap.le_opNorm L _).trans
    (by rw [PiLp.norm_single]; simpa using hB z))

theorem pressure_trace_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) :
    Integrable (fun z => pairTrace (projectedStress p a P H s R b z) (hessianMatrix φ z)) := by
  obtain ⟨B,_,hB⟩ := hφ.2.2
  unfold pairTrace
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (pressure_entry_integrable p a ha P H s R hH hs hR b i j).mul_bdd
    (pressure_hessian_entry_cont φ hφ j i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => pressure_hessian_entry_bound φ B hB z j i)

theorem pressure_time_space_integral {d : ℕ} (f : Space (d+1) → ℝ)
    (hf : Integrable f) :
    (∫ z, f z) = ∫ τ : ℝ, ∫ y : Space d, f (spaceTimeVector τ y) := by
  rw [pressure_spacetime_integral]
  have h := ((pressureCoordinates_preserving d).symm (pressureCoordinates d)).integrable_comp
    hf.aestronglyMeasurable
  have hi := h.mpr hf
  rw [show (f ∘ (pressureCoordinates d).symm) =
      fun q => f (spaceTimeVector q.1 q.2) by funext q; simp [Function.comp_def,pressureCoordinates_symm_apply]] at hi
  exact integral_prod _ hi

theorem pressure_frameZ_time {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (i : Fin n) : timeCoord (frameZ a P H τ b i) = τ := by
  unfold frameZ timeCoord
  rw [pressure_spaceTime_apply]
  rfl

theorem pressure_chord_time {d : ℕ} (u : ℝ) (z z' : Space (d+1))
    (τ : ℝ) (hz : timeCoord z=τ) (hz' : timeCoord z'=τ) :
    timeCoord (chord u z z') = τ := by
  unfold timeCoord at hz hz' ⊢
  change (1-u)*z' 0+u*z 0=τ
  rw [hz,hz']
  ring

theorem pressure_action_integral_le {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ)
    (hfin : frameActionSup p a P H s b ≠ ⊤) :
    0 ≤ (∫ τ in Icc 0 (H*s), actionDensity p a P H τ b φ) ∧
      (∫ τ in Icc 0 (H*s), actionDensity p a P H τ b φ) ≤ (frameActionSup p a P H s b).toReal := by
  let c : FrameTests d := ⟨{b},fun _ => φ⟩
  have hc : c.Valid := fun _ _ => hφ
  obtain ⟨hh,_⟩ := action_facts p a ha P H s hH hs c hc
  obtain ⟨hi,hn⟩ := hh b (by simp [c])
  change IntegrableOn (fun τ => actionDensity p a P H τ b φ) (Icc 0 (H*s)) at hi
  change ∀ τ ∈ Icc 0 (H*s), 0 ≤ actionDensity p a P H τ b φ at hn
  have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 (H*s))]
      (fun τ => actionDensity p a P H τ b φ) :=
    ae_restrict_of_forall_mem measurableSet_Icc hn
  refine ⟨integral_nonneg_of_ae hnn, (ENNReal.ofReal_le_iff_le_toReal hfin).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
  exact le_sSup ⟨φ,hφ,rfl⟩

noncomputable def pressureK {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H R : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (i : Fin n)
    (τ : ℝ) (y : Space d) : ℝ :=
  frameChi a H τ b i * spatialKernel R (y-spaceCoord (frameZ a P H τ b i)) *
    quad φ (spaceTimeVector τ y) (frameH a P H τ b i)

noncomputable def pressureChordWeight {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H : ℝ) (b : Frame) (i j : Fin n) (τ u : ℝ) : ℝ :=
  stressPsi (scaledW a H τ i j) * scaledStress p a H τ i j *
    velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j)-frameVec b)

noncomputable def pressureP {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H R : ℝ) (b : Frame) (φ : Space (d+1) → ℝ)
    (i j : Fin n) (τ u : ℝ) (y : Space d) : ℝ :=
  pressureChordWeight p a H b i j τ u *
    spatialKernel R (y-spaceCoord (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))) *
    quad φ (spaceTimeVector τ y) (frameP a P H τ i j)

theorem pressureK_params_cont {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (b : Frame) (i : Fin n) :
    ContinuousOn (fun τ => frameChi a H τ b i) (Icc 0 (H*s)) :=
  pressure_velocityWeight_cont.comp_continuousOn
    ((pressure_scaledV_cont p a ha H s hH hs i).sub continuousOn_const)

theorem pressureP_params_cont {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (b : Frame) (i j : Fin n) (hij : i ≠ j) :
    ContinuousOn (fun q : ℝ × ℝ => pressureChordWeight p a H b i j q.1 q.2)
      (Icc 0 (H*s) ×ˢ Icc 0 1) ∧
    ContinuousOn (fun q : ℝ × ℝ => chord q.2 (frameZ a P H q.1 b i) (frameZ a P H q.1 b j))
      (Icc 0 (H*s) ×ˢ Icc 0 1) ∧
    ContinuousOn (fun q : ℝ × ℝ => frameP a P H q.1 i j)
      (Icc 0 (H*s) ×ˢ Icc 0 1) := by
  let S := Icc 0 (H*s) ×ˢ Icc (0:ℝ) 1
  have hf : MapsTo (Prod.fst : ℝ × ℝ → ℝ) S (Icc 0 (H*s)) := fun _ h => h.1
  have hV k := (pressure_scaledV_cont p a ha H s hH hs k).comp continuous_fst.continuousOn hf
  have hZ k := (pressure_frameZ_cont p a ha P H s hH hs b k).comp continuous_fst.continuousOn hf
  have hS := (pressure_scaledStress_cont p a ha H s hH hs i j hij).comp continuous_fst.continuousOn hf
  refine ⟨?_,pressure_chord_cont continuous_snd.continuousOn (hZ i) (hZ j),
    (pressure_frameP_cont p a ha P H s hH hs i j hij).comp continuous_fst.continuousOn hf⟩
  unfold pressureChordWeight
  exact ((pressure_stressPsi_cont.comp_continuousOn ((hV i).sub (hV j))).mul hS).mul
    (pressure_velocityWeight_cont.comp_continuousOn
      ((pressure_chord_cont continuous_snd.continuousOn (hV i) (hV j)).sub continuousOn_const))

theorem pressureK_action {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i : Fin n) :
    (∫ τ in Icc 0 (H*s), ∫ y, pressureK a P H R b φ i τ y) =
      ∫ y, spatialKernel R y * ∫ τ in Icc 0 (H*s),
        kineticTerm a P H τ b (fun q => φ (q+spaceTimeVector 0 y)) i := by
  simpa only [pressureK,kineticTerm,pressure_frameZ_time] using
    pressure_smear_swap (μ:=volume) isCompact_Icc hR φ hφ
      (pressure_frameZ_cont p a ha P H s hH hs b i)
      (pressure_frameH_cont p a ha P H s hH hs b i)
      (pressureK_params_cont p a ha P H s hH hs b i)

theorem pressureK_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i : Fin n) :
    IntegrableOn (fun τ => ∫ y, pressureK a P H R b φ i τ y) (Icc 0 (H*s)) := by
  have h := pressure_original_product_integrable (μ:=volume) isCompact_Icc hR φ hφ
    (pressure_frameZ_cont p a ha P H s hH hs b i)
    (pressure_frameH_cont p a ha P H s hH hs b i)
    (pressureK_params_cont p a ha P H s hH hs b i)
  simpa only [IntegrableOn,pressureK,pressure_frameZ_time] using h.integral_prod_left

set_option maxHeartbeats 1000000 in
theorem pressure_translated_product_integrable {d : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [T2Space X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {S : Set X} (hS : IsCompact S) {R : ℝ} (hR : 0 < R)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ)
    {z h : X → Space (d+1)} {w : X → ℝ}
    (hz : ContinuousOn z S) (hh : ContinuousOn h S) (hw : ContinuousOn w S) :
    Integrable (fun q : X × Space d => w q.1 * spatialKernel R q.2 *
      quad φ (z q.1+spaceTimeVector 0 q.2) (h q.1)) ((μ.restrict S).prod volume) := by
  have hcont : ContinuousOn (fun q : X × Space d => w q.1 * spatialKernel R q.2 *
      quad φ (z q.1+spaceTimeVector 0 q.2) (h q.1)) (S ×ˢ univ) := by
    have hf : MapsTo (Prod.fst : X × Space d → X) (S ×ˢ univ) S := fun _ hp => hp.1
    have hframe : Continuous (fun y : Space d => spaceTimeVector 0 y) :=
      pressure_spaceTime_cont.comp (continuous_const.prodMk continuous_id)
    have hpos : ContinuousOn (fun q : X × Space d => z q.1+spaceTimeVector 0 q.2) (S ×ˢ univ) :=
      (hz.comp continuous_fst.continuousOn hf).add (hframe.comp continuous_snd).continuousOn
    have hweight : ContinuousOn (fun q : X × Space d => w q.1) (S ×ˢ univ) :=
      hw.comp continuous_fst.continuousOn hf
    have hker : ContinuousOn (fun q : X × Space d => spatialKernel R q.2) (S ×ˢ univ) :=
      ((pressure_kernel_continuous R).comp continuous_snd).continuousOn
    have hh' : ContinuousOn (fun q : X × Space d => h q.1) (S ×ˢ univ) :=
      hh.comp continuous_fst.continuousOn hf
    exact (hweight.mul hker).mul ((pressure_quad_cont φ hφ).comp_continuousOn (hpos.prodMk hh'))
  exact (pressure_swap_compact (μ:=μ) (ν:=volume)
    (f:=fun x (y : Space d) => w x * spatialKernel R y * quad φ
      (z x+spaceTimeVector 0 y) (h x)) hS
    (isCompact_closedBall (0 : Space d) (5*R)) hcont
    (fun x hx y hy => by rw [pressure_kernel_zero_far hR hy,mul_zero,zero_mul])).1

theorem pressureK_translated_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i : Fin n) :
    Integrable (fun y => spatialKernel R y * ∫ τ in Icc 0 (H*s),
      kineticTerm a P H τ b (fun q => φ (q+spaceTimeVector 0 y)) i) := by
  have h := (pressure_translated_product_integrable (μ:=volume) isCompact_Icc hR φ hφ
    (pressure_frameZ_cont p a ha P H s hH hs b i)
    (pressure_frameH_cont p a ha P H s hH hs b i)
    (pressureK_params_cont p a ha P H s hH hs b i)).integral_prod_right
  apply h.congr
  filter_upwards with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with τ
  unfold kineticTerm
  rw [pressure_translate_quad φ hφ]
  ring

theorem pressureP_product_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (hij : i ≠ j) :
    Integrable (fun q : (ℝ × ℝ) × Space d => pressureP p a P H R b φ i j q.1.1 q.1.2 q.2)
      (((volume.restrict (Icc 0 (H*s))).prod (volume.restrict (Icc 0 1))).prod volume) := by
  obtain ⟨hw,hz,hh⟩ := pressureP_params_cont p a ha P H s hH hs b i j hij
  have h := pressure_original_product_integrable (μ:=volume.prod volume)
    (isCompact_Icc.prod isCompact_Icc) hR φ hφ hz hh hw
  rw [Measure.prod_restrict]
  simpa only [pressureP,pressure_chord_time _ _ _ _ (pressure_frameZ_time ..) (pressure_frameZ_time ..)] using h

theorem pressureP_slice_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s R : ℝ) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (τ : ℝ) :
    Integrable (fun q : ℝ × Space d => pressureP p a P H R b φ i j τ q.1 q.2)
      ((volume.restrict (Icc 0 1)).prod volume) := by
  have hz : ContinuousOn (fun u : ℝ => chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
      (Icc 0 1) := pressure_chord_cont continuousOn_id continuousOn_const continuousOn_const
  have hw : ContinuousOn (fun u : ℝ => pressureChordWeight p a H b i j τ u) (Icc 0 1) := by
    unfold pressureChordWeight
    exact continuousOn_const.mul (pressure_velocityWeight_cont.comp_continuousOn
      ((pressure_chord_cont continuousOn_id continuousOn_const continuousOn_const).sub continuousOn_const))
  have h := pressure_original_product_integrable (μ:=volume) isCompact_Icc hR φ hφ hz
    (continuousOn_const (c:=frameP a P H τ i j)) hw
  simpa only [pressureP,pressure_chord_time _ _ _ _ (pressure_frameZ_time ..) (pressure_frameZ_time ..)] using h

theorem pressureP_time_swap {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s R : ℝ) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (τ : ℝ) :
    (∫ y, ∫ u in Icc (0:ℝ) 1, pressureP p a P H R b φ i j τ u y) =
    ∫ u in Icc (0:ℝ) 1, ∫ y, pressureP p a P H R b φ i j τ u y := by
  have h := pressureP_slice_integrable p a P H s R hR b φ hφ i j τ
  exact (integral_prod_symm _ h).symm.trans (integral_prod _ h)

theorem pressureP_time_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (hij : i ≠ j) :
    IntegrableOn (fun τ => ∫ y, ∫ u in Icc (0:ℝ) 1,
      pressureP p a P H R b φ i j τ u y) (Icc 0 (H*s)) := by
  have h := (pressureP_product_integrable p a ha P H s R hH hs hR b φ hφ i j hij).integral_prod_left.integral_prod_left
  apply h.congr
  filter_upwards with τ
  exact (pressureP_time_swap p a P H s R hR b φ hφ i j τ).symm

theorem pressure_translated_chord_integral {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (hij : i ≠ j) (y : Space d) :
    (∫ q : ℝ × ℝ, pressureChordWeight p a H b i j q.1 q.2 *
        quad φ (chord q.2 (frameZ a P H q.1 b i) (frameZ a P H q.1 b j)+spaceTimeVector 0 y)
          (frameP a P H q.1 i j) ∂((volume.restrict (Icc 0 (H*s))).prod (volume.restrict (Icc 0 1)))) =
      ∫ τ in Icc 0 (H*s), pressureTerm p a P H τ b (fun q => φ (q+spaceTimeVector 0 y)) i j := by
  obtain ⟨hw,hz,hh⟩ := pressureP_params_cont p a ha P H s hH hs b i j hij
  have hc := hw.mul ((pressure_quad_cont φ hφ).comp_continuousOn
    ((hz.add (continuousOn_const (c:=spaceTimeVector 0 y))).prodMk hh))
  have hi := hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (μ:=volume.prod volume)
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  change Integrable (fun q : ℝ × ℝ => pressureChordWeight p a H b i j q.1 q.2 *
    quad φ (chord q.2 (frameZ a P H q.1 b i) (frameZ a P H q.1 b j)+spaceTimeVector 0 y)
      (frameP a P H q.1 i j)) ((volume.restrict (Icc 0 (H*s))).prod (volume.restrict (Icc 0 1))) at hi
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with τ
  unfold pressureTerm pressureChordWeight
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [pressure_translate_quad φ hφ]
  ring

theorem pressureP_action {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (hij : i ≠ j) :
    (∫ τ in Icc 0 (H*s), ∫ y, ∫ u in Icc (0:ℝ) 1,
      pressureP p a P H R b φ i j τ u y) =
      ∫ y, spatialKernel R y * ∫ τ in Icc 0 (H*s),
        pressureTerm p a P H τ b (fun q => φ (q+spaceTimeVector 0 y)) i j := by
  obtain ⟨hw,hz,hh⟩ := pressureP_params_cont p a ha P H s hH hs b i j hij
  have h := pressure_smear_swap (μ:=volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
    hR φ hφ hz hh hw
  rw [← Measure.prod_restrict] at h
  have hI := (pressureP_product_integrable p a ha P H s R hH hs hR b φ hφ i j hij).integral_prod_left
  simp only [pressure_chord_time _ _ _ _ (pressure_frameZ_time ..) (pressure_frameZ_time ..)] at h
  change (∫ q : ℝ × ℝ, ∫ y, pressureP p a P H R b φ i j q.1 q.2 y
      ∂volume ∂((volume.restrict (Icc 0 (H*s))).prod (volume.restrict (Icc 0 1)))) = _ at h
  rw [integral_prod _ hI] at h
  calc
    _ = ∫ τ in Icc 0 (H*s), ∫ u in Icc (0:ℝ) 1, ∫ y,
        pressureP p a P H R b φ i j τ u y := by
      apply integral_congr_ae
      filter_upwards with τ
      exact pressureP_time_swap p a P H s R hR b φ hφ i j τ
    _ = _ := by
      rw [h]
      apply integral_congr_ae
      filter_upwards with y
      congr 1
      simp_rw [pressure_translate_quad φ hφ]
      exact pressure_translated_chord_integral p a ha P H s hH hs b φ hφ i j hij y

theorem pressureP_translated_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (hij : i ≠ j) :
    Integrable (fun y => spatialKernel R y * ∫ τ in Icc 0 (H*s),
      pressureTerm p a P H τ b (fun q => φ (q+spaceTimeVector 0 y)) i j) := by
  obtain ⟨hw,hz,hh⟩ := pressureP_params_cont p a ha P H s hH hs b i j hij
  have hi := (pressure_translated_product_integrable (μ:=volume.prod volume)
    (isCompact_Icc.prod isCompact_Icc) hR φ hφ hz hh hw).integral_prod_right
  rw [← Measure.prod_restrict] at hi
  apply hi.congr
  filter_upwards with y
  rw [← pressure_translated_chord_integral p a ha P H s hH hs b φ hφ i j hij y,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  ring

end RepulsiveChaos
