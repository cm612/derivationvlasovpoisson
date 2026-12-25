module
public import RepulsiveChaos.Stress.Pressure.Meas

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

noncomputable def pressureCoordinates (d : ℕ) : Space (d+1) ≃ᵐ ℝ × Space d :=
  (MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ))))

theorem pressureCoordinates_apply {d : ℕ} (z : Space (d+1)) :
    pressureCoordinates d z = (timeCoord z, spaceCoord z) := by
  rfl

theorem pressureCoordinates_symm_apply {d : ℕ} (q : ℝ × Space d) :
    (pressureCoordinates d).symm q = spaceTimeVector q.1 q.2 := by
  apply (pressureCoordinates d).injective
  rw [MeasurableEquiv.apply_symm_apply, pressureCoordinates_apply]
  apply Prod.ext
  · change q.1 = (spaceTimeVector q.1 q.2) 0
    rw [pressure_spaceTime_apply]
    rfl
  · ext i
    change q.2 i = (spaceTimeVector q.1 q.2) i.succ
    rw [pressure_spaceTime_apply]
    rfl

theorem pressureCoordinates_preserving (d : ℕ) :
    MeasurePreserving (pressureCoordinates d) := by
  unfold pressureCoordinates
  refine (PiLp.volume_preserving_ofLp _).trans ?_
  refine (volume_preserving_piFinSuccAbove _ 0).trans ?_
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp _)

theorem pressure_spacetime_integral {d : ℕ} (f : Space (d+1) → ℝ) :
    (∫ z, f z) = ∫ q : ℝ × Space d, f (spaceTimeVector q.1 q.2) := by
  have h := ((pressureCoordinates_preserving d).symm (pressureCoordinates d)).integral_comp
    (pressureCoordinates d).symm.measurableEmbedding f
  simpa only [pressureCoordinates_symm_apply] using h.symm

theorem pressure_translate_gradient {d : ℕ} (φ : Space d → ℝ)
    (hφ : Differentiable ℝ φ) (c z : Space d) :
    gradient (fun x => φ (x+c)) z = gradient φ (z+c) := by
  unfold gradient
  congr 1
  have h := fderiv_comp z (hφ (z+c))
    ((differentiable_id.add_const c) z)
  rw [fderiv_add_const, fderiv_id, ContinuousLinearMap.comp_id] at h
  exact h

theorem pressure_gradient_contDiff {d : ℕ} (φ : Space d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (gradient φ) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (Space d)).symm.toContinuousLinearEquiv.contDiff.comp
    (hφ.fderiv_right (by simp))

theorem pressure_translate_hessian {d : ℕ} (φ : Space d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (c z : Space d) :
    fderiv ℝ (gradient (fun x => φ (x+c))) z = fderiv ℝ (gradient φ) (z+c) := by
  have hgrad : gradient (fun x => φ (x+c)) = fun x => gradient φ (x+c) := by
    funext x
    exact pressure_translate_gradient φ (hφ.differentiable (by simp)) c x
  rw [hgrad]
  have h := fderiv_comp z ((pressure_gradient_contDiff φ hφ).differentiable (by simp) (z+c))
    ((differentiable_id.add_const c) z)
  rw [fderiv_add_const, fderiv_id, ContinuousLinearMap.comp_id] at h
  exact h

theorem pressure_translate_test {d : ℕ} (φ : Space d → ℝ) (hφ : AdmissibleTest φ)
    (c : Space d) : AdmissibleTest (fun x => φ (x+c)) := by
  refine ⟨⟨?_, ?_⟩, hφ.2.1.comp (contDiff_id.add contDiff_const), ?_⟩
  · have h := hφ.1.1.comp_affineMap (AffineMap.id ℝ (Space d) + AffineMap.const ℝ (Space d) c)
    simpa [Function.comp_def] using h
  · intro x y
    simpa [edist_add_right] using hφ.1.2 (x+c) (y+c)
  · obtain ⟨B,hB,hh⟩ := hφ.2.2
    refine ⟨B,hB,fun z => ?_⟩
    rw [pressure_translate_hessian φ hφ.2.1]
    exact hh _

theorem pressure_translate_quad {d : ℕ} (φ : Space d → ℝ)
    (hφ : AdmissibleTest φ) (c z h : Space d) :
    quad (fun x => φ (x+c)) z h = quad φ (z+c) h := by
  unfold quad
  rw [pressure_translate_hessian φ hφ.2.1]

theorem pressure_pairTrace_outer {d : ℕ} (φ : Space d → ℝ) (z h : Space d) :
    pairTrace (outerMatrix h) (hessianMatrix φ z) = quad φ z h := by
  let L := fderiv ℝ (gradient φ) z
  have hv : (∑ i, (h i) • EuclideanSpace.single i (1 : ℝ)) = h := by
    ext i
    simp [Pi.single_apply]
  have hL : L h = ∑ i, h i • L (EuclideanSpace.single i (1 : ℝ)) := by
    conv_lhs => rw [← hv]
    rw [map_sum]
    simp
  unfold pairTrace outerMatrix hessianMatrix mapMatrix quad
  change (∑ i, ∑ j, h i * h j * (L (EuclideanSpace.single i 1)) j) = inner ℝ (L h) h
  rw [hL, PiLp.inner_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pressure_pairTrace_add {d : ℕ} (M N A : Matrix (Fin d) (Fin d) ℝ) :
    pairTrace (M+N) A = pairTrace M A + pairTrace N A := by
  simp [pairTrace, add_mul, Finset.sum_add_distrib]

theorem pressure_pairTrace_smul {d : ℕ} (r : ℝ) (M A : Matrix (Fin d) (Fin d) ℝ) :
    pairTrace (r • M) A = r * pairTrace M A := by
  simp only [pairTrace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem pressure_pairTrace_sum {d : ℕ} {ι : Type*} (S : Finset ι)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    pairTrace (∑ i ∈ S, M i) A = ∑ i ∈ S, pairTrace (M i) A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pairTrace]
  | @insert i S hi ih => simp [Finset.sum_insert hi, pressure_pairTrace_add, ih]

theorem pressure_quad_cont {d : ℕ} (φ : Space d → ℝ) (hφ : AdmissibleTest φ) :
    Continuous (fun q : Space d × Space d => quad φ q.1 q.2) := by
  unfold quad
  have h := (pressure_gradient_contDiff φ hφ.2.1).fderiv_right (m := 0) (by simp)
  have h' : Continuous (fderiv ℝ (gradient φ)) := h.continuous
  fun_prop

theorem pressure_quad_abs_bound {d : ℕ} (φ : Space d → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hφ : ∀ x, ‖fderiv ℝ (gradient φ) x‖ ≤ B)
    (z h : Space d) : |quad φ z h| ≤ B*‖h‖^2 := by
  unfold quad
  calc
    _ ≤ ‖fderiv ℝ (gradient φ) z h‖ * ‖h‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖fderiv ℝ (gradient φ) z‖*‖h‖)*‖h‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ B*‖h‖^2 := by rw [pow_two, ← mul_assoc]; gcongr; exact hφ z

theorem pressure_swap_compact {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y] [SecondCountableTopology X]
    [SecondCountableTopology Y] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    {S : Set X} {K : Set Y} (hS : IsCompact S) (hK : IsCompact K)
    {f : X → Y → ℝ} (hf : ContinuousOn (Function.uncurry f) (S ×ˢ univ))
    (hzero : ∀ x ∈ S, ∀ y ∉ K, f x y = 0) :
    Integrable (Function.uncurry f) ((μ.restrict S).prod ν) ∧
      (∫ x in S, ∫ y, f x y ∂ν ∂μ) = ∫ y, ∫ x in S, f x y ∂μ ∂ν := by
  classical
  have hC : ContinuousOn (Function.uncurry f) (S ×ˢ K) := hf.mono (Set.prod_mono_right (subset_univ K))
  have hi := hC.integrableOn_compact (hS.prod hK) (μ := μ.prod ν)
  have hmeas : MeasurableSet (S ×ˢ K) := (hS.prod hK).measurableSet
  have hprod : Integrable ((S ×ˢ K).indicator (Function.uncurry f)) (μ.prod ν) :=
    (integrable_indicator_iff hmeas).2 hi
  have hres := hprod.mono_measure (Measure.restrict_le_self (s:=S ×ˢ (univ : Set Y)))
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hres
  have hEq : ((S ×ˢ K).indicator (Function.uncurry f)) =ᵐ[(μ.restrict S).prod ν]
      Function.uncurry f := by
    have he : ∀ᵐ p : X × Y ∂((μ.restrict S).prod ν), p.1 ∈ S := by
      apply (Measure.ae_prod_iff_ae_ae (hS.measurableSet.preimage measurable_fst)).2
      filter_upwards [ae_restrict_mem (μ := μ) hS.measurableSet] with x hx
      exact Filter.Eventually.of_forall fun _ => hx
    filter_upwards [he] with p hp
    by_cases hk : p.2 ∈ K
    · exact indicator_of_mem (show p ∈ S ×ˢ K from ⟨hp,hk⟩) _
    · rw [indicator_of_notMem (show p ∉ S ×ˢ K from fun h => hk h.2)]
      exact (hzero p.1 hp p.2 hk).symm
  have hI := hres.congr hEq
  exact ⟨hI,(integral_prod _ hI).symm.trans (integral_prod_symm _ hI)⟩

theorem pressure_spacetime_add {d : ℕ} (z : Space (d+1)) (y : Space d) :
    spaceTimeVector (timeCoord z) (spaceCoord z+y) = z + spaceTimeVector 0 y := by
  ext i
  rw [pressure_spaceTime_apply]
  cases i using Fin.cases
  · change timeCoord z = z 0 + spaceTimeVector 0 y 0
    rw [pressure_spaceTime_apply]
    simp [timeCoord]
  · rename_i i
    change (z i.succ + y i) = z i.succ + spaceTimeVector 0 y i.succ
    rw [pressure_spaceTime_apply]
    rfl

theorem pressure_kernel_shift {d : ℕ} (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ)
    (R : ℝ) (z h : Space (d+1)) :
    (∫ y : Space d, spatialKernel R (y-spaceCoord z) *
      quad φ (spaceTimeVector (timeCoord z) y) h) =
    ∫ y : Space d, spatialKernel R y *
      quad (fun q => φ (q+spaceTimeVector 0 y)) z h := by
  rw [← integral_add_right_eq_self _ (spaceCoord z)]
  apply integral_congr_ae
  filter_upwards with y
  rw [add_sub_cancel_right, add_comm y, pressure_spacetime_add, pressure_translate_quad φ hφ]

theorem pressure_kernel_zero_far {d : ℕ} {R : ℝ} (hR : 0 < R) {y : Space d}
    (hy : y ∉ Metric.closedBall 0 (5*R)) : spatialKernel R y = 0 := by
  unfold spatialKernel
  rw [pressure_bump_zero hR, zero_div]
  exact le_of_lt (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hy))

set_option maxHeartbeats 1500000 in
/-- Generic smeared translated action, on any compact parameter set; this applies
both to a single trajectory and to the product time × chord parameter. -/
theorem pressure_smear_swap {d : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {S : Set X} (hS : IsCompact S) {R : ℝ} (hR : 0 < R)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ)
    {z h : X → Space (d+1)} {w : X → ℝ}
    (hz : ContinuousOn z S) (hh : ContinuousOn h S) (hw : ContinuousOn w S) :
    (∫ x in S, ∫ y : Space d, w x * spatialKernel R (y-spaceCoord (z x)) *
      quad φ (spaceTimeVector (timeCoord (z x)) y) (h x) ∂volume ∂μ) =
    ∫ y : Space d, spatialKernel R y *
      (∫ x in S, w x * quad (fun q => φ (q+spaceTimeVector 0 y)) (z x) (h x) ∂μ) := by
  have hcont : ContinuousOn (Function.uncurry (fun (x : X) (y : Space d) =>
      w x * spatialKernel R y * quad φ (z x+spaceTimeVector 0 y) (h x))) (S ×ˢ univ) := by
    have hf : MapsTo (Prod.fst : X × Space d → X) (S ×ˢ univ) S := fun _ hp => hp.1
    have hframe : Continuous (fun y : Space d => spaceTimeVector 0 y) :=
      pressure_spaceTime_cont.comp (continuous_const.prodMk continuous_id)
    change ContinuousOn (fun q : X × Space d =>
      w q.1 * spatialKernel R q.2 * quad φ (z q.1+spaceTimeVector 0 q.2) (h q.1)) (S ×ˢ univ)
    have hpos : ContinuousOn (fun q : X × Space d => z q.1+spaceTimeVector 0 q.2) (S ×ˢ univ) :=
      (hz.comp continuous_fst.continuousOn hf).add (hframe.comp continuous_snd).continuousOn
    have hweight : ContinuousOn (fun q : X × Space d => w q.1) (S ×ˢ univ) :=
      hw.comp continuous_fst.continuousOn hf
    have hker : ContinuousOn (fun q : X × Space d => spatialKernel R q.2) (S ×ˢ univ) :=
      ((pressure_kernel_continuous R).comp continuous_snd).continuousOn
    have hh' : ContinuousOn (fun q : X × Space d => h q.1) (S ×ˢ univ) :=
      hh.comp continuous_fst.continuousOn hf
    have hquad : ContinuousOn (fun q : X × Space d => quad φ
        (z q.1+spaceTimeVector 0 q.2) (h q.1)) (S ×ˢ univ) :=
      (pressure_quad_cont φ hφ).comp_continuousOn (hpos.prodMk hh')
    exact (hweight.mul hker).mul hquad
  have hswap := (pressure_swap_compact (μ:=μ) (ν:=volume) hS
      (isCompact_closedBall (0 : Space d) (5*R)) hcont
      (fun x hx y hy => by rw [pressure_kernel_zero_far hR hy, mul_zero, zero_mul])).2
  calc
    _ = ∫ x in S, ∫ y : Space d, w x * spatialKernel R y *
        quad φ (z x+spaceTimeVector 0 y) (h x) ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      simp_rw [mul_assoc, integral_const_mul]
      rw [pressure_kernel_shift φ hφ]
      simp_rw [pressure_translate_quad φ hφ]
    _ = _ := by
      rw [hswap]
      apply integral_congr_ae
      filter_upwards with y
      simp_rw [pressure_translate_quad φ hφ, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring

end RepulsiveChaos
