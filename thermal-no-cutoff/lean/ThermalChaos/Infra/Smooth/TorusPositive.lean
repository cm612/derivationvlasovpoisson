module

public import ThermalChaos.Infra.Smooth.Mfun
public import ThermalChaos.Infra.Torus.Green
public import ThermalChaos.Infra.Torus.Identity

/-!
# GF task 2: positivity of the torus form `∫_cell ∫_cell G(x-y) M(x) M(y)`

Route: `U(x) = ∫_cell G(y) M(x-y) dy` is smooth and periodic (`gftU_contDiff`, `gftU_periodic`),
`∫_cell G(x-y) M(y) dy = U(x)` (`gft_cell_shift`), `-ΔU = 4π M` (Poisson, from the `distribution` clause of
`TorusGreenSpec`), and the energy identity `∫_cell U(-ΔU) = ∫_cell |∇U|² ≥ 0` (`gb_periodic_green_second`
with `u = 1`, `φ = U²`).  The directional derivative of parametric integrals is obtained from
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` along lines.
-/

@[expose] public section

namespace ThermalChaos.GreenProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal ContDiff

theorem gft_lattice_neg {k : Pos} (hk : k ∈ lattice) : -k ∈ lattice := by
  intro i
  obtain ⟨n, hn⟩ := hk i
  exact ⟨-n, by simp [hn]⟩

/-- A continuous periodic function is bounded. -/
theorem gft_bdd_cont_periodic {F : Pos → ℝ} (hc : Continuous F) (hp : Periodic F) :
    ∃ C, ∀ x, ‖F x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Pos) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  set y := wrapVec x with hy_def
  have hy : y ∈ cell := wrapVec_mem_cell x
  have hlat : x - y ∈ lattice := by
    intro i
    refine ⟨⌊x i⌋, ?_⟩
    simp [hy_def, wrapVec]
  have hxy : F x = F y := by
    have := hp y (x - y) hlat
    rwa [show y + (x - y) = x by abel] at this
  rw [hxy]
  exact hC y (by simpa [Metric.mem_closedBall, dist_zero_right] using gfp_cell_norm_le hy)

theorem gft_integrableOn_cell {F : Pos → ℝ} (hc : Continuous F) (hp : Periodic F) :
    IntegrableOn F cell := by
  obtain ⟨C, hC⟩ := gft_bdd_cont_periodic hc hp
  exact gfp_integrableOn_cell hc ⟨C, hC⟩

theorem gft_measurableSet_cell : MeasurableSet cell := Torus.unitCell_measurable

/-- The kernel convolution against a periodic function, written over the cell. -/
theorem gft_cell_shift {M : Pos → ℝ} (hM : Continuous M) (hp : Periodic M) (x : Pos) :
    ∫ y in cell, torusGreen (x - y) * M y = ∫ y in cell, torusGreen y * M (x - y) := by
  set F : Pos → ℝ := fun z => torusGreen z * M (x - z) with hFdef
  have hFp : Periodic F := by
    intro z k hk
    simp only [hFdef]
    rw [gb_torusGreen_spec.periodic z k hk, show x - (z + k) = (x - z) + (-k) by abel,
      hp (x - z) (-k) (gft_lattice_neg hk)]
  have hFi : IntegrableOn F cell := by
    obtain ⟨C, hC⟩ := gft_bdd_cont_periodic hM hp
    exact Integrable.mul_bdd gb_torusGreen_spec.integrable_cell
      (hM.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun z => hC _)
  have h := gc_cell_translate hFp hFi x
  have h2 : ∫ y : Position .torus, F (x - y.val) ∂(positionMeasure .torus)
      = ∫ y in cell, F (x - y) :=
    integral_subtype_comap gft_measurableSet_cell (fun y => F (x - y))
  have h4 : ∫ y in cell, F (x - y) = ∫ y in cell, F y := h2.symm.trans h
  calc ∫ y in cell, torusGreen (x - y) * M y = ∫ y in cell, F (x - y) := by
        simp only [hFdef, sub_sub_cancel]
    _ = ∫ y in cell, F y := h4
    _ = ∫ y in cell, torusGreen y * M (x - y) := rfl

/-- The smoothed Coulomb potential `U(x) = ∫_cell G(y) M(x - y) dy`. -/
noncomputable def gftU (M : Pos → ℝ) (x : Pos) : ℝ := ∫ y in cell, torusGreen y * M (x - y)

/-- Continuous functions are integrable on the cell. -/
theorem gft_integrableOn_cont {F : Pos → ℝ} (hc : Continuous F) : IntegrableOn F cell := by
  have hK : IntegrableOn F (Metric.closedBall (0 : Pos) 2) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : Pos) 2) hc.continuousOn
  refine hK.mono_set fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact gfp_cell_norm_le hy

/-- Reflection-invariance of the cell integral of a periodic function. -/
theorem gft_cell_reflect {F : Pos → ℝ} (hF : Periodic F) (hc : Continuous F) (x : Pos) :
    ∫ y in cell, F (x - y) = ∫ y in cell, F y := by
  have h : ∫ y : Position .torus, F (x - y.val) ∂(positionMeasure .torus) = ∫ y in cell, F y :=
    gc_cell_translate hF (gft_integrableOn_cont hc) x
  have h2 : ∫ y : Position .torus, F (x - y.val) ∂(positionMeasure .torus)
      = ∫ y in cell, F (x - y) :=
    integral_subtype_comap gft_measurableSet_cell (fun y => F (x - y))
  rw [← h2]
  exact h

/-- Derivative of `y ↦ g (c + s • y)`. -/
theorem gft_fderiv_affine {g : Pos → ℝ} (hg : Differentiable ℝ g) (c : Pos) (s : ℝ) (x e : Pos) :
    fderiv ℝ (fun y => g (c + s • y)) x e = s * fderiv ℝ g (c + s • x) e := by
  have hT : HasFDerivAt (fun y : Pos => c + s • y) (s • ContinuousLinearMap.id ℝ Pos) x :=
    ((hasFDerivAt_id x).const_smul s).const_add c
  have h2 := (hg (c + s • x)).hasFDerivAt.comp x hT
  show (fderiv ℝ (g ∘ fun y => c + s • y) x) e = s * fderiv ℝ g (c + s • x) e
  rw [h2.fderiv]
  simp [smul_eq_mul]

/-- Laplacian under an affine change of variables `y ↦ c + s • y` with `s * s = 1`. -/
theorem gft_laplacian_affine {h : Pos → ℝ} (hh : ContDiff ℝ 2 h) (c : Pos) (s : ℝ) (hs : s * s = 1)
    (x : Pos) : laplacian (fun y => h (c + s • y)) x = laplacian h (c + s • x) := by
  have hd : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hdi : ∀ i : Fin 3, Differentiable ℝ (fun z => fderiv ℝ h z (EuclideanSpace.single i 1)) :=
    fun i => ((hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgi := hdi i
  have e1 : (fun y => fderiv ℝ (fun z => h (c + s • z)) y (EuclideanSpace.single i 1))
      = fun y => s * (fun z => fderiv ℝ h z (EuclideanSpace.single i 1)) (c + s • y) := by
    funext y
    exact gft_fderiv_affine hd c s y _
  rw [e1]
  have hA : DifferentiableAt ℝ (fun y => (fun z => fderiv ℝ h z (EuclideanSpace.single i 1))
      (c + s • y)) x := (hgi (c + s • x)).comp x
        ((differentiableAt_const c).add (differentiableAt_id.const_smul s))
  have hsm : ∀ (L : Pos →L[ℝ] ℝ) (v : Pos), (s • L) v = s * L v := fun L v => rfl
  rw [fderiv_const_mul hA s, hsm,
    gft_fderiv_affine hgi c s x _, ← mul_assoc, hs, one_mul]

theorem gft_lap_cont {φ : Pos → ℝ} (hφ : ContDiff ℝ 2 φ) : Continuous (laplacian φ) := by
  unfold laplacian
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : ContDiff ℝ 1 (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem gft_lap_periodic {φ : Pos → ℝ} (hφ : ContDiff ℝ 2 φ) (hp : Periodic φ) :
    Periodic (laplacian φ) := by
  intro x k hk
  have e : (fun y => φ (k + (1:ℝ) • y)) = φ := funext fun y => by
    rw [one_smul, add_comm]
    exact hp y k hk
  have h := gft_laplacian_affine hφ k 1 (by norm_num) x
  rw [e] at h
  show laplacian φ (x + k) = laplacian φ x
  rw [h, one_smul, add_comm]

/-- Laplacian of the reflected function `y ↦ M (x - y)`. -/
theorem gft_lap_refl {M : Pos → ℝ} (hM2 : ContDiff ℝ 2 M) (x v : Pos) :
    laplacian (fun y => M (x - y)) v = laplacian M (x - v) := by
  have e : (fun y => M (x - y)) = fun y => M (x + (-1:ℝ) • y) := by
    funext y
    rw [neg_one_smul, sub_eq_add_neg]
  rw [e, gft_laplacian_affine hM2 x (-1) (by norm_num) v, neg_one_smul, sub_eq_add_neg]

/-- Laplacian of the translated function `y ↦ M (y - v)`. -/
theorem gft_lap_trans {M : Pos → ℝ} (hM2 : ContDiff ℝ 2 M) (v x : Pos) :
    laplacian (fun y => M (y - v)) x = laplacian M (x - v) := by
  have e : (fun y => M (y - v)) = fun y => M (-v + (1:ℝ) • y) := by
    funext y
    rw [one_smul, neg_add_eq_sub]
  rw [e, gft_laplacian_affine hM2 (-v) 1 (by norm_num) x, one_smul, neg_add_eq_sub]

/-- Green's identity for `M (· - v)` against a smooth periodic `φ`. -/
theorem gft_green_shift {M φ : Pos → ℝ} (hM : ContDiff ℝ (⊤ : ℕ∞) M) (hp : Periodic M)
    (hφ : ContDiff ℝ 2 φ) (hφp : Periodic φ) (v : Pos) :
    ∫ x in cell, M (x - v) * (-laplacian φ x) = ∫ x in cell, φ x * (-laplacian M (x - v)) := by
  have hM2 : ContDiff ℝ 2 M := hM.of_le (by simp)
  have hu : ContDiff ℝ 2 (fun x => M (x - v)) := hM2.comp (contDiff_id.sub contDiff_const)
  have hup : Periodic (fun x => M (x - v)) := by
    intro x k hk
    show M (x + k - v) = M (x - v)
    rw [show x + k - v = (x - v) + k by abel, hp _ k hk]
  have hG := gb_periodic_green_second hu hφ hup hφp
  simp only [gft_lap_trans hM2] at hG
  have hac : IntegrableOn (fun x => M (x - v) * laplacian φ x) cell :=
    gft_integrableOn_cont ((hM.continuous.comp (continuous_id.sub continuous_const)).mul
      (gft_lap_cont hφ))
  have hbc : IntegrableOn (fun x => φ x * laplacian M (x - v)) cell :=
    gft_integrableOn_cont (hφ.continuous.mul ((gft_lap_cont hM2).comp (continuous_id.sub continuous_const)))
  rw [integral_sub hac hbc] at hG
  simp only [mul_neg, integral_neg]
  linarith

/-- The Poisson identity for `U`: the distribution clause at `v ↦ M (x - v)`. -/
theorem gft_dist' {M : Pos → ℝ} (hM : ContDiff ℝ (⊤ : ℕ∞) M) (hp : Periodic M)
    (h0 : ∫ x in cell, M x = 0) (x : Pos) :
    ∫ v in cell, torusGreen v * (-laplacian M (x - v)) = 4 * Real.pi * M x := by
  have hM2 : ContDiff ℝ 2 M := hM.of_le (by simp)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun y => M (x - y)) := hM.comp (contDiff_const.sub contDiff_id)
  have hφp : Periodic (fun y => M (x - y)) := by
    intro v k hk
    show M (x - (v + k)) = M (x - v)
    rw [show x - (v + k) = (x - v) + (-k) by abel, hp (x - v) (-k) (gft_lattice_neg hk)]
  have hd := gb_torusGreen_spec.distribution (fun y => M (x - y)) hφ hφp
  simp only [gft_lap_refl hM2, sub_zero] at hd
  rw [gft_cell_reflect hp hM.continuous x, h0] at hd
  simp only [sub_zero] at hd
  exact hd

/-- Reflected test functions: the distribution clause of `TorusGreenSpec` at `v ↦ M (x - v)`. -/
theorem gft_dist {M : Pos → ℝ} (hM : ContDiff ℝ (⊤ : ℕ∞) M) (hp : Periodic M)
    (h0 : ∫ x in cell, M x = 0) (x : Pos) :
    ∫ v in cell, torusGreen v * (-laplacian (fun y => M (x - y)) v) = 4 * Real.pi * M x := by
  have hM2 : ContDiff ℝ 2 M := hM.of_le (by simp)
  simp only [gft_lap_refl hM2]
  exact gft_dist' hM hp h0 x

/-- Weak Poisson identity: `∫_cell U (-ΔΦ) = 4π ∫_cell Φ M` for smooth periodic `Φ`. -/
theorem gft_weak {M φ : Pos → ℝ} (hM : ContDiff ℝ (⊤ : ℕ∞) M) (hp : Periodic M)
    (h0 : ∫ x in cell, M x = 0) (hφ : ContDiff ℝ 2 φ) (hφp : Periodic φ) :
    ∫ x in cell, gftU M x * (-laplacian φ x) = 4 * Real.pi * ∫ x in cell, φ x * M x := by
  have hM2 : ContDiff ℝ 2 M := hM.of_le (by simp)
  have hMc : Continuous M := hM.continuous
  have hLφ : Continuous (laplacian φ) := gft_lap_cont hφ
  have hGi : Integrable torusGreen (volume.restrict cell) := gb_torusGreen_spec.integrable_cell
  obtain ⟨CM, hCM⟩ := gft_bdd_cont_periodic hMc hp
  obtain ⟨Cφ, hCφ⟩ := gft_bdd_cont_periodic hLφ (gft_lap_periodic hφ hφp)
  have hfin : IsFiniteMeasure (volume.restrict cell) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 gfp_cell_finite⟩
  have hA : ∀ x, gftU M x * (-laplacian φ x)
      = ∫ v in cell, torusGreen v * (M (x - v) * (-laplacian φ x)) := by
    intro x
    unfold gftU
    rw [← integral_mul_const]
    congr 1
    funext v
    ring
  simp only [hA]
  -- the product integrability of the kernels
  have hG1 : Integrable (fun p : Pos × Pos => torusGreen p.2)
      ((volume.restrict cell).prod (volume.restrict cell)) := hGi.comp_snd (volume.restrict cell)
  have hG2 : Integrable (fun p : Pos × Pos => torusGreen p.1)
      ((volume.restrict cell).prod (volume.restrict cell)) := hGi.comp_fst (volume.restrict cell)
  have hbd1 : ∀ p : Pos × Pos, ‖M (p.1 - p.2) * (-laplacian φ p.1)‖ ≤ CM * Cφ := by
    intro p
    rw [norm_mul, norm_neg]
    exact mul_le_mul (hCM _) (hCφ _) (norm_nonneg _) (le_trans (norm_nonneg _) (hCM 0))
  have hprod1 : Integrable
      (fun p : Pos × Pos => torusGreen p.2 * (M (p.1 - p.2) * (-laplacian φ p.1)))
      ((volume.restrict cell).prod (volume.restrict cell)) :=
    Integrable.mul_bdd hG1
      ((hMc.comp (continuous_fst.sub continuous_snd)).mul
        (hLφ.comp continuous_fst).neg).aestronglyMeasurable
      (ae_of_all _ hbd1)
  obtain ⟨Cφ0, hCφ0⟩ := gft_bdd_cont_periodic hφ.continuous hφp
  obtain ⟨CLM, hCLM⟩ := gft_bdd_cont_periodic (gft_lap_cont hM2) (gft_lap_periodic hM2 hp)
  have hbd2 : ∀ p : Pos × Pos, ‖φ p.2 * (-laplacian M (p.2 - p.1))‖ ≤ Cφ0 * CLM := by
    intro p
    rw [norm_mul, norm_neg]
    exact mul_le_mul (hCφ0 _) (hCLM _) (norm_nonneg _) (le_trans (norm_nonneg _) (hCφ0 0))
  have hprod2 : Integrable
      (fun p : Pos × Pos => torusGreen p.1 * (φ p.2 * (-laplacian M (p.2 - p.1))))
      ((volume.restrict cell).prod (volume.restrict cell)) :=
    Integrable.mul_bdd hG2
      ((hφ.continuous.comp continuous_snd).mul
        ((gft_lap_cont hM2).comp (continuous_snd.sub continuous_fst)).neg).aestronglyMeasurable
      (ae_of_all _ hbd2)
  rw [integral_integral_swap hprod1]
  have hB : ∀ v, ∫ x in cell, torusGreen v * (M (x - v) * (-laplacian φ x))
      = torusGreen v * ∫ x in cell, φ x * (-laplacian M (x - v)) := by
    intro v
    rw [integral_const_mul, gft_green_shift hM hp hφ hφp v]
  simp only [hB]
  simp only [← integral_const_mul]
  rw [integral_integral_swap (μ := volume.restrict cell) (ν := volume.restrict cell)
    (f := fun v x => torusGreen v * (φ x * (-laplacian M (x - v)))) hprod2]
  have hC : ∀ x, ∫ v in cell, torusGreen v * (φ x * (-laplacian M (x - v)))
      = φ x * (4 * Real.pi * M x) := by
    intro x
    have e : ∀ v, torusGreen v * (φ x * (-laplacian M (x - v)))
        = φ x * (torusGreen v * (-laplacian M (x - v))) := fun v => by ring
    simp only [e]
    rw [integral_const_mul, gft_dist' hM hp h0 x]
  simp only [hC]
  congr 1
  funext x
  ring

/-- `U` is smooth and periodic (parametric integral of the translate). -/
theorem gftU_contDiff {M : Pos → ℝ} (hM : ContDiff ℝ (⊤ : ℕ∞) M) (hp : Periodic M) :
    ContDiff ℝ (⊤ : ℕ∞) (gftU M) :=
  gfp_contDiff_wavg (volume.restrict cell) torusGreen gb_torusGreen_spec.integrable_cell
    gb_torusGreen_spec.measurable.aestronglyMeasurable id measurable_id M hM
    (gfp_iter_bdd_periodic hM hp)

theorem gftU_periodic {M : Pos → ℝ} (hM : ContDiff ℝ (⊤ : ℕ∞) M) (hp : Periodic M) :
    Periodic (gftU M) := by
  intro x k hk
  show ∫ y in cell, torusGreen y * M (x + k - y) = ∫ y in cell, torusGreen y * M (x - y)
  congr 1
  funext y
  rw [show x + k - y = (x - y) + k by abel, hp _ k hk]

/-- Laplacian of the square: `Δ(U²) = 2 U ΔU + 2 |∇U|²`. -/
theorem gft_lap_sq {U : Pos → ℝ} (hU : ContDiff ℝ 2 U) (x : Pos) :
    laplacian (fun y => U y ^ 2) x = 2 * (U x * laplacian U x)
      + 2 * ∑ i : Fin 3, (fderiv ℝ U x (EuclideanSpace.single i 1)) ^ 2 := by
  have hd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hsq : ∀ y e, fderiv ℝ (fun z => U z ^ 2) y e = 2 * U y * fderiv ℝ U y e := by
    intro y e
    have h1 : (fun z => U z ^ 2) = fun z => U z * U z := by
      funext z
      ring
    have hm : HasFDerivAt (fun z => U z * U z) (U y • fderiv ℝ U y + U y • fderiv ℝ U y) y :=
      ((hd y).hasFDerivAt).mul ((hd y).hasFDerivAt)
    rw [h1, hm.fderiv]
    show U y * fderiv ℝ U y e + U y * fderiv ℝ U y e = _
    ring
  have key : ∀ i : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ (fun z => U z ^ 2) y (EuclideanSpace.single i 1))  x
        (EuclideanSpace.single i 1)
      = 2 * U x * fderiv ℝ (fun y => fderiv ℝ U y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)
        + 2 * (fderiv ℝ U x (EuclideanSpace.single i 1)) ^ 2 := by
    intro i
    have hgi : Differentiable ℝ (fun z => fderiv ℝ U z (EuclideanSpace.single i 1)) :=
      fun y => ((hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
        |>.differentiable (by norm_num)) y
    have e1 : (fun y => fderiv ℝ (fun z => U z ^ 2) y (EuclideanSpace.single i 1))
        = fun y => (2 * U y) * (fun z => fderiv ℝ U z (EuclideanSpace.single i 1)) y :=
      funext fun y => by rw [hsq]
    have hA : DifferentiableAt ℝ (fun y => 2 * U y) x := (hd x).const_mul 2
    have hMul : HasFDerivAt (fun y => 2 * U y * (fun z => fderiv ℝ U z (EuclideanSpace.single i 1)) y)
        ((2 * U x) • fderiv ℝ (fun z => fderiv ℝ U z (EuclideanSpace.single i 1)) x
          + (fderiv ℝ U x (EuclideanSpace.single i 1)) • fderiv ℝ (fun y => 2 * U y) x) x :=
      hA.hasFDerivAt.mul (hgi x).hasFDerivAt
    rw [e1, hMul.fderiv, fderiv_const_mul (hd x) 2]
    show (2 * U x) * fderiv ℝ (fun y => fderiv ℝ U y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)
      + fderiv ℝ U x (EuclideanSpace.single i 1) * (2 * fderiv ℝ U x (EuclideanSpace.single i 1))
      = 2 * U x * fderiv ℝ (fun y => fderiv ℝ U y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)
        + 2 * (fderiv ℝ U x (EuclideanSpace.single i 1)) ^ 2
    ring
  unfold laplacian
  rw [Finset.sum_congr rfl (fun i _ => key i)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Energy identity: `∫_cell U (-ΔU) ≥ 0` for smooth periodic `U`. -/
theorem gft_energy {U : Pos → ℝ} (hU : ContDiff ℝ 2 U) (hp : Periodic U) :
    0 ≤ ∫ x in cell, U x * (-laplacian U x) := by
  have hsqC : ContDiff ℝ 2 (fun y => U y ^ 2) := hU.pow 2
  have hsqp : Periodic (fun y => U y ^ 2) := by
    intro x k hk
    show U (x + k) ^ 2 = U x ^ 2
    rw [hp x k hk]
  have hG := gb_periodic_green_second (u := fun _ => (1:ℝ)) (φ := fun y => U y ^ 2)
    contDiff_const hsqC (fun _ _ _ => rfl) hsqp
  have hc1 : ∀ x, laplacian (fun _ : Pos => (1:ℝ)) x = 0 := by
    intro x
    simp [laplacian]
  simp only [hc1, one_mul, mul_zero, sub_zero] at hG
  have hS : Continuous fun x => ∑ i : Fin 3, (fderiv ℝ U x (EuclideanSpace.single i 1)) ^ 2 := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hc : Continuous (fderiv ℝ U) := hU.continuous_fderiv (by norm_num)
    exact ((hc.clm_apply continuous_const)).pow 2
  have hUL : Continuous fun x => U x * laplacian U x :=
    hU.continuous.mul (gft_lap_cont hU)
  have hI : ∫ x in cell, laplacian (fun y => U y ^ 2) x
      = 2 * (∫ x in cell, U x * laplacian U x)
        + 2 * (∫ x in cell, ∑ i : Fin 3, (fderiv ℝ U x (EuclideanSpace.single i 1)) ^ 2) := by
    simp only [gft_lap_sq hU]
    rw [integral_add ((gft_integrableOn_cont hUL).const_mul 2)
      ((gft_integrableOn_cont hS).const_mul 2), integral_const_mul, integral_const_mul]
  have hpos : 0 ≤ ∫ x in cell, ∑ i : Fin 3, (fderiv ℝ U x (EuclideanSpace.single i 1)) ^ 2 :=
    setIntegral_nonneg gft_measurableSet_cell fun x _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [mul_neg, integral_neg]
  linarith

/-- GF2. Torus: `∫_cell ∫_cell G(x-y) M(x) M(y) ≥ 0` for smooth periodic `M` with `∫_cell M = 0`.
Route: `U(x) = ∫_cell G(y) M(x-y) dy` is smooth and periodic; `∫_cell G(x-y) M(y) dy = U(x)`; the weak Poisson
identity `∫_cell U(-ΔΦ) = 4π ∫_cell Φ M` with `Φ = U`; and the energy identity `∫_cell U(-ΔU) ≥ 0`. -/
theorem gf_torus_form_nonneg {M : Pos → ℝ} (hM : ContDiff ℝ (⊤ : ℕ∞) M) (hp : Periodic M)
    (h0 : ∫ x in cell, M x = 0) :
    0 ≤ ∫ x in cell, ∫ y in cell, torusGreen (x - y) * (M x * M y) := by
  have hU : ContDiff ℝ (⊤ : ℕ∞) (gftU M) := gftU_contDiff hM hp
  have hU2 : ContDiff ℝ 2 (gftU M) := hU.of_le (by simp)
  have hUp : Periodic (gftU M) := gftU_periodic hM hp
  have hw := gft_weak hM hp h0 hU2 hUp
  have hE := gft_energy hU2 hUp
  have h4 : (0:ℝ) < 4 * Real.pi := by positivity
  have hUM : 0 ≤ ∫ x in cell, gftU M x * M x :=
    (mul_nonneg_iff_of_pos_left h4).1 (hw ▸ hE)
  have hinner : ∀ x, ∫ y in cell, torusGreen (x - y) * (M x * M y) = M x * gftU M x := by
    intro x
    have e : ∀ y, torusGreen (x - y) * (M x * M y) = M x * (torusGreen (x - y) * M y) :=
      fun y => by ring
    simp only [e]
    rw [integral_const_mul, gft_cell_shift hM.continuous hp x]
    rfl
  simp only [hinner]
  have e2 : ∀ x, M x * gftU M x = gftU M x * M x := fun x => mul_comm _ _
  simp only [e2]
  exact hUM

end ThermalChaos.GreenProofs
