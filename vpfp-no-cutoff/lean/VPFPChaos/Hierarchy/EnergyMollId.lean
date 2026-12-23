module

public import VPFPChaos.Hierarchy.EnergyStatic
public import VPFPChaos.Hierarchy.MollifyLim
public import VPFPChaos.Infra.Dynkin.Taylor

/-!
# Group E2, identities for the mollified density

Identities and bounds for the mollified density `G = φ_δ ⋆ g`, the transport field
`T(z) = (v_i, b_i(z))_i`, and the right-hand side `F_δ` of the weak energy inequality.
The main results are `Fdel_eq` (the identity for `F_δ`), `Tfield_hdiv` (the transport field is
divergence free), `Tfield_lipschitz`, and the uniform bounds `exists_bound_Fdel` and the joint
measurability lemmas.
-/


@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace VPFPChaos.Hierarchy

section convV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Scalar multiplication `(v, r) ↦ r • v` as a continuous bilinear map, with the vector first. -/
noncomputable def smulFlip (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    V →L[ℝ] ℝ →L[ℝ] V :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := V) : ℝ →L[ℝ] V →L[ℝ] V).flip

/-- Evaluation of `smulFlip` on a scalar and a vector. -/
theorem smulFlip_apply (v : V) (r : ℝ) : smulFlip V v r = r • v := by
  simp [smulFlip]

/-- A mollification is a convolution: `mollConv χ f = f ⋆ χ` with the scalar-vector pairing `smulFlip`. -/
theorem mollConv_eq_conv (χ : E → ℝ) (f : E → V) :
    mollConv χ f = convolution f χ (smulFlip V) volume := by
  funext z
  unfold mollConv convolution
  congr 1

/-- Derivative of a vector-valued mollification in a fixed direction, for a `C¹` kernel `χ`. -/
theorem fderiv_mollConv {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {f : E → V} (hf : LocallyIntegrable f volume) (z c : E) :
    fderiv ℝ (mollConv χ f) z c = mollConv (fun w => fderiv ℝ χ w c) f z := by
  rw [mollConv_eq_conv]
  have h := hχs.hasFDerivAt_convolution_right (smulFlip V) hf hχ z
  rw [h.fderiv, convolution_precompR_apply (smulFlip V) hf (hχs.fderiv ℝ) (hχ.continuous_fderiv (by norm_num)) z c]
  rw [mollConv_eq_conv]

/-- A mollification of a locally integrable function by a smooth compactly supported kernel is smooth. -/
theorem contDiff_mollConv {n : ℕ∞} {χ : E → ℝ} (hχ : ContDiff ℝ n χ) (hχs : HasCompactSupport χ)
    {f : E → V} (hf : LocallyIntegrable f volume) : ContDiff ℝ n (mollConv χ f) := by
  rw [mollConv_eq_conv]
  exact hχs.contDiff_convolution_right (smulFlip V) hf hχ

end convV

section shiftD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative of `y ↦ χ (z - y)` in a direction. -/
theorem fderiv_shift_gen {χ : E → ℝ} (hχ : Differentiable ℝ χ) (z y c : E) :
    fderiv ℝ (fun y' : E => χ (z - y')) y c = - fderiv ℝ χ (z - y) c := by
  have hsub : HasFDerivAt (fun y' : E => z - y') (-ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_sub z
  have h : HasFDerivAt (fun y' : E => χ (z - y'))
      ((fderiv ℝ χ (z - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
    (hχ (z - y)).hasFDerivAt.comp y hsub
  rw [h.fderiv]
  simp

/-- Second derivative of a shifted kernel. -/
theorem fderiv_fderiv_shift {χ : E → ℝ} (hχ : ContDiff ℝ 2 χ) (z y c c' : E) :
    fderiv ℝ (fun y' : E => fderiv ℝ (fun y'' : E => χ (z - y'')) y' c) y c'
      = fderiv ℝ (fun w : E => fderiv ℝ χ w c) (z - y) c' := by
  have e : (fun y' : E => fderiv ℝ (fun y'' : E => χ (z - y'')) y' c)
      = fun y' : E => -(fderiv ℝ χ (z - y') c) := by
    funext y'
    rw [fderiv_shift_gen (hχ.differentiable (by norm_num)) z y' c]
  have hD : DifferentiableAt ℝ (fun w : E => fderiv ℝ χ w c) (z - y) :=
    ((((hχ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)) (z - y))
  have hsub : HasFDerivAt (fun y' : E => z - y') (-ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_sub z
  have h : HasFDerivAt (fun y' : E => fderiv ℝ χ (z - y') c)
      ((fderiv ℝ (fun w : E => fderiv ℝ χ w c) (z - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
    hD.hasFDerivAt.comp y hsub
  have h2 : HasFDerivAt (fun y' : E => -(fderiv ℝ χ (z - y') c))
      (-((fderiv ℝ (fun w : E => fderiv ℝ χ w c) (z - y)).comp (-ContinuousLinearMap.id ℝ E))) y :=
    h.neg
  rw [e, h2.fderiv]
  simp

end shiftD

section lapShift

variable {k : ℕ}

/-- The slice Laplacian of a shifted kernel is a sum of second derivatives of the kernel. -/
theorem laplacian_shift_slice {χ : (Fin k → Phase) → ℝ} (hχ : ContDiff ℝ 2 χ)
    (z y : Fin k → Phase) (i : Fin k) :
    Laplacian.laplacian (fun v => χ (z - update y i ((y i).1, v))) (y i).2
      = ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ χ w (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
          (z - y) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  have hψ : ContDiff ℝ 2 (fun y' : Fin k → Phase => χ (z - y')) :=
    hχ.comp (contDiff_const.sub contDiff_id)
  have h := laplacian_slice_eq (fun y' : Fin k → Phase => χ (z - y')) hψ y i
  rw [h]
  exact Finset.sum_congr rfl fun j _ => fderiv_fderiv_shift hχ z y _ _

/-- The generator on a shifted kernel: the transport part is the derivative along `T`. -/
theorem genK_eq_fderiv_shift (σ : ℝ) {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (z : Fin k → Phase) (β : Fin k → Pos) :
    genK σ ψ z β = fderiv ℝ ψ z (fun i => ((z i).2, β i))
      + σ * ∑ i : Fin k, Laplacian.laplacian (fun v => ψ (update z i ((z i).1, v))) (z i).2 := by
  have h := sum_grad_eq_fderiv_field ψ (hψ.differentiable (by norm_num)) (fun _ => β) z
  rw [← h, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold genK
  exact Finset.sum_congr rfl fun i _ => by ring

end lapShift

section helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Real-valued derivative of a mollified function in a direction, as an integral. -/
theorem fderiv_mollConv_scalar {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {f : E → ℝ} (hf : LocallyIntegrable f volume) (z c : E) :
    fderiv ℝ (mollConv χ f) z c = ∫ y, fderiv ℝ χ (z - y) c * f y := by
  rw [fderiv_mollConv hχ hχs hf z c]
  unfold mollConv
  congr 1

/-- Second derivative of a mollified function, as an integral against second derivatives of the kernel. -/
theorem fderiv_fderiv_mollConv {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ)
    {f : E → ℝ} (hf : LocallyIntegrable f volume) (z c c' : E) :
    fderiv ℝ (fun y => fderiv ℝ (mollConv φ f) y c) z c'
      = ∫ y, fderiv ℝ (fun w => fderiv ℝ φ w c) (z - y) c' * f y := by
  have hχ : ContDiff ℝ 1 (fun w => fderiv ℝ φ w c) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hχs : HasCompactSupport (fun w => fderiv ℝ φ w c) := hφs.fderiv_apply ℝ c
  have e : (fun y => fderiv ℝ (mollConv φ f) y c) = mollConv (fun w => fderiv ℝ φ w c) f := by
    funext y
    exact fderiv_mollConv (hφ.of_le (by norm_num)) hφs hf y c
  rw [e, fderiv_mollConv_scalar hχ hχs hf z c']

/-- Integrability of a continuous compactly supported kernel times a bounded measurable function. -/
theorem integrable_mul_cont_bdd {g : E → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g)
    {h : E → ℝ} (hhm : Measurable h) {c : ℝ} (hhb : ∀ y, ‖h y‖ ≤ c) :
    Integrable (fun y => g y * h y) := by
  have h1 := ((hg.integrable_of_hasCompactSupport (μ := (volume : Measure E)) hgs)).bdd_mul hhm.aestronglyMeasurable
    (Eventually.of_forall hhb)
  exact h1.congr (Eventually.of_forall fun y => mul_comm _ _)

/-- Integrability of a continuous compactly supported kernel times a locally integrable function. -/
theorem integrable_mul_cont_loc {g : E → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g)
    {h : E → ℝ} (hh : LocallyIntegrable h volume) :
    Integrable (fun y => g y * h y) := by
  have h1 := hh.integrable_smul_left_of_hasCompactSupport hg hgs
  simpa [smul_eq_mul] using h1

end helpers

section flux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The inner product with a fixed vector commutes with the mollification. -/
theorem inner_mollConv_comm {φ : E → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    {J : E → W} (hJ : LocallyIntegrable J volume) (e : W) (y : E) :
    inner ℝ (mollConv φ J y) e = mollConv φ (fun y' => inner ℝ (J y') e) y := by
  unfold mollConv
  have hcont : Continuous (fun y' => φ (y - y')) := hφc.comp (continuous_const.sub continuous_id)
  have hcs : HasCompactSupport (fun y' => φ (y - y')) :=
    hφs.comp_homeomorph (Homeomorph.subLeft y)
  have hint : Integrable (fun y' => φ (y - y') • J y') :=
    hJ.integrable_smul_left_of_hasCompactSupport hcont hcs
  have h := ContinuousLinearMap.integral_comp_comm (innerSL ℝ e) hint
  simp only [innerSL_apply_apply] at h
  rw [real_inner_comm, ← h]
  congr 1
  funext y'
  rw [real_inner_smul_right, real_inner_comm, smul_eq_mul]

/-- A fixed-direction component of a locally integrable vector field is locally integrable. -/
theorem locallyIntegrable_inner_right {J : E → W} (hJ : LocallyIntegrable J volume) (e : W) :
    LocallyIntegrable (fun y => inner ℝ (J y) e) volume := by
  have key : (fun y => inner ℝ (J y) e) = (innerSL ℝ e) ∘ J := by
    funext y
    simp [real_inner_comm]
  rw [key]
  exact locallyIntegrableOn_univ.1 (ContinuousLinearMap.locallyIntegrableOn_comp (innerSL ℝ e)
    (locallyIntegrableOn_univ.2 hJ))

end flux

section fluxK

variable {k : ℕ}

/-- The slice gradient of a shifted kernel, paired with the basis of the velocity slot. -/
theorem inner_grad_shift_eq {φ : (Fin k → Phase) → ℝ} (hφ : ContDiff ℝ 1 φ) (z y : Fin k → Phase)
    (i : Fin k) (W' : Pos) :
    inner ℝ W' (gradient (fun v => φ (z - update y i ((y i).1, v))) (y i).2)
      = - fderiv ℝ φ (z - y) (linV i W') := by
  have hF : DifferentiableAt ℝ (fun y' : Fin k → Phase => φ (z - y')) y :=
    ((hφ.differentiable (by norm_num)) (z - y)).comp y ((differentiableAt_const z).sub differentiableAt_id)
  have h := inner_gradient_slice_v (fun y' : Fin k → Phase => φ (z - y')) y i W' hF
  rw [h, fderiv_shift_gen (hφ.differentiable (by norm_num)) z y]

/-- Pointwise expansion of the velocity-flux integrand in an orthonormal basis. -/
theorem inner_flux_expand {φ : (Fin k → Phase) → ℝ} (hφ : ContDiff ℝ 1 φ) (z y : Fin k → Phase)
    (i : Fin k) (Jv : Pos) :
    inner ℝ Jv (gradient (fun v => φ (z - update y i ((y i).1, v))) (y i).2)
      = ∑ j : Fin 3, inner ℝ Jv (EuclideanSpace.basisFun (Fin 3) ℝ j)
          * (- fderiv ℝ φ (z - y) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) := by
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, inner_grad_shift_eq hφ z y i]

end fluxK

section kernels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Continuity of `y ↦ Dφ(z - y) (v y)` for a `C¹` kernel and continuous `v`. -/
theorem continuous_kernel_apply {φ : E → ℝ} (hφ1 : ContDiff ℝ 1 φ) (z : E) {v : E → E}
    (hv : Continuous v) : Continuous (fun y => fderiv ℝ φ (z - y) (v y)) := by
  have hD : Continuous (fderiv ℝ φ) := hφ1.continuous_fderiv (by norm_num)
  exact (hD.comp (continuous_const.sub continuous_id)).clm_apply hv

/-- Compact support of `y ↦ Dφ(z - y) (v y)` for a compactly supported kernel. -/
theorem hasCompactSupport_kernel_apply {φ : E → ℝ} (hφs : HasCompactSupport φ) (z : E) (v : E → E) :
    HasCompactSupport (fun y => fderiv ℝ φ (z - y) (v y)) := by
  obtain ⟨R, hR⟩ := (hφs.fderiv ℝ).isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall z R) fun y hy => ?_
  have hnot : z - y ∉ tsupport (fderiv ℝ φ) := fun hmem => by
    have h1 := hR hmem
    rw [mem_closedBall, dist_zero_right] at h1
    apply hy
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact h1
  simp [image_eq_zero_of_notMem_tsupport hnot]

end kernels

section kernelsK

variable {k : ℕ}

/-- Continuity and compact support of the second derivative kernel. -/
theorem second_kernel_props {φ : (Fin k → Phase) → ℝ} (hφ2 : ContDiff ℝ 2 φ)
    (hφs : HasCompactSupport φ) (z c c' : Fin k → Phase) :
    Continuous (fun y => fderiv ℝ (fun w => fderiv ℝ φ w c) (z - y) c') ∧
      HasCompactSupport (fun y => fderiv ℝ (fun w => fderiv ℝ φ w c) (z - y) c') := by
  have hχ : ContDiff ℝ 1 (fun w => fderiv ℝ φ w c) :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hχs : HasCompactSupport (fun w => fderiv ℝ φ w c) := hφs.fderiv_apply ℝ c
  exact ⟨continuous_kernel_apply hχ z continuous_const, hasCompactSupport_kernel_apply hχs z (fun _ => c')⟩

/-- The generator on a shifted kernel, written with the first and second derivatives of `φ`. -/
theorem genK_shift (σ : ℝ) {φ : (Fin k → Phase) → ℝ} (hφ : ContDiff ℝ 2 φ) (z y : Fin k → Phase)
    (β : Fin k → Pos) :
    genK σ (fun y' => φ (z - y')) y β = - fderiv ℝ φ (z - y) (fun i => ((y i).2, β i))
      + σ * ∑ i : Fin k, ∑ j : Fin 3,
          fderiv ℝ (fun w => fderiv ℝ φ w (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
            (z - y) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  have hψ : ContDiff ℝ 2 (fun y' : Fin k → Phase => φ (z - y')) :=
    hφ.comp (contDiff_const.sub contDiff_id)
  have hL : ∑ i : Fin k, Laplacian.laplacian (fun v => (fun y' : Fin k → Phase => φ (z - y'))
      (update y i ((y i).1, v))) (y i).2
      = ∑ i : Fin k, ∑ j : Fin 3,
          fderiv ℝ (fun w => fderiv ℝ φ w (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
            (z - y) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
    Finset.sum_congr rfl fun i _ => laplacian_shift_slice hφ z y i
  rw [genK_eq_fderiv_shift σ hψ y β, fderiv_shift_gen (hφ.differentiable (by norm_num)) z y, hL]

end kernelsK

section fluxTerm

variable {k : ℕ}

/-- One velocity-flux term: the integral against the kernel equals minus a derivative of the
mollified flux component. -/
theorem flux_term_eq {φ : (Fin k → Phase) → ℝ} (hφ1 : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (z : Fin k → Phase) (i : Fin k) (c : Pos) {Jf : (Fin k → Phase) → Pos}
    (hJ : LocallyIntegrable Jf volume) :
    ∫ y, inner ℝ (Jf y) c * (- fderiv ℝ φ (z - y) (linV i c))
      = - fderiv ℝ (fun y => inner ℝ (mollConv φ Jf y) c) z (linV i c) := by
  have hloc := locallyIntegrable_inner_right hJ c
  have e : (fun y => inner ℝ (mollConv φ Jf y) c) = mollConv φ (fun y' => inner ℝ (Jf y') c) :=
    funext fun y => inner_mollConv_comm hφ1.continuous hφs hJ c y
  rw [e, fderiv_mollConv_scalar hφ1 hφs hloc z (linV i c)]
  rw [← integral_neg]
  congr 1
  funext y
  ring

/-- The velocity flux of the `i`-th particle, integrated against `y ↦ φ(z - y)`. -/
theorem flux_integral_eq {φ : (Fin k → Phase) → ℝ} (hφ1 : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (z : Fin k → Phase) (i : Fin k) {Jf : (Fin k → Phase) → Pos}
    (hJ : LocallyIntegrable Jf volume) :
    ∫ y, inner ℝ (Jf y) (gradient (fun v => φ (z - update y i ((y i).1, v))) (y i).2)
      = - ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv φ Jf y) (EuclideanSpace.basisFun (Fin 3) ℝ j))
          z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  simp_rw [inner_flux_expand hφ1 z _ i]
  have hint : ∀ j : Fin 3, Integrable (fun y => inner ℝ (Jf y) (EuclideanSpace.basisFun (Fin 3) ℝ j)
      * (- fderiv ℝ φ (z - y) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))) := by
    intro j
    have h1 := integrable_mul_cont_loc (g := fun y => - fderiv ℝ φ (z - y) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
      (continuous_kernel_apply hφ1 z continuous_const).neg
      (hasCompactSupport_kernel_apply hφs z (fun _ => linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))).neg
      (locallyIntegrable_inner_right hJ (EuclideanSpace.basisFun (Fin 3) ℝ j))
    exact h1.congr (Eventually.of_forall fun y => mul_comm _ _)
  rw [integral_finsetSum _ (fun j _ => hint j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => flux_term_eq hφ1 hφs z i _ hJ

end fluxTerm


section defsF

variable {k : ℕ}

/-- The transport field `T(z) = (v_i, b_i(z))_i`. -/
noncomputable def Tfield (b : (Fin k → Phase) → Fin k → Pos) (z : Fin k → Phase) : Fin k → Phase :=
  fun i => ((z i).2, b z i)

/-- The right-hand side of the weak inequality tested with `y ↦ φ_δ(z - y)`. -/
noncomputable def Fdel (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos) (Wf : (Fin k → Phase) → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (f : (Fin k → Phase) → ℝ) (J : Fin k → (Fin k → Phase) → Pos) (z : Fin k → Phase) : ℝ :=
  (∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y) - Wf y * mollifier δ hδ (z - y)) * f y)
    + ∑ i : Fin k, ∫ y, inner ℝ (J i y)
        (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)

end defsF

section core

variable {k : ℕ}

/-- The identity for `F_δ` for a general smooth compactly supported kernel `φ`. -/
theorem Fdel_core (σ : ℝ) {Lb : ℝ≥0} (b : (Fin k → Phase) → Fin k → Pos) (hb : LipschitzWith Lb b)
    (φ : (Fin k → Phase) → ℝ) (hφ2 : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ)
    (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf) {CW : ℝ} (hW0 : ∀ z, 0 ≤ Wf z)
    (hWb : ∀ z, Wf z ≤ CW)
    {f : (Fin k → Phase) → ℝ} (hfm : Measurable f) {Cg : ℝ} (hfb : ∀ z, |f z| ≤ Cg)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (hfs : ∀ z, z ∉ 𝒦 → f z = 0)
    {J : Fin k → (Fin k → Phase) → Pos} (hJ : ∀ i, LocallyIntegrable (J i) volume)
    (z : Fin k → Phase) :
    (∫ y, (genK σ (fun y' : Fin k → Phase => φ (z - y')) y (b y) - Wf y * φ (z - y)) * f y)
      + ∑ i : Fin k, ∫ y, inner ℝ (J i y)
          (gradient (fun v => φ (z - Function.update y i ((y i).1, v))) (y i).2)
    = σ * (∑ i : Fin k, Laplacian.laplacian (fun v => mollConv φ f (update z i ((z i).1, v))) (z i).2)
      - (∑ i : Fin k, (inner ℝ (z i).2 (gradient (fun x => mollConv φ f (update z i (x, (z i).2))) (z i).1)
          + inner ℝ (b z i) (gradient (fun v => mollConv φ f (update z i ((z i).1, v))) (z i).2)))
      - (∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv φ (J i) y)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j)))
      - (∫ y, f y * fderiv ℝ φ (z - y) (Tfield b y - Tfield b z)) - mollConv φ (fun y => Wf y * f y) z := by
  have hbc : Continuous b := hb.continuous
  have hTc : Continuous (Tfield b) := by
    unfold Tfield
    exact continuous_pi fun i => Continuous.prodMk (continuous_snd.comp (continuous_apply i))
      ((continuous_apply i).comp hbc)
  have hφ1 : ContDiff ℝ 1 φ := hφ2.of_le (by norm_num)
  have hφc : Continuous φ := hφ2.continuous
  have hfb' : ∀ y, ‖f y‖ ≤ Cg := fun y => by rw [Real.norm_eq_abs]; exact hfb y
  have hfint : Integrable f := integrable_of_bdd_support h𝒦 hfm.aestronglyMeasurable (c := Cg) hfb' hfs
  have hfloc : LocallyIntegrable f volume := hfint.locallyIntegrable
  have hG2 : ContDiff ℝ 2 (mollConv φ f) := contDiff_mollConv hφ2 hφs hfloc
  have hGd : Differentiable ℝ (mollConv φ f) := hG2.differentiable (by norm_num)
  have hc1 : ∀ c : Fin k → Phase, Continuous (fun y => fderiv ℝ φ (z - y) c) :=
    fun c => continuous_kernel_apply hφ1 z (v := fun _ => c) continuous_const
  have hs1 : ∀ c : Fin k → Phase, HasCompactSupport (fun y => fderiv ℝ φ (z - y) c) :=
    fun c => hasCompactSupport_kernel_apply hφs z (fun _ => c)
  -- pointwise decomposition of the first integrand
  have hX : ∀ y : Fin k → Phase,
      (genK σ (fun y' : Fin k → Phase => φ (z - y')) y (b y) - Wf y * φ (z - y)) * f y
        = -(fderiv ℝ φ (z - y) (Tfield b z) * f y)
          + -(fderiv ℝ φ (z - y) (Tfield b y - Tfield b z) * f y)
          + σ * ((∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ φ w
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) * f y)
          + -(φ (z - y) * (Wf y * f y)) := by
    intro y
    have e1 : genK σ (fun y' : Fin k → Phase => φ (z - y')) y (b y)
        = -fderiv ℝ φ (z - y) (Tfield b y) + σ * ∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ φ w
            (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
            (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := genK_shift σ hφ2 z y (b y)
    have hsplit : fderiv ℝ φ (z - y) (Tfield b y)
        = fderiv ℝ φ (z - y) (Tfield b z) + fderiv ℝ φ (z - y) (Tfield b y - Tfield b z) := by
      rw [← map_add]
      congr 1
      abel
    rw [e1, hsplit]
    ring
  -- the four integrals
  have hAi : Integrable (fun y => -(fderiv ℝ φ (z - y) (Tfield b z) * f y)) :=
    ((integrable_mul_cont_bdd (hc1 _) (hs1 _) hfm hfb')).neg
  have hBi : Integrable (fun y => -(fderiv ℝ φ (z - y) (Tfield b y - Tfield b z) * f y)) :=
    ((integrable_mul_cont_bdd
      (continuous_kernel_apply hφ1 z (v := fun y => Tfield b y - Tfield b z) (hTc.sub continuous_const))
      (hasCompactSupport_kernel_apply hφs z (fun y => Tfield b y - Tfield b z)) hfm hfb')).neg
  have hTij : ∀ i : Fin k, ∀ j : Fin 3, Integrable (fun y => fderiv ℝ (fun w => fderiv ℝ φ w
      (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) * f y) :=
    fun i j => integrable_mul_cont_bdd
      (second_kernel_props hφ2 hφs z _ _).1 (second_kernel_props hφ2 hφs z _ _).2 hfm hfb'
  have hCi : Integrable (fun y => σ * ((∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ φ w
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) * f y)) := by
    simp only [Finset.sum_mul]
    exact ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hTij i j)).const_mul σ
  have hDi : Integrable (fun y => -(φ (z - y) * (Wf y * f y))) := by
    have hWfb : ∀ y, ‖Wf y * f y‖ ≤ |CW| * Cg := fun y => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Wf y| ≤ |CW| := by
        rw [abs_of_nonneg (hW0 y)]
        exact (hWb y).trans (le_abs_self _)
      exact mul_le_mul h1 (hfb y) (abs_nonneg _) (abs_nonneg _)
    have hk : Continuous (fun y => φ (z - y)) := hφc.comp (continuous_const.sub continuous_id)
    have hks : HasCompactSupport (fun y => φ (z - y)) := hφs.comp_homeomorph (Homeomorph.subLeft z)
    exact (integrable_mul_cont_bdd hk hks (hWm.mul hfm) hWfb).neg
  -- integrals of the pieces
  have IA : ∫ y, -(fderiv ℝ φ (z - y) (Tfield b z) * f y)
      = -fderiv ℝ (mollConv φ f) z (Tfield b z) := by
    rw [integral_neg, fderiv_mollConv_scalar hφ1 hφs hfloc z (Tfield b z)]
  have IB : ∫ y, -(fderiv ℝ φ (z - y) (Tfield b y - Tfield b z) * f y)
      = -(∫ y, f y * fderiv ℝ φ (z - y) (Tfield b y - Tfield b z)) := by
    rw [integral_neg]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have hLap : ∀ i : Fin k, Laplacian.laplacian (fun v => mollConv φ f (update z i ((z i).1, v))) (z i).2
      = ∑ j : Fin 3, ∫ y, fderiv ℝ (fun w => fderiv ℝ φ w
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) * f y := by
    intro i
    rw [laplacian_slice_eq (mollConv φ f) hG2 z i]
    exact Finset.sum_congr rfl fun j _ => fderiv_fderiv_mollConv hφ2 hφs hfloc z _ _
  have IC : ∫ y, σ * ((∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ φ w
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) * f y)
      = σ * ∑ i : Fin k, Laplacian.laplacian (fun v => mollConv φ f (update z i ((z i).1, v))) (z i).2 := by
    rw [integral_const_mul]
    congr 1
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hTij i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hTij i j), hLap i]
  have ID : ∫ y, -(φ (z - y) * (Wf y * f y)) = -mollConv φ (fun y => Wf y * f y) z := by
    rw [integral_neg]
    unfold mollConv
    congr 1
  -- the velocity flux
  have IF : ∑ i : Fin k, ∫ y, inner ℝ (J i y)
          (gradient (fun v => φ (z - Function.update y i ((y i).1, v))) (y i).2)
      = -∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv φ (J i) y)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := flux_integral_eq hφ1 hφs z i (hJ i)
    simp only [linV_apply] at h
    exact h
  -- transport
  have hTr : ∑ i : Fin k, (inner ℝ (z i).2 (gradient (fun x => mollConv φ f (update z i (x, (z i).2))) (z i).1)
          + inner ℝ (b z i) (gradient (fun v => mollConv φ f (update z i ((z i).1, v))) (z i).2))
      = fderiv ℝ (mollConv φ f) z (Tfield b z) :=
    sum_grad_eq_fderiv_field (mollConv φ f) hGd b z
  have hAB : Integrable (fun y : Fin k → Phase => -(fderiv ℝ φ (z - y) (Tfield b z) * f y)
      + -(fderiv ℝ φ (z - y) (Tfield b y - Tfield b z) * f y)) := hAi.add hBi
  have hABC : Integrable (fun y : Fin k → Phase => -(fderiv ℝ φ (z - y) (Tfield b z) * f y)
      + -(fderiv ℝ φ (z - y) (Tfield b y - Tfield b z) * f y)
      + σ * ((∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ φ w
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) * f y)) := hAB.add hCi
  have hXI : ∫ y : Fin k → Phase, (genK σ (fun y' : Fin k → Phase => φ (z - y')) y (b y) - Wf y * φ (z - y)) * f y
      = ∫ y : Fin k → Phase, (-(fderiv ℝ φ (z - y) (Tfield b z) * f y)
      + -(fderiv ℝ φ (z - y) (Tfield b y - Tfield b z) * f y)
      + σ * ((∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ φ w
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) * f y)
          + -(φ (z - y) * (Wf y * f y))) := integral_congr_ae (Eventually.of_forall hX)
  rw [hXI, integral_add hABC hDi, integral_add hAB hCi, integral_add hAi hBi, IA, IB, IC, ID, IF, hTr]
  ring

end core


section mainId

variable {k : ℕ}

/-- **The identity for `F_δ`**. -/
theorem Fdel_eq (σ : ℝ) {Lb : ℝ≥0} (b : (Fin k → Phase) → Fin k → Pos) (hb : LipschitzWith Lb b)
    (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf) {CW : ℝ} (hW0 : ∀ z, 0 ≤ Wf z) (hWb : ∀ z, Wf z ≤ CW)
    (δ : ℝ) (hδ : 0 < δ) {f : (Fin k → Phase) → ℝ} (hfm : Measurable f) {Cg : ℝ} (hfb : ∀ z, |f z| ≤ Cg)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (hfs : ∀ z, z ∉ 𝒦 → f z = 0)
    {J : Fin k → (Fin k → Phase) → Pos} (hJ : ∀ i, LocallyIntegrable (J i)) (z : Fin k → Phase) :
    Fdel σ b Wf δ hδ f J z =
      (σ * (∑ i, Laplacian.laplacian (fun v => mollConv (mollifier δ hδ) f (update z i ((z i).1, v))) (z i).2)
          - (∑ i, (inner ℝ (z i).2 (gradient (fun x => mollConv (mollifier δ hδ) f (update z i (x, (z i).2))) (z i).1)
              + inner ℝ (b z i) (gradient (fun v => mollConv (mollifier δ hδ) f (update z i ((z i).1, v))) (z i).2)))
          - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier δ hδ) (J i) y)
              (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))
        - commK δ hδ (Tfield b) f z - mollConv (mollifier δ hδ) (fun y => Wf y * f y) z := by
  have h := Fdel_core σ b hb (mollifier δ hδ) (mollifier_contDiff 2 δ hδ) (mollifier_hasCompactSupport δ hδ)
    Wf hWm hW0 hWb hfm hfb h𝒦 hfs hJ z
  unfold Fdel commK
  exact h

/-- The transport field is divergence free in the sense of `integral_fderiv_field_eq_zero`. -/
theorem Tfield_hdiv {Lb : ℝ≥0} (b : (Fin k → Phase) → Fin k → Pos) (hb : LipschitzWith Lb b)
    (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z') :
    ∀ χ : (Fin k → Phase) → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ →
      ∫ y, fderiv ℝ χ y (Tfield b y) = 0 :=
  fun χ hχ hχs => integral_fderiv_field_eq_zero hχ hχs b hb hbx

/-- The transport field is Lipschitz with constant `1 + Lb`. -/
theorem Tfield_lipschitz {Lb : ℝ≥0} (b : (Fin k → Phase) → Fin k → Pos) (hb : LipschitzWith Lb b)
    (y z : Fin k → Phase) :
    ‖Tfield b y - Tfield b z‖ ≤ (1 + (Lb : ℝ)) * ‖y - z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h1 : ‖y i - z i‖ ≤ ‖y - z‖ := norm_le_pi_norm (y - z) i
  have h2 : ‖b y i - b z i‖ ≤ (Lb : ℝ) * ‖y - z‖ := by
    have h3 := norm_le_pi_norm (b y - b z) i
    have h4 := hb.dist_le_mul y z
    rw [dist_eq_norm, dist_eq_norm] at h4
    simp only [Pi.sub_apply] at h3
    linarith
  have h5 : ‖(y i).2 - (z i).2‖ ≤ ‖y - z‖ := by
    have h6 := norm_snd_le (y i - z i)
    simp only [Prod.snd_sub] at h6
    linarith
  have hT : Tfield b y i - Tfield b z i = ((y i).2 - (z i).2, b y i - b z i) := rfl
  rw [Pi.sub_apply, hT, Prod.norm_def]
  have hLb : (0 : ℝ) ≤ (Lb : ℝ) := NNReal.coe_nonneg Lb
  refine max_le ?_ ?_
  · nlinarith [norm_nonneg (y - z)]
  · nlinarith [norm_nonneg (y - z)]

end mainId


section measParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Measurability of a parametric Bochner integral over the second variable. -/
theorem measurable_integral_param {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {F : α × E → V} (hF : Measurable F) :
    Measurable (fun a : α => ∫ y : E, F (a, y)) :=
  (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure E))).measurable

/-- Joint measurability of the mollified function `(a, z) ↦ (φ ⋆ g(a, ·))(z)`. -/
theorem measurable_mollConv_joint {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] (δ : ℝ) (hδ : 0 < δ) {g : α × E → V} (hg : Measurable g) :
    Measurable (fun p : α × E => mollConv (mollifier (E := E) δ hδ) (fun y => g (p.1, y)) p.2) := by
  have hφm : Measurable (mollifier (E := E) δ hδ) :=
    (mollifier_contDiff (E := E) 0 δ hδ).continuous.measurable
  have hF : Measurable (fun q : (α × E) × E =>
      mollifier (E := E) δ hδ (q.1.2 - q.2) • g (q.1.1, q.2)) := by
    refine Measurable.smul ?_ ?_
    · exact hφm.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
    · exact hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact measurable_integral_param hF

/-- Joint measurability of `(a, z) ↦ ∫ K(z, y) g(a, y) dy` for a measurable kernel `K`. -/
theorem measurable_param_integral_mul {α : Type*} [MeasurableSpace α] {K : E → E → ℝ}
    (hK : Measurable (fun q : E × E => K q.1 q.2)) {g : α × E → ℝ} (hg : Measurable g) :
    Measurable (fun p : α × E => ∫ y : E, K p.2 y * g (p.1, y)) := by
  have hF : Measurable (fun q : (α × E) × E => K q.1.2 q.2 * g (q.1.1, q.2)) := by
    refine Measurable.mul ?_ ?_
    · exact hK.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    · exact hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact measurable_integral_param hF

end measParam


section boundsA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A uniform bound on the derivative of the mollifier. -/
theorem exists_bound_fderiv_mollifier (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ w : E, ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖ ≤ K :=
  ((mollifier_contDiff (E := E) 1 δ hδ).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((mollifier_hasCompactSupport (E := E) δ hδ).fderiv ℝ)

/-- A uniform bound on the mollifier. -/
theorem exists_bound_mollifier (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ w : E, ‖mollifier (E := E) δ hδ w‖ ≤ K :=
  (mollifier_contDiff (E := E) 0 δ hδ).continuous.bounded_above_of_compact_support
    (mollifier_hasCompactSupport (E := E) δ hδ)

/-- A uniform bound on the second derivative of the mollifier in fixed directions. -/
theorem exists_bound_second_mollifier (δ : ℝ) (hδ : 0 < δ) (c c' : E) :
    ∃ K : ℝ, ∀ w : E,
      ‖fderiv ℝ (fun w' => fderiv ℝ (mollifier (E := E) δ hδ) w' c) w c'‖ ≤ K := by
  have hχ : ContDiff ℝ 1 (fun w => fderiv ℝ (mollifier (E := E) δ hδ) w c) :=
    ((mollifier_contDiff (E := E) 2 δ hδ).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hχs : HasCompactSupport (fun w => fderiv ℝ (mollifier (E := E) δ hδ) w c) :=
    (mollifier_hasCompactSupport (E := E) δ hδ).fderiv_apply ℝ c
  have hc : Continuous (fun w => fderiv ℝ (fun w' => fderiv ℝ (mollifier (E := E) δ hδ) w' c) w c') :=
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact hc.bounded_above_of_compact_support (hχs.fderiv_apply ℝ c')

end boundsA

section boundsK

variable {k : ℕ}

/-- The transport field is continuous when `b` is Lipschitz. -/
theorem continuous_Tfield {Lb : ℝ≥0} {b : (Fin k → Phase) → Fin k → Pos} (hb : LipschitzWith Lb b) :
    Continuous (Tfield b) := by
  unfold Tfield
  exact continuous_pi fun i => Continuous.prodMk (continuous_snd.comp (continuous_apply i))
    ((continuous_apply i).comp hb.continuous)

/-- A uniform bound for the first term of `F_δ`, over all centres `z`. -/
theorem exists_bound_first_term {Lb : ℝ≥0} (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (hb : LipschitzWith Lb b) (Wf : (Fin k → Phase) → ℝ) {CW0 : ℝ} (hWb : ∀ y, |Wf y| ≤ CW0)
    (δ : ℝ) (hδ : 0 < δ) {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (Cg : ℝ) :
    ∃ C1 : ℝ, ∀ (z : Fin k → Phase) (f : (Fin k → Phase) → ℝ), Measurable f → (∀ y, |f y| ≤ Cg) →
      (∀ y, y ∉ 𝒦 → f y = 0) →
      |∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
          - Wf y * mollifier δ hδ (z - y)) * f y| ≤ C1 := by
  obtain ⟨K1, hK1⟩ := exists_bound_fderiv_mollifier (E := Fin k → Phase) δ hδ
  obtain ⟨K0, hK0⟩ := exists_bound_mollifier (E := Fin k → Phase) δ hδ
  obtain ⟨MT, hMT⟩ := h𝒦.exists_bound_of_continuousOn (continuous_Tfield hb).continuousOn
  have hD : ∀ i : Fin k, ∀ j : Fin 3, ∃ K : ℝ, ∀ w : Fin k → Phase,
      ‖fderiv ℝ (fun w' => fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w'
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) w
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖ ≤ K :=
    fun i j => exists_bound_second_mollifier δ hδ _ _
  choose KD hKD using hD
  set M2 : ℝ := ∑ i : Fin k, ∑ j : Fin 3, KD i j with hM2
  have hM2nn : ∀ w : Fin k → Phase, |∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w' => fderiv ℝ
      (mollifier (E := Fin k → Phase) δ hδ) w' (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) w
      (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))| ≤ M2 := by
    intro w
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← Real.norm_eq_abs]
    exact hKD i j w
  have hM2' : ∀ w : Fin k → Phase, ‖∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w' => fderiv ℝ
      (mollifier (E := Fin k → Phase) δ hδ) w' (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) w
      (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖ ≤ M2 := fun w => by
    rw [Real.norm_eq_abs]
    exact hM2nn w
  have hK1nn : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = K1 * MT + |σ| * M2 + CW0 * K0 := ⟨_, rfl⟩
  refine ⟨volume.real 𝒦 * (K * max Cg 0), fun z f hfm hfb hfs => ?_⟩
  have hpt : ∀ y : Fin k → Phase,
      ‖(genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
          - Wf y * mollifier δ hδ (z - y)) * f y‖
        ≤ 𝒦.indicator (fun _ => K * max Cg 0) y := by
    intro y
    by_cases hy : y ∈ 𝒦
    · rw [Set.indicator_of_mem hy, norm_mul]
      have hgen := genK_shift σ (mollifier_contDiff (E := Fin k → Phase) 2 δ hδ) z y (b y)
      have ha : ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (fun i => ((y i).2, b y i))‖
          ≤ K1 * MT := by
        have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y))
          (fun i => ((y i).2, b y i))
        have h2 : ‖(fun i => ((y i).2, b y i))‖ ≤ MT := hMT y hy
        exact h1.trans (mul_le_mul (hK1 (z - y)) h2 (norm_nonneg _) hK1nn)
      have hb2 : ‖Wf y * mollifier δ hδ (z - y)‖ ≤ CW0 * K0 := by
        rw [norm_mul, Real.norm_eq_abs (Wf y)]
        exact mul_le_mul (hWb y) (hK0 (z - y)) (norm_nonneg _) ((abs_nonneg _).trans (hWb y))
      have hX : ‖(genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
          - Wf y * mollifier δ hδ (z - y))‖ ≤ K := by
        rw [hgen]
        have hS := hM2' (z - y)
        calc ‖(-fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (fun i => ((y i).2, b y i))
              + σ * ∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ
                (mollifier (E := Fin k → Phase) δ hδ) w
                  (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) - Wf y * mollifier δ hδ (z - y)‖
            ≤ ‖-fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (fun i => ((y i).2, b y i))
              + σ * ∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ
                (mollifier (E := Fin k → Phase) δ hδ) w
                  (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖ + ‖Wf y * mollifier δ hδ (z - y)‖ :=
              norm_sub_le _ _
          _ ≤ (‖-fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (fun i => ((y i).2, b y i))‖
              + ‖σ * ∑ i : Fin k, ∑ j : Fin 3, fderiv ℝ (fun w => fderiv ℝ
                (mollifier (E := Fin k → Phase) δ hδ) w
                  (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (z - y)
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))‖) + ‖Wf y * mollifier δ hδ (z - y)‖ := by
              gcongr
              exact norm_add_le _ _
          _ ≤ (K1 * MT + |σ| * M2) + CW0 * K0 := by
              rw [norm_neg, norm_mul, Real.norm_eq_abs σ]
              have hσ := mul_le_mul_of_nonneg_left hS (abs_nonneg σ)
              linarith [ha, hσ, hb2]
          _ = K := hKdef.symm
      have hf' : ‖f y‖ ≤ max Cg 0 := by
        rw [Real.norm_eq_abs]
        exact (hfb y).trans (le_max_left _ _)
      exact mul_le_mul hX hf' (norm_nonneg _) ((norm_nonneg _).trans hX)
    · simp only [hfs y hy, mul_zero, norm_zero, Set.indicator_of_notMem hy, le_refl]
  calc |∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
          - Wf y * mollifier δ hδ (z - y)) * f y|
      = ‖∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
          - Wf y * mollifier δ hδ (z - y)) * f y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, 𝒦.indicator (fun _ => K * max Cg 0) y :=
        norm_integral_le_of_norm_le (integrable_indicator_const_of_isCompact h𝒦 _)
          (Eventually.of_forall hpt)
    _ = volume.real 𝒦 * (K * max Cg 0) := by
        rw [integral_indicator_const _ h𝒦.measurableSet, smul_eq_mul]

end boundsK


section fluxBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The support of the mollifier lies in the closed ball of radius `δ`. -/
theorem mollifier_tsupport_subset (δ : ℝ) (hδ : 0 < δ) :
    tsupport (mollifier (E := E) δ hδ) ⊆ closedBall (0 : E) δ := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hxb
  apply hx
  apply mollifier_eq_zero δ hδ
  rw [mem_closedBall, dist_zero_right] at hxb
  exact le_of_lt (not_le.mp hxb)

/-- The derivative of the mollifier vanishes outside the closed ball of radius `δ`. -/
theorem fderiv_mollifier_eq_zero_of_far (δ : ℝ) (hδ : 0 < δ) {x : E} (hx : δ < ‖x‖) :
    fderiv ℝ (mollifier (E := E) δ hδ) x = 0 := by
  apply fderiv_of_notMem_tsupport
  intro h
  have := mollifier_tsupport_subset (E := E) δ hδ h
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- An extended-real inequality `x ≤ 1 + x ^ 256`. -/
theorem enorm_le_one_add_pow (x : ℝ≥0) :
    ((x : ℝ≥0∞)) ≤ 1 + (x : ℝ≥0∞) ^ (256 : ℝ) := by
  rcases le_total x 1 with h | h
  · exact le_add_right ((by exact_mod_cast h : (x : ℝ≥0∞) ≤ 1))
  · have h1 : (x : ℝ≥0∞) ≤ (x : ℝ≥0∞) ^ (256 : ℝ) := by
      rw [show (256 : ℝ) = ((256 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      exact le_self_pow₀ (by exact_mod_cast h) (by norm_num)
    exact le_add_of_le_right h1

end fluxBound


section fluxInt

variable {k : ℕ}

/-- The flux term of `F_δ` for one slice is bounded uniformly in the centre `z`. -/
theorem norm_flux_integral_le (δ : ℝ) (hδ : 0 < δ) {K1 CL : ℝ}
    (hK1 : ∀ w : Fin k → Phase, ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w‖ ≤ K1)
    (hK1' : 0 ≤ K1) (hL : ∀ i : Fin k, ‖linV i‖ ≤ CL) (hCL0 : 0 ≤ CL)
    (z : Fin k → Phase) (i : Fin k) {J : (Fin k → Phase) → Pos} {CJ : ℝ} (hCJ0 : 0 ≤ CJ)
    (hJ : ∫⁻ y, (‖J y‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ) :
    ‖∫ y, inner ℝ (J y)
        (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)‖
      ≤ (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ) := by
  have hKC : 0 ≤ K1 * CL := mul_nonneg hK1' hCL0
  have hpt : ∀ y : Fin k → Phase,
      ENNReal.ofReal ‖inner ℝ (J y)
        (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)‖
        ≤ (closedBall z δ).indicator
            (fun y => ENNReal.ofReal (K1 * CL) * (1 + (‖J y‖₊ : ℝ≥0∞) ^ (256 : ℝ))) y := by
    intro y
    by_cases hy : y ∈ closedBall z δ
    · rw [Set.indicator_of_mem hy]
      have hfl : ‖inner ℝ (J y)
          (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)‖
          ≤ (K1 * CL) * ‖J y‖ := by
        rw [inner_grad_shift_eq (mollifier_contDiff (E := Fin k → Phase) 1 δ hδ) z y i (J y),
          norm_neg]
        have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y))
          (linV i (J y))
        have h2 : ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)‖ ≤ K1 := hK1 _
        have h3 : ‖linV i (J y)‖ ≤ CL * ‖J y‖ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hL i) le_rfl (norm_nonneg _) hCL0)
        calc ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y) (linV i (J y))‖
            ≤ ‖fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (z - y)‖ * ‖linV i (J y)‖ := h1
          _ ≤ K1 * (CL * ‖J y‖) := mul_le_mul h2 h3 (norm_nonneg _) hK1'
          _ = (K1 * CL) * ‖J y‖ := by ring
      calc ENNReal.ofReal ‖inner ℝ (J y)
            (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)‖
          ≤ ENNReal.ofReal ((K1 * CL) * ‖J y‖) := ENNReal.ofReal_le_ofReal hfl
        _ = ENNReal.ofReal (K1 * CL) * ENNReal.ofReal ‖J y‖ := ENNReal.ofReal_mul hKC
        _ ≤ ENNReal.ofReal (K1 * CL) * (1 + (‖J y‖₊ : ℝ≥0∞) ^ (256 : ℝ)) := by
          gcongr
          rw [ofReal_norm]
          exact enorm_le_one_add_pow _
    · rw [Set.indicator_of_notMem hy]
      have hfar : δ < ‖z - y‖ := by
        have h' : ¬ (dist y z ≤ δ) := fun h => hy (mem_closedBall.mpr h)
        rw [dist_eq_norm] at h'
        rw [norm_sub_rev]
        exact not_le.mp h'
      rw [inner_grad_shift_eq (mollifier_contDiff (E := Fin k → Phase) 1 δ hδ) z y i (J y),
        fderiv_mollifier_eq_zero_of_far δ hδ hfar]
      simp
  have hVr : volume (closedBall z δ) = ENNReal.ofReal (volume (closedBall (0 : Fin k → Phase) δ)).toReal := by
    rw [Measure.addHaar_closedBall_center, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have hint := norm_integral_le_lintegral_norm (μ := volume)
    (fun y => inner ℝ (J y)
      (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2))
  refine hint.trans ?_
  have hlin := lintegral_mono (μ := (volume : Measure (Fin k → Phase)))  hpt
  rw [lintegral_indicator measurableSet_closedBall] at hlin
  have hbound : ∫⁻ y in closedBall z δ,
      ENNReal.ofReal (K1 * CL) * (1 + (‖J y‖₊ : ℝ≥0∞) ^ (256 : ℝ))
        ≤ ENNReal.ofReal (K1 * CL) * (volume (closedBall z δ) + ENNReal.ofReal CJ) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ, one_mul]
    gcongr
    exact (setLIntegral_le_lintegral _ _).trans hJ
  have hfin : ENNReal.ofReal (K1 * CL) * (volume (closedBall z δ) + ENNReal.ofReal CJ)
      = ENNReal.ofReal ((K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ)) := by
    rw [hVr, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hCJ0, ← ENNReal.ofReal_mul hKC]
  have hne : ENNReal.ofReal (K1 * CL) * (volume (closedBall z δ) + ENNReal.ofReal CJ) ≠ ⊤ := by
    rw [hfin]; exact ENNReal.ofReal_ne_top
  calc (∫⁻ y, ENNReal.ofReal ‖inner ℝ (J y)
          (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)‖).toReal
      ≤ (ENNReal.ofReal (K1 * CL) * (volume (closedBall z δ) + ENNReal.ofReal CJ)).toReal :=
        ENNReal.toReal_mono hne (hlin.trans hbound)
    _ = (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ) := by
        rw [hfin, ENNReal.toReal_ofReal (mul_nonneg hKC (add_nonneg ENNReal.toReal_nonneg hCJ0))]

end fluxInt


section boundFdel

variable {k : ℕ}

/-- Uniform bound on `F_δ` over all centres `z`, for test functions bounded by `Cg` and
supported in `𝒦`, and slices `J i` with `∫⁻ ‖J i‖^256 ≤ CJ i`. -/
theorem exists_bound_Fdel (σ : ℝ) {Lb : ℝ≥0} (b : (Fin k → Phase) → Fin k → Pos)
    (hb : LipschitzWith Lb b) (Wf : (Fin k → Phase) → ℝ) {CW0 : ℝ} (hWb : ∀ y, |Wf y| ≤ CW0)
    (δ : ℝ) (hδ : 0 < δ) {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (Cg : ℝ)
    (J : Fin k → (Fin k → Phase) → Pos) (CJ : Fin k → ℝ) (hCJ0 : ∀ i, 0 ≤ CJ i)
    (hJ : ∀ i, ∫⁻ y, (‖J i y‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal (CJ i)) :
    ∃ C : ℝ, ∀ (z : Fin k → Phase) (f : (Fin k → Phase) → ℝ), Measurable f → (∀ y, |f y| ≤ Cg) →
      (∀ y, y ∉ 𝒦 → f y = 0) → |Fdel σ b Wf δ hδ f J z| ≤ C := by
  obtain ⟨C1, hC1⟩ := exists_bound_first_term (k := k) σ b hb Wf hWb δ hδ h𝒦 Cg
  obtain ⟨K1, hK1⟩ := exists_bound_fderiv_mollifier (E := Fin k → Phase) δ hδ
  have hK1' : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0)
  set CL : ℝ := ∑ i : Fin k, ‖linV (k := k) i‖ with hCLdef
  have hCL0 : 0 ≤ CL := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hL : ∀ i : Fin k, ‖linV (k := k) i‖ ≤ CL := fun i =>
    Finset.single_le_sum (f := fun i => ‖linV (k := k) i‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
  refine ⟨C1 + ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i),
    fun z f hfm hfb hfs => ?_⟩
  unfold Fdel
  have hA := hC1 z f hfm hfb hfs
  have hB : |∑ i : Fin k, ∫ y, inner ℝ (J i y)
        (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)|
      ≤ ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Real.norm_eq_abs]
    exact norm_flux_integral_le δ hδ hK1 hK1' hL hCL0 z i (hCJ0 i) (hJ i)
  calc |(∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
            - Wf y * mollifier δ hδ (z - y)) * f y)
          + ∑ i : Fin k, ∫ y, inner ℝ (J i y)
            (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)|
      ≤ |∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
            - Wf y * mollifier δ hδ (z - y)) * f y|
        + |∑ i : Fin k, ∫ y, inner ℝ (J i y)
            (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)| :=
          abs_add_le _ _
    _ ≤ C1 + ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i) :=
          add_le_add hA hB

end boundFdel

end VPFPChaos.Hierarchy
