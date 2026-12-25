module

public import RieszChaos.Main.ProcessData
public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.PulledBackContinuity
public import RieszChaos.Proofs.PulledBackContinuity2
public import RieszChaos.Proofs.Mass
public import RieszChaos.Proofs.Centring
public import RieszChaos.ProofsB.UniformPulledBack
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.ProofsB.KernelGeometry
public import RieszChaos.ProofsB.InterfaceAudit
public import RieszChaos.ProofsB.BackwardValueContinuity
public import RieszChaos.Proofs.BackwardErrorFub
public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.Proofs.Dyson

/-!
# Transposed pulled-back kernel action for general subcritical Riesz exponent

This file prepares the generator used for the adjoint representative: for
`1 < α < 2`, `C2Profile α T f` and a frame `Φ`, the transposed pulled-back
kernel maps bounded continuous phase functions to bounded continuous phase
functions, with uniform bounds and joint continuity on the profile cylinder.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-! ## Velocity gradient and its regularity for `C2Profile` -/

/-- The velocity gradient `∇_v f_t(z) : Pos (extended as zero off the
velocity tangent space)`. -/
noncomputable def velGrad (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  (InnerProductSpace.toDual ℝ Pos).symm
    ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))

lemma velGrad_inner (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) (w : Pos) :
    ⟪velGrad f t z, w⟫_ℝ = fderiv ℝ (f t) z ((0 : Pos), w) := by
  unfold velGrad
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- `f_t • ψ_t = ∇_v f_t` under `C2Profile`. -/
lemma velGrad_eq_smul_score (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    velGrad f t z = f t z • velocityScore f t z := by
  apply ext_inner_right ℝ
  intro w
  rw [velGrad_inner, inner_smul_left]
  simp only [conj_trivial]
  exact (pr_score_inner h ht z w).symm

lemma slice_fderiv_joint_continuousOn (h : C2Profile α T f) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  set S : Set ℝ := profileTimeInterval T with hSdef
  set F : ℝ × Phase → ℝ := fun p => f p.1 p.2 with hFdef
  have hFc : ContDiffOn ℝ 1 F (S ×ˢ (Set.univ : Set Phase)) := h.classical.contDiffOn
  have hUd : UniqueDiffOn ℝ (S ×ˢ (Set.univ : Set Phase)) :=
    m6_uniqueDiffOn_profileCylinder h.hT
  have hLc : ContinuousOn (fun p : ℝ × Phase => fderivWithin ℝ F (S ×ˢ (Set.univ : Set Phase)) p)
      (S ×ˢ (Set.univ : Set Phase)) :=
    hFc.continuousOn_fderivWithin hUd (by norm_num)
  have hmain : ContinuousOn
      (fun p : ℝ × Phase => (fderivWithin ℝ F (S ×ˢ (Set.univ : Set Phase)) p).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase))
      (S ×ˢ (Set.univ : Set Phase)) := by
    refine ContinuousOn.clm_comp ?_ continuousOn_const
    exact hLc
  refine hmain.congr (fun p hp => ?_)
  have hFd : HasFDerivWithinAt F
      (fderivWithin ℝ F (S ×ˢ (Set.univ : Set Phase)) p) (S ×ˢ (Set.univ : Set Phase)) p := by
    have hcw : ContDiffWithinAt ℝ 1 F (S ×ˢ (Set.univ : Set Phase)) p :=
      hFc.contDiffWithinAt hp
    exact (hcw.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hγ : HasFDerivWithinAt (fun z : Phase => (p.1, z))
      (ContinuousLinearMap.inr ℝ ℝ Phase) (Set.univ : Set Phase) p.2 :=
    (hasFDerivAt_prodMk_right p.1 p.2).hasFDerivWithinAt
  have hmaps : Set.MapsTo (fun z : Phase => (p.1, z)) (Set.univ : Set Phase)
      (S ×ˢ (Set.univ : Set Phase)) := by
    intro z hz
    exact ⟨hp.1, Set.mem_univ z⟩
  have hcomp := hFd.comp p.2 hγ hmaps
  have hcomp' : HasFDerivAt (fun z : Phase => F (p.1, z))
      ((fderivWithin ℝ F (S ×ˢ (Set.univ : Set Phase)) p).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase)) p.2 := by
    simpa [Function.comp_def] using hcomp.hasFDerivAt (Filter.univ_mem)
  have hslice : (fun z : Phase => F (p.1, z)) = f p.1 := rfl
  rw [hslice] at hcomp'
  exact hcomp'.fderiv

lemma velGrad_joint_continuousOn (h : C2Profile α T f) :
    ContinuousOn (fun p : ℝ × Phase => velGrad f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  have hto : Continuous fun L : Phase →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ Pos).symm (L.comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    fun_prop
  exact hto.comp_continuousOn (slice_fderiv_joint_continuousOn h)

lemma velGrad_decay (h : C2Profile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velGrad f t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := pr_decay_fderiv h
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have h_inr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    rw [one_mul]
    simp [ContinuousLinearMap.inr, Prod.norm_def]
  have hnorm : ‖velGrad f t z‖ ≤ ‖fderiv ℝ (f t) z‖ := by
    unfold velGrad
    rw [LinearIsometryEquiv.norm_map]
    calc ‖(fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
        ≤ ‖fderiv ℝ (f t) z‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (f t) z‖ * 1 :=
          mul_le_mul_of_nonneg_left h_inr (norm_nonneg _)
      _ = ‖fderiv ℝ (f t) z‖ := mul_one _
  exact hnorm.trans (hC t ht z)

/-! ## Physical-variable action `physAct` -/

lemma velGrad_continuous_fixed (h : C2Profile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Continuous (fun y : Phase => velGrad f t y) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => velGrad f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := velGrad_joint_continuousOn h
  have hcomp : ContinuousOn (fun y : Phase => velGrad f t y) (Set.univ : Set Phase) :=
    hc.comp (f := fun y : Phase => (t, y))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨ht, Set.mem_univ y⟩)
  simpa using continuousOn_univ.mp hcomp

lemma rieszField_continuous_fixed (hα : IsRieszExponent α) (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun x : Pos => rieszField α f t x) := by
  have hc : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := rieszField_continuousOn hα h
  have hcomp : ContinuousOn (fun x : Pos => rieszField α f t x) (Set.univ : Set Pos) :=
    hc.comp (f := fun x : Pos => (t, x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨ht, Set.mem_univ x⟩)
  simpa using continuousOn_univ.mp hcomp

/-! ## Integrability of Japanese-bracket weighted Riesz kernel -/

lemma integrable_jb_kernel_phase_shift (hα : IsRieszExponent α) (Cw : ℝ) (hCw : 0 ≤ Cw) (x : Pos) :
    Integrable (fun z : Phase =>
        Cw * japaneseBracket z ^ (-(8 : ℝ)) * ‖rieszKernel α (position z - x)‖)
      (volume : Measure Phase) := by
  have hK : Integrable (fun u : Pos =>
      ‖rieszKernel α (u - x)‖ * (1 + ‖u‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    pr_kernel_weight_integrable hα x
  have hv : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  have hprod := hK.mul_prod hv
  have hprodC := hprod.const_mul (Cw * 2 ^ 8)
  rw [Measure.volume_eq_prod Pos Pos]
  refine hprodC.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · have hjb_meas : Measurable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ))) := by
      have hc : Continuous (fun y : Phase => japaneseBracket y) := by
        unfold japaneseBracket phaseNormSq
        fun_prop
      exact hc.measurable.pow_const _
    have hK_meas : Measurable (fun y : Phase => ‖rieszKernel α (position y - x)‖) :=
      ((pr_rieszKernel_measurable α).comp
        ((measurable_fst : Measurable fun y : Phase => y.1).sub_const x)).norm
    exact ((measurable_const.mul hjb_meas).mul hK_meas).aestronglyMeasurable
  · have hjb := pr_jb_pow_bound y
    have hp : 0 ≤ japaneseBracket y ^ (-(8 : ℝ)) :=
      Real.rpow_nonneg (japaneseBracket_pos y).le _
    have hp1 : 0 ≤ (1 + ‖y.1‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hp2 : 0 ≤ (1 + ‖y.2‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hKnon : 0 ≤ ‖rieszKernel α (position y - x)‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hCw hp) hKnon)]
    have h1 : Cw * japaneseBracket y ^ (-(8 : ℝ)) *
          ‖rieszKernel α (position y - x)‖
        ≤ Cw * (2 ^ 8 * ((1 + ‖y.1‖) ^ (-(4 : ℝ)) *
            (1 + ‖y.2‖) ^ (-(4 : ℝ)))) *
          ‖rieszKernel α (position y - x)‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hjb hCw) hKnon
    refine h1.trans_eq ?_
    simp only [position]
    ring

lemma integrable_jb_kernel_phase_shift_add (hα : IsRieszExponent α)
    (Cw : ℝ) (hCw : 0 ≤ Cw) (x : Pos) :
    Integrable (fun y : Phase =>
        Cw * japaneseBracket (y + (x, (0 : Pos))) ^ (-(8 : ℝ)) *
          ‖rieszKernel α (position y)‖)
      (volume : Measure Phase) := by
  have h0 := integrable_jb_kernel_phase_shift (α := α) hα Cw hCw x
  have h2 := h0.comp_add_left (x, (0 : Pos))
  refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
  have hcomm : (x, (0 : Pos)) + y = y + (x, (0 : Pos)) := add_comm _ _
  have hpos : position ((x, (0 : Pos)) + y) - x = position y := by
    simp [position]
  change Cw * japaneseBracket ((x, (0 : Pos)) + y) ^ (-(8 : ℝ)) *
      ‖rieszKernel α (position ((x, (0 : Pos)) + y) - x)‖ =
    Cw * japaneseBracket (y + (x, (0 : Pos))) ^ (-(8 : ℝ)) *
      ‖rieszKernel α (position y)‖
  rw [hpos, hcomm]

/-- The pointwise action of `T_t^*` on a phase function `U` in physical
variables. -/
noncomputable def physAct (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (U : Phase → ℝ) (z : Phase) : ℝ :=
  ∫ y : Phase, linearisedKernel α f t y (Φ t 0 z) * U y ∂(vlasovMeasure f t)

/-- The Riesz convolution part of the transposed action. -/
noncomputable def convRiesz (α : ℝ) (W : ℝ → Phase → Pos) (t : ℝ) (x : Pos) : ℝ :=
  ∫ y : Phase, inner ℝ (W t y) (rieszKernel α (position y - x))
    ∂(volume : Measure Phase)

/-- The field part of the transposed action. -/
noncomputable def fieldPhys (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (U : Phase → ℝ) : ℝ :=
  ∫ y : Phase, inner ℝ (U y • velGrad f t y) (rieszField α f t (position y))
    ∂(volume : Measure Phase)

lemma physAct_eq_conv_sub (h : C2Profile α T f)
    (hα : IsRieszExponent α)
    (_hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {U : Phase → ℝ} (hUc : Continuous U) {A : ℝ} (hA0 : 0 ≤ A)
    (hUb : ∀ y : Phase, |U y| ≤ A) (z : Phase) :
    physAct α f Φ t U z =
      convRiesz α (fun _ y => U y • velGrad f t y) t (position (Φ t 0 z))
        - fieldPhys α f t U := by
  unfold physAct convRiesz fieldPhys
  rw [pr_vlasov_integral h ht (fun y : Phase =>
    linearisedKernel α f t y (Φ t 0 z) * U y)]
  have hpoint : ∀ y : Phase,
      f t y • (linearisedKernel α f t y (Φ t 0 z) * U y) =
        inner ℝ (U y • velGrad f t y)
          (rieszKernel α (position y - position (Φ t 0 z)) -
            rieszField α f t (position y)) := by
    intro y
    unfold linearisedKernel linearisedForceKernel
    rw [velGrad_eq_smul_score h ht y, smul_smul, real_inner_smul_left]
    simp only [smul_eq_mul]
    ring
  have hEq : (∫ y : Phase, f t y •
        (linearisedKernel α f t y (Φ t 0 z) * U y) ∂(volume : Measure Phase)) =
      ∫ y : Phase, inner ℝ (U y • velGrad f t y)
        (rieszKernel α (position y - position (Φ t 0 z)) -
          rieszField α f t (position y)) ∂(volume : Measure Phase) :=
    integral_congr_ae (Filter.Eventually.of_forall hpoint)
  rw [hEq]
  -- split kernel and field terms
  obtain ⟨Cg, hCg0, hCg⟩ := velGrad_decay h
  set W : Phase → Pos := fun y => U y • velGrad f t y with hWdef
  set Cw : ℝ := A * Cg with hCwdef
  have hCw0 : 0 ≤ Cw := mul_nonneg hA0 hCg0
  have hWdec : ∀ y : Phase, ‖W y‖ ≤ Cw * japaneseBracket y ^ (-(8 : ℝ)) := by
    intro y
    rw [norm_smul]
    have hu : ‖U y‖ ≤ A := by simpa [Real.norm_eq_abs] using hUb y
    calc ‖U y‖ * ‖velGrad f t y‖
        ≤ A * (Cg * japaneseBracket y ^ (-(8 : ℝ))) :=
          mul_le_mul hu (hCg t ht y) (norm_nonneg _) hA0
      _ = Cw * japaneseBracket y ^ (-(8 : ℝ)) := by rw [hCwdef]; ring
  have hWmeas : Measurable W :=
    hUc.measurable.smul (velGrad_continuous_fixed h ht).measurable
  have hKmeas : Measurable (fun y : Phase =>
      rieszKernel α (position y - position (Φ t 0 z))) :=
    (pr_rieszKernel_measurable α).comp
      ((measurable_fst : Measurable fun y : Phase => y.1).sub_const _)
  have hintK : Integrable (fun y : Phase => inner ℝ (W y)
      (rieszKernel α (position y - position (Φ t 0 z)))) (volume : Measure Phase) := by
    have hbound := integrable_jb_kernel_phase_shift (α := α) hα Cw hCw0
      (position (Φ t 0 z))
    refine hbound.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (continuous_inner.measurable.comp (hWmeas.prodMk hKmeas)).aestronglyMeasurable
    · calc ‖inner ℝ (W y) (rieszKernel α (position y - position (Φ t 0 z)))‖
          ≤ ‖W y‖ * ‖rieszKernel α (position y - position (Φ t 0 z))‖ :=
            norm_inner_le_norm _ _
        _ ≤ (Cw * japaneseBracket y ^ (-(8 : ℝ))) *
              ‖rieszKernel α (position y - position (Φ t 0 z))‖ :=
            mul_le_mul_of_nonneg_right (hWdec y) (norm_nonneg _)
        _ = Cw * japaneseBracket y ^ (-(8 : ℝ)) *
              ‖rieszKernel α (position y - position (Φ t 0 z))‖ := by ring
  obtain ⟨CE, hCE0, hCE⟩ := pr_field_bounded h
  have hintE : Integrable (fun y : Phase => inner ℝ (W y)
      (rieszField α f t (position y))) (volume : Measure Phase) := by
    have hjb : Integrable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ)))
        (volume : Measure Phase) := pr_jb_rpow_integrable (r := 8) (by norm_num)
    have hint := hjb.const_mul (Cw * CE)
    refine hint.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hEmeas : Measurable (fun y : Phase => rieszField α f t (position y)) :=
        (rieszField_continuous_fixed hα h ht).comp
          (continuous_fst : Continuous fun y : Phase => y.1) |>.measurable
      exact (continuous_inner.measurable.comp (hWmeas.prodMk hEmeas)).aestronglyMeasurable
    · calc ‖inner ℝ (W y) (rieszField α f t (position y))‖
          ≤ ‖W y‖ * ‖rieszField α f t (position y)‖ := norm_inner_le_norm _ _
        _ ≤ (Cw * japaneseBracket y ^ (-(8 : ℝ))) * CE :=
            mul_le_mul (hWdec y) (hCE t ht (position y)) (norm_nonneg _)
              (mul_nonneg hCw0 (Real.rpow_nonneg (japaneseBracket_pos y).le _))
        _ = Cw * CE * japaneseBracket y ^ (-(8 : ℝ)) := by ring
  have hsplit : (∫ y : Phase, inner ℝ (U y • velGrad f t y)
      (rieszKernel α (position y - position (Φ t 0 z)) -
        rieszField α f t (position y)) ∂(volume : Measure Phase)) =
      (∫ y : Phase, inner ℝ (U y • velGrad f t y)
          (rieszKernel α (position y - position (Φ t 0 z))) ∂(volume : Measure Phase))
        - ∫ y : Phase, inner ℝ (U y • velGrad f t y)
          (rieszField α f t (position y)) ∂(volume : Measure Phase) := by
    rw [← integral_sub hintK hintE]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => inner_sub_right _ _ _)
  rw [hsplit]


/-! ## Joint continuity of the Riesz convolution part -/

lemma convRiesz_eq_shift (α : ℝ) (W : ℝ → Phase → Pos) (t : ℝ) (x : Pos) :
    convRiesz α W t x =
      ∫ y : Phase, inner ℝ (W t (y + (x, (0 : Pos)))) (rieszKernel α (position y))
        ∂(volume : Measure Phase) := by
  unfold convRiesz
  let g : Phase → ℝ := fun y =>
    inner ℝ (W t (y + (x, (0 : Pos)))) (rieszKernel α (position y))
  have hfun : (fun y : Phase => inner ℝ (W t y) (rieszKernel α (position y - x)))
      = fun y : Phase => g (y - (x, (0 : Pos))) := by
    funext y
    have hpos : position (y - (x, (0 : Pos))) = position y - x := by
      simp [position]
    have hy : y - (x, (0 : Pos)) + (x, (0 : Pos)) = y := by abel
    simp [g, hpos, hy]
  rw [hfun, integral_sub_right_eq_self g (x, (0 : Pos))]

lemma convRiesz_joint_continuousOn
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {S : Set P} {W : P → ℝ → Phase → Pos} {Cw : ℝ} (hCw0 : 0 ≤ Cw)
    (hWcont : ContinuousOn (fun q : P × ℝ × Phase => W q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))))
    (hWdec : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase,
      ‖W p t y‖ ≤ Cw * japaneseBracket y ^ (-(8 : ℝ))) :
    ContinuousOn (fun q : P × ℝ × Pos => convRiesz α (W q.1) q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Pos))) := by
  set S' : Set (P × ℝ × Pos) :=
    S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) with hS'
  let G : P × ℝ × Pos → Phase → ℝ := fun q y =>
    inner ℝ (W q.1 q.2.1 (y + (q.2.2, (0 : Pos)))) (rieszKernel α (position y))
  have hGcont : ContinuousOn (fun q : P × ℝ × Pos => ∫ y : Phase, G q y) S' := by
    intro q₀ hq₀
    have hq₀mem : q₀ ∈ S' := hq₀
    obtain ⟨hp₀, ht₀, hx₀⟩ := hq₀
    refine continuousWithinAt_of_dominated (μ := (volume : Measure Phase))
      (F := G)
      (bound := fun y : Phase =>
        Cw * 81 * japaneseBracket (y + (q₀.2.2, (0 : Pos))) ^ (-(8 : ℝ)) *
          ‖rieszKernel α (position y)‖)
      (s := S') (x₀ := q₀) ?_ ?_ ?_ ?_
    · -- strong measurability near q₀
      have hmem : ∀ᶠ q in 𝓝[S'] q₀, q ∈ S' := self_mem_nhdsWithin
      filter_upwards [hmem] with q hqS
      obtain ⟨hpS, htS, hxS⟩ := hqS
      have hWc : Continuous fun y : Phase => W q.1 q.2.1 (y + (q.2.2, (0 : Pos))) := by
        have hmap : Continuous fun y : Phase => (q.1, q.2.1, y + (q.2.2, (0 : Pos))) := by
          fun_prop
        exact hWcont.comp_continuous hmap (fun y => ⟨hpS, htS, Set.mem_univ _⟩)
      have hKmeas : Measurable (fun y : Phase => rieszKernel α (position y)) :=
        (pr_rieszKernel_measurable α).comp
          (measurable_fst : Measurable fun y : Phase => y.1)
      exact (continuous_inner.measurable.comp
        (hWc.measurable.prodMk hKmeas)).aestronglyMeasurable
    · -- domination near q₀
      have hmem : ∀ᶠ q in 𝓝[S'] q₀, q ∈ S' := self_mem_nhdsWithin
      have hball : ∀ᶠ q in 𝓝[S'] q₀, q.2.2 ∈ Metric.ball q₀.2.2 1 := by
        rw [eventually_nhdsWithin_iff]
        have hball' : ∀ᶠ q : P × ℝ × Pos in 𝓝 q₀,
            q.2.2 ∈ Metric.ball q₀.2.2 1 :=
          ((continuous_snd.comp continuous_snd).tendsto q₀).eventually
            (Metric.ball_mem_nhds q₀.2.2 zero_lt_one)
        filter_upwards [hball'] with q hq _
        exact hq
      filter_upwards [hmem, hball] with q hqS hqball
      obtain ⟨hpS, htS, hxS⟩ := hqS
      refine Filter.Eventually.of_forall fun y => ?_
      have hpx : ‖q.2.2 - q₀.2.2‖ ≤ 1 := by
        exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hqball)
      have hdec := hWdec q.1 hpS q.2.1 htS (y + (q.2.2, (0 : Pos)))
      have hshift := m6_jb_shift_le (x₀ := q₀.2.2) (x := q.2.2) hpx y
      have hK0 : 0 ≤ ‖rieszKernel α (position y)‖ := norm_nonneg _
      have hcoef : 0 ≤ Cw * 81 := by positivity
      calc ‖G q y‖
          = ‖inner ℝ (W q.1 q.2.1 (y + (q.2.2, (0 : Pos))))
              (rieszKernel α (position y))‖ := rfl
        _ ≤ ‖W q.1 q.2.1 (y + (q.2.2, (0 : Pos)))‖ *
              ‖rieszKernel α (position y)‖ := norm_inner_le_norm _ _
        _ ≤ (Cw * japaneseBracket (y + (q.2.2, (0 : Pos))) ^ (-(8 : ℝ))) *
              ‖rieszKernel α (position y)‖ :=
            mul_le_mul_of_nonneg_right hdec hK0
        _ ≤ (Cw * (81 * japaneseBracket (y + (q₀.2.2, (0 : Pos))) ^ (-(8 : ℝ)))) *
              ‖rieszKernel α (position y)‖ := by
            refine mul_le_mul_of_nonneg_right ?_ hK0
            exact mul_le_mul_of_nonneg_left hshift hCw0
        _ = Cw * 81 * japaneseBracket (y + (q₀.2.2, (0 : Pos))) ^ (-(8 : ℝ)) *
              ‖rieszKernel α (position y)‖ := by ring
    · exact integrable_jb_kernel_phase_shift_add (α := α) hα
        (Cw * 81) (mul_nonneg hCw0 (by norm_num)) q₀.2.2
    · -- a.e. continuity in q
      refine Filter.Eventually.of_forall fun y => ?_
      have hmap : Continuous fun q : P × ℝ × Pos =>
          (q.1, q.2.1, y + (q.2.2, (0 : Pos))) := by fun_prop
      have hWc : ContinuousOn (fun q : P × ℝ × Pos =>
          W q.1 q.2.1 (y + (q.2.2, (0 : Pos)))) S' :=
        hWcont.comp hmap.continuousOn (fun q hq => ⟨hq.1, hq.2.1, Set.mem_univ _⟩)
      have hinner : Continuous fun w : Pos => inner ℝ w (rieszKernel α (position y)) := by
        rw [show (fun w : Pos => inner ℝ w (rieszKernel α (position y))) =
            fun w => inner ℝ (rieszKernel α (position y)) w from
              funext fun w => real_inner_comm _ _]
        exact (innerSL ℝ (rieszKernel α (position y))).continuous
      have hcomp := hinner.comp_continuousOn hWc
      exact hcomp.continuousWithinAt (x := q₀) hq₀mem
  refine hGcont.congr fun q hq => ?_
  exact convRiesz_eq_shift α (W q.1) q.2.1 q.2.2
/-! ## Joint continuity of the field part and `physAct` -/

lemma fieldPhys_param_continuous
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (h : C2Profile α T f) (hα : IsRieszExponent α)
    {S : Set P} {U : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hUcont : ContinuousOn (fun q : P × ℝ × Phase => U q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))))
    (hUbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase, |U p t y| ≤ A) :
    ContinuousOn (fun q : P × ℝ => fieldPhys α f q.2 (U q.1 q.2))
      (S ×ˢ (profileTimeInterval T)) := by
  set S' : Set (P × ℝ) := S ×ˢ profileTimeInterval T with hS'
  obtain ⟨CE, hCE0, hCE⟩ := pr_field_bounded h
  obtain ⟨Cg, hCg0, hCg⟩ := velGrad_decay h
  let C : ℝ := A * Cg * CE
  have hC0 : 0 ≤ C := by positivity
  have hjb : Integrable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ)))
      (volume : Measure Phase) := pr_jb_rpow_integrable (r := 8) (by norm_num)
  have hint : Integrable (fun y : Phase => C * japaneseBracket y ^ (-(8 : ℝ)))
      (volume : Measure Phase) := hjb.const_mul C
  let G : P × ℝ → Phase → ℝ := fun q y =>
    inner ℝ (U q.1 q.2 (y) • velGrad f q.2 y) (rieszField α f q.2 (position y))
  have hcont : ContinuousOn (fun q : P × ℝ => ∫ y : Phase, G q y) S' := by
    intro q₀ hq₀
    have hq₀mem : q₀ ∈ S' := hq₀
    obtain ⟨hp₀, ht₀⟩ := hq₀
    refine continuousWithinAt_of_dominated (μ := (volume : Measure Phase))
      (F := G)
      (bound := fun y : Phase => C * japaneseBracket y ^ (-(8 : ℝ)))
      (s := S') (x₀ := q₀) ?_ ?_ hint ?_
    · have hmem : ∀ᶠ q in 𝓝[S'] q₀, q ∈ S' := self_mem_nhdsWithin
      filter_upwards [hmem] with q hqS
      obtain ⟨hpS, htS⟩ := hqS
      have hUc : Continuous fun y : Phase => U q.1 q.2 y := by
        have hmap : Continuous fun y : Phase => (q.1, q.2, y) := by fun_prop
        exact hUcont.comp_continuous hmap (fun y => ⟨hpS, htS, Set.mem_univ _⟩)
      have hVc : Continuous fun y : Phase => velGrad f q.2 y :=
        velGrad_continuous_fixed h htS
      have hEc : Continuous fun y : Phase => rieszField α f q.2 (position y) :=
        (rieszField_continuous_fixed hα h htS).comp
          (continuous_fst : Continuous fun y : Phase => y.1)
      exact (continuous_inner.measurable.comp
        ((hUc.smul hVc).measurable.prodMk hEc.measurable)).aestronglyMeasurable
    · have hmem : ∀ᶠ q in 𝓝[S'] q₀, q ∈ S' := self_mem_nhdsWithin
      filter_upwards [hmem] with q hqS
      obtain ⟨hpS, htS⟩ := hqS
      refine Filter.Eventually.of_forall fun y => ?_
      have hUle : ‖U q.1 q.2 y‖ ≤ A := by
        simpa [Real.norm_eq_abs] using hUbd q.1 hpS q.2 htS y
      have hV := hCg q.2 htS y
      have hE := hCE q.2 htS (position y)
      have hjb0 : 0 ≤ japaneseBracket y ^ (-(8 : ℝ)) :=
        Real.rpow_nonneg (japaneseBracket_pos y).le _
      calc ‖G q y‖
          ≤ ‖U q.1 q.2 y • velGrad f q.2 y‖ * ‖rieszField α f q.2 (position y)‖ :=
            norm_inner_le_norm _ _
        _ = ‖U q.1 q.2 y‖ * ‖velGrad f q.2 y‖ * ‖rieszField α f q.2 (position y)‖ := by
            rw [norm_smul]
        _ ≤ A * (Cg * japaneseBracket y ^ (-(8 : ℝ))) * CE := by
            refine mul_le_mul ?_ hE (norm_nonneg _) (by positivity)
            exact mul_le_mul hUle hV (norm_nonneg _) hA0
        _ = C * japaneseBracket y ^ (-(8 : ℝ)) := by
            dsimp [C]; ring
    · refine Filter.Eventually.of_forall fun y => ?_
      have hmap : Continuous fun q : P × ℝ => (q.1, q.2, y) := by fun_prop
      have hUc : ContinuousOn (fun q : P × ℝ => U q.1 q.2 y) S' :=
        hUcont.comp hmap.continuousOn (fun q hq => ⟨hq.1, hq.2, Set.mem_univ _⟩)
      have hVc : ContinuousOn (fun q : P × ℝ => velGrad f q.2 y) S' :=
        (velGrad_joint_continuousOn h).comp
          (f := fun q : P × ℝ => (q.2, y))
          ((continuous_snd.prodMk continuous_const).continuousOn)
          (fun q hq => ⟨hq.2, Set.mem_univ _⟩)
      have hEc : ContinuousOn (fun q : P × ℝ => rieszField α f q.2 (position y)) S' :=
        (rieszField_continuousOn hα h).comp
          (f := fun q : P × ℝ => (q.2, position y))
          ((continuous_snd.prodMk continuous_const).continuousOn)
          (fun q hq => ⟨hq.2, Set.mem_univ _⟩)
      exact (continuous_inner.comp_continuousOn ((hUc.smul hVc).prodMk hEc)).continuousWithinAt
        (x := q₀) hq₀mem
  refine hcont.congr fun q hq => ?_
  unfold fieldPhys
  rfl

lemma conv_component_continuous
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (h : C2Profile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ)
    {S : Set P} {U : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hUcont : ContinuousOn (fun q : P × ℝ × Phase => U q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))))
    (hUbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase, |U p t y| ≤ A) :
    ContinuousOn (fun q : P × ℝ × Phase =>
      convRiesz α (fun _ y => U q.1 q.2.1 y • velGrad f q.2.1 y) q.2.1
        (position (Φ q.2.1 0 q.2.2)))
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
  obtain ⟨Cg, hCg0, hCg⟩ := velGrad_decay h
  let W : P → ℝ → Phase → Pos := fun p t y => U p t y • velGrad f t y
  have hVel : ContinuousOn (fun q : P × ℝ × Phase => velGrad f q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
    (velGrad_joint_continuousOn h).comp
      (f := fun q : P × ℝ × Phase => (q.2.1, q.2.2))
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.2.1, Set.mem_univ _⟩)
  have hWcont : ContinuousOn (fun q : P × ℝ × Phase => W q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
    hUcont.smul hVel
  have hCw0 : 0 ≤ A * Cg := mul_nonneg hA0 hCg0
  have hWdec : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase,
      ‖W p t y‖ ≤ (A * Cg) * japaneseBracket y ^ (-(8 : ℝ)) := by
    intro p hp t ht y
    change ‖U p t y • velGrad f t y‖ ≤ (A * Cg) * japaneseBracket y ^ (-(8 : ℝ))
    rw [norm_smul]
    have hu : ‖U p t y‖ ≤ A := by simpa [Real.norm_eq_abs] using hUbd p hp t ht y
    calc ‖U p t y‖ * ‖velGrad f t y‖
        ≤ A * (Cg * japaneseBracket y ^ (-(8 : ℝ))) :=
          mul_le_mul hu (hCg t ht y) (norm_nonneg _) hA0
      _ = (A * Cg) * japaneseBracket y ^ (-(8 : ℝ)) := by ring
  have hconv : ContinuousOn (fun q : P × ℝ × Pos =>
      convRiesz α (W q.1) q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Pos))) :=
    convRiesz_joint_continuousOn (α := α) (T := T) (f := f) (Φ := Φ)
      (P := P) hα hframe (S := S) (W := W) hCw0 hWcont hWdec
  have hmap : ContinuousOn (fun q : P × ℝ × Phase =>
      (q.1, q.2.1, position (Φ q.2.1 0 q.2.2)))
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
    have h1 : ContinuousOn (fun q : P × ℝ × Phase => q.1)
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
      continuous_fst.continuousOn
    have h2 : ContinuousOn (fun q : P × ℝ × Phase => q.2.1)
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
      (continuous_fst.comp continuous_snd).continuousOn
    have hΦcont : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
      hframe.characteristics.contDiffOn.continuousOn
    have hΦ' : ContinuousOn (fun q : P × ℝ × Phase => Φ q.2.1 0 q.2.2)
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
      hΦcont.comp (f := fun q : P × ℝ × Phase => (q.2.1, q.2.2))
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun q hq => ⟨hq.2.1, Set.mem_univ _⟩)
    have h3 : ContinuousOn (fun q : P × ℝ × Phase => position (Φ q.2.1 0 q.2.2))
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
      (continuous_fst : Continuous fun x : Phase => x.1).comp_continuousOn hΦ'
    exact h1.prodMk (h2.prodMk h3)
  exact ContinuousOn.comp
    (f := fun q : P × ℝ × Phase => (q.1, q.2.1, position (Φ q.2.1 0 q.2.2)))
    (s := S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
    (t := S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Pos)))
    (g := fun r : P × ℝ × Pos => convRiesz α (W r.1) r.2.1 r.2.2)
    hconv hmap (fun q hq => ⟨hq.1, hq.2.1, Set.mem_univ _⟩)

lemma field_component_continuous
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (h : C2Profile α T f) (hα : IsRieszExponent α)
    {S : Set P} {U : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hUcont : ContinuousOn (fun q : P × ℝ × Phase => U q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))))
    (hUbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase, |U p t y| ≤ A) :
    ContinuousOn (fun q : P × ℝ × Phase => fieldPhys α f q.2.1 (U q.1 q.2.1))
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
  have hfield := fieldPhys_param_continuous (α := α) (T := T) (f := f)
    h hα (S := S) (U := U) hA0 hUcont hUbd
  have hmapf : ContinuousOn (fun q : P × ℝ × Phase => (q.1, q.2.1))
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
    continuous_fst.continuousOn.prodMk (continuous_fst.comp continuous_snd).continuousOn
  exact ContinuousOn.comp
    (f := fun q : P × ℝ × Phase => (q.1, q.2.1))
    (s := S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
    (t := S ×ˢ (profileTimeInterval T))
    (g := fun r : P × ℝ => fieldPhys α f r.2 (U r.1 r.2))
    hfield hmapf (fun q hq => ⟨hq.1, hq.2.1⟩)

lemma physAct_param_continuous
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (h : C2Profile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ)
    {S : Set P} {U : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hUcont : ContinuousOn (fun q : P × ℝ × Phase => U q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))))
    (hUbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase, |U p t y| ≤ A) :
    ContinuousOn (fun q : P × ℝ × Phase => physAct α f Φ q.2.1 (U q.1 q.2.1) q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
  have hconv := conv_component_continuous (α := α) (T := T) (f := f) (Φ := Φ)
    (P := P) h hα hframe (S := S) (U := U) hA0 hUcont hUbd
  have hfield := field_component_continuous (α := α) (T := T) (f := f)
    (P := P) h hα (S := S) (U := U) hA0 hUcont hUbd
  refine (hconv.sub hfield).congr fun q hq => ?_
  obtain ⟨hpS, htS, hxS⟩ := hq
  have hUc : Continuous fun y : Phase => U q.1 q.2.1 y := by
    have hmap : Continuous fun y : Phase => (q.1, q.2.1, y) := by fun_prop
    exact hUcont.comp_continuous hmap (fun y => ⟨hpS, htS, Set.mem_univ _⟩)
  exact physAct_eq_conv_sub h hα hframe htS hUc hA0 (hUbd q.1 hpS q.2.1 htS) q.2.2

/-! ## Fixed-frame transposed action and uniform bound -/

/-- The transposed pulled-back kernel action on a fixed-frame test `g`. -/
noncomputable def genAct (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (g : Phase → ℝ) (z : Phase) : ℝ :=
  physAct α f Φ t (fun y : Phase => g (Φ 0 t y)) z

lemma genAct_eq_transposed (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (g : Phase → ℝ) (z : Phase) :
    genAct α f Φ t g z =
      ∫ z' : Phase, transposedKernel (pulledBackKernel α f Φ t) z z' * g z'
        ∂(vlasovMeasure f 0) := by
  unfold genAct physAct
  exact (integral_transposedKernel_pulledBack_eq hframe ht z g).symm

lemma genAct_bound (h : C2Profile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ)
    {g : Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hg : ∀ z : Phase, |g z| ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖genAct α f Φ t g z‖ ≤ M * A := by
  obtain ⟨C, hCtop, hbound⟩ := pulledBackKernel_uniform_schur h hα hframe
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun t ht z => ?_⟩
  rw [genAct_eq_transposed hframe ht g z]
  set K : Phase → Phase → ℝ := transposedKernel (pulledBackKernel α f Φ t) with hK
  have hKcol : ∫⁻ z', ‖K z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C := by
    simpa [K, transposedKernel] using (hbound t ht z).2 z
  have hlin : ∫⁻ z', ENNReal.ofReal ‖K z z' * g z'‖ ∂(vlasovMeasure f 0) ≤
      C * ENNReal.ofReal A := by
    calc ∫⁻ z', ENNReal.ofReal ‖K z z' * g z'‖ ∂(vlasovMeasure f 0)
        ≤ ∫⁻ z', ‖K z z'‖ₑ * ENNReal.ofReal A ∂(vlasovMeasure f 0) := by
          refine lintegral_mono fun z' => ?_
          rw [Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
            Real.eNorm_eq_ofReal_abs]
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hg z')) (by positivity)
      _ = (∫⁻ z', ‖K z z'‖ₑ ∂(vlasovMeasure f 0)) * ENNReal.ofReal A := by
          rw [lintegral_mul_const' (μ := vlasovMeasure f 0) (ENNReal.ofReal A) (fun z' => ‖K z z'‖ₑ) ENNReal.ofReal_ne_top]
      _ ≤ C * ENNReal.ofReal A := by
          exact mul_le_mul_of_nonneg_right hKcol (by positivity)
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hCtop.ne ENNReal.ofReal_ne_top) hlin
  refine (norm_integral_le_lintegral_norm (fun z' => K z z' * g z')).trans ?_
  refine hto.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0]

lemma genAct_param_continuous
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (h : C2Profile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ)
    {S : Set P} {g : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hgcont : ContinuousOn (fun q : P × ℝ × Phase => g q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))))
    (hgbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      |g p t z| ≤ A) :
    ContinuousOn (fun q : P × ℝ × Phase =>
      genAct α f Φ q.2.1 (g q.1 q.2.1) q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
  let U : P → ℝ → Phase → ℝ := fun p t y => g p t (Φ 0 t y)
  have hUcont : ContinuousOn (fun q : P × ℝ × Phase => U q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
    have hΦ : ContinuousOn (fun q : P × ℝ × Phase => Φ 0 q.2.1 q.2.2)
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
      have hb : ContinuousOn (fun p : ℝ × Phase => Φ 0 p.1 p.2)
          (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
        hframe.characteristics.contDiffOn_backward.continuousOn
      exact hb.comp
        (f := fun q : P × ℝ × Phase => (q.2.1, q.2.2))
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun q hq => ⟨hq.2.1, Set.mem_univ _⟩)
    have hmap : ContinuousOn (fun q : P × ℝ × Phase => (q.1, q.2.1, Φ 0 q.2.1 q.2.2))
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
      exact continuousOn_fst.prodMk
        ((continuous_fst.comp continuous_snd).continuousOn.prodMk hΦ)
    exact hgcont.comp hmap (fun q hq => ⟨hq.1, hq.2.1, Set.mem_univ _⟩)
  have hUbd : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ y : Phase, |U p t y| ≤ A :=
    fun p hp t ht y => hgbd p hp t ht (Φ 0 t y)
  have hres := physAct_param_continuous (α := α) (T := T) (f := f) (Φ := Φ)
    (P := P) h hα hframe (S := S) (U := U) hA0 hUcont hUbd
  refine hres.congr fun q hq => ?_
  rfl

lemma genAct_bound_uniform (h : C2Profile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : Phase → ℝ) (A : ℝ), 0 ≤ A →
      (∀ z : Phase, |g z| ≤ A) → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        ‖genAct α f Φ t g z‖ ≤ M * A := by
  obtain ⟨C, hCtop, hbound⟩ := pulledBackKernel_uniform_schur h hα hframe
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun g A hA0 hg t ht z => ?_⟩
  rw [genAct_eq_transposed hframe ht g z]
  set K : Phase → Phase → ℝ := transposedKernel (pulledBackKernel α f Φ t) with hK
  have hKcol : ∫⁻ z', ‖K z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C := by
    simpa [K, transposedKernel] using (hbound t ht z).2 z
  have hlin : ∫⁻ z', ENNReal.ofReal ‖K z z' * g z'‖ ∂(vlasovMeasure f 0) ≤
      C * ENNReal.ofReal A := by
    calc ∫⁻ z', ENNReal.ofReal ‖K z z' * g z'‖ ∂(vlasovMeasure f 0)
        ≤ ∫⁻ z', ‖K z z'‖ₑ * ENNReal.ofReal A ∂(vlasovMeasure f 0) := by
          refine lintegral_mono fun z' => ?_
          rw [Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
            Real.eNorm_eq_ofReal_abs]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hg z')) (by positivity)
      _ = (∫⁻ z', ‖K z z'‖ₑ ∂(vlasovMeasure f 0)) * ENNReal.ofReal A := by
          rw [lintegral_mul_const' (μ := vlasovMeasure f 0) (ENNReal.ofReal A)
            (fun z' => ‖K z z'‖ₑ) ENNReal.ofReal_ne_top]
      _ ≤ C * ENNReal.ofReal A :=
          mul_le_mul_of_nonneg_right hKcol (by positivity)
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hCtop.ne ENNReal.ofReal_ne_top) hlin
  refine (norm_integral_le_lintegral_norm (fun z' => K z z' * g z')).trans ?_
  refine hto.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0]

lemma genAct_param_continuous_Icc
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (h : C2Profile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) (hT0 : 0 ≤ T)
    {S : Set P} {g : P → ℝ → Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hgcont : ContinuousOn (fun q : P × ℝ × Phase => g q.1 q.2.1 q.2.2)
      (S ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))))
    (hgbd : ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      |g p t z| ≤ A) :
    ContinuousOn (fun q : P × ℝ × Phase =>
      genAct α f Φ q.2.1 (g q.1 q.2.1) q.2.2)
      (S ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
  let proj : ℝ → ℝ := fun s => (Set.projIcc (0 : ℝ) T hT0 s : ℝ)
  have hproj_cont : Continuous proj :=
    continuous_subtypeVal.comp (continuous_projIcc (h := hT0))
  have hproj_mem : ∀ s : ℝ, proj s ∈ Set.Icc (0 : ℝ) T :=
    fun s => (Set.projIcc (0 : ℝ) T hT0 s).2
  have hproj_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, proj s = s := by
    intro s hs
    change (Set.projIcc (0 : ℝ) T hT0 s : ℝ) = s
    rw [Set.projIcc_of_mem hT0 hs]
  let gext : P → ℝ → Phase → ℝ := fun p t z => g p (proj t) z
  have hgext_cont : ContinuousOn (fun q : P × ℝ × Phase => gext q.1 q.2.1 q.2.2)
      (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
    have hmap : ContinuousOn (fun q : P × ℝ × Phase => (q.1, proj q.2.1, q.2.2))
        (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) := by
      have h1 : ContinuousOn (fun q : P × ℝ × Phase => q.1)
          (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
        continuous_fst.continuousOn
      have h2 : ContinuousOn (fun q : P × ℝ × Phase => proj q.2.1)
          (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
        (hproj_cont.comp (continuous_fst.comp continuous_snd)).continuousOn
      have h3 : ContinuousOn (fun q : P × ℝ × Phase => q.2.2)
          (S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :=
        (continuous_snd.comp continuous_snd).continuousOn
      exact h1.prodMk (h2.prodMk h3)
    exact ContinuousOn.comp
      (f := fun q : P × ℝ × Phase => (q.1, proj q.2.1, q.2.2))
      (s := S ×ˢ (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
      (t := S ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)))
      (g := fun r : P × ℝ × Phase => g r.1 r.2.1 r.2.2)
      hgcont hmap (fun q hq => ⟨hq.1, hproj_mem q.2.1, Set.mem_univ _⟩)
  have hgbd_ext : ∀ p ∈ S, ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      |gext p t z| ≤ A := fun p hp t ht z => hgbd p hp (proj t) (hproj_mem t) z
  have hres := genAct_param_continuous (α := α) (T := T) (f := f) (Φ := Φ)
    (P := P) h hα hframe (S := S) (g := gext) hA0 hgext_cont hgbd_ext
  have hresQ : ContinuousOn (fun q : P × ℝ × Phase =>
      genAct α f Φ q.2.1 (gext q.1 q.2.1) q.2.2)
      (S ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) :=
    hres.mono (by
      intro q hq
      exact ⟨hq.1, mem_profileTimeInterval_of_mem_processTimeInterval hq.2.1, Set.mem_univ _⟩)
  refine hresQ.congr fun q hq => ?_
  simp only [gext, hproj_eq q.2.1 hq.2.1]
lemma integrable_linK_mul (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (w0 : Phase) {u : Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (huc : Continuous u)
    (hu : ∀ y : Phase, |u y| ≤ A) :
    Integrable (fun y : Phase => linearisedKernel α f s y w0 * u y)
      (vlasovMeasure f s) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hframe.isProbabilityMeasure_vlasovMeasure
      (C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase.toC2) hs
  have hL := bf_lin_row hα hbase hs w0
  refine (hL.norm.const_mul A).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact hL.aestronglyMeasurable.mul huc.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    calc |linearisedKernel α f s y w0| * |u y|
        ≤ |linearisedKernel α f s y w0| * A :=
          mul_le_mul_of_nonneg_left (hu y) (abs_nonneg _)
      _ = A * |linearisedKernel α f s y w0| := by ring
      _ = A * ‖linearisedKernel α f s y w0‖ := by rw [Real.norm_eq_abs]

lemma genAct_add (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {g1 g2 : Phase → ℝ} {A1 A2 : ℝ} (hA10 : 0 ≤ A1) (hA20 : 0 ≤ A2)
    (hg1c : Continuous g1) (hg2c : Continuous g2)
    (hg1 : ∀ y : Phase, |g1 y| ≤ A1) (hg2 : ∀ y : Phase, |g2 y| ≤ A2)
    (z : Phase) :
    genAct α f Φ s (fun y => g1 y + g2 y) z =
      genAct α f Φ s g1 z + genAct α f Φ s g2 z := by
  unfold genAct physAct
  have hΦ : Continuous (fun y : Phase => Φ 0 s y) := by
    have hb : ContinuousOn (fun p : ℝ × Phase => Φ 0 p.1 p.2)
        (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
      hframe.characteristics.contDiffOn_backward.continuousOn
    have hmap : Continuous (fun y : Phase => (s, y)) := by fun_prop
    exact hb.comp_continuous hmap (fun y => ⟨hs, Set.mem_univ y⟩)
  have h1c : Continuous (fun y => g1 (Φ 0 s y)) := hg1c.comp hΦ
  have h2c : Continuous (fun y => g2 (Φ 0 s y)) := hg2c.comp hΦ
  have h1b : ∀ y, |g1 (Φ 0 s y)| ≤ A1 := fun y => hg1 (Φ 0 s y)
  have h2b : ∀ y, |g2 (Φ 0 s y)| ≤ A2 := fun y => hg2 (Φ 0 s y)
  have i1 := integrable_linK_mul hbase hα hframe hs (Φ s 0 z) hA10 h1c h1b
  have i2 := integrable_linK_mul hbase hα hframe hs (Φ s 0 z) hA20 h2c h2b
  have hfun : (fun y : Phase => linearisedKernel α f s y (Φ s 0 z) *
        (g1 (Φ 0 s y) + g2 (Φ 0 s y))) =
      fun y => linearisedKernel α f s y (Φ s 0 z) * g1 (Φ 0 s y) +
        linearisedKernel α f s y (Φ s 0 z) * g2 (Φ 0 s y) := by
    funext y; ring
  rw [hfun, integral_add i1 i2]

lemma genAct_sub (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {g1 g2 : Phase → ℝ} {A1 A2 : ℝ} (hA10 : 0 ≤ A1) (hA20 : 0 ≤ A2)
    (hg1c : Continuous g1) (hg2c : Continuous g2)
    (hg1 : ∀ y : Phase, |g1 y| ≤ A1) (hg2 : ∀ y : Phase, |g2 y| ≤ A2)
    (z : Phase) :
    genAct α f Φ s (fun y => g1 y - g2 y) z =
      genAct α f Φ s g1 z - genAct α f Φ s g2 z := by
  unfold genAct physAct
  have hΦ : Continuous (fun y : Phase => Φ 0 s y) := by
    have hb : ContinuousOn (fun p : ℝ × Phase => Φ 0 p.1 p.2)
        (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
      hframe.characteristics.contDiffOn_backward.continuousOn
    have hmap : Continuous (fun y : Phase => (s, y)) := by fun_prop
    exact hb.comp_continuous hmap (fun y => ⟨hs, Set.mem_univ y⟩)
  have h1c : Continuous (fun y => g1 (Φ 0 s y)) := hg1c.comp hΦ
  have h2c : Continuous (fun y => g2 (Φ 0 s y)) := hg2c.comp hΦ
  have h1b : ∀ y, |g1 (Φ 0 s y)| ≤ A1 := fun y => hg1 (Φ 0 s y)
  have h2b : ∀ y, |g2 (Φ 0 s y)| ≤ A2 := fun y => hg2 (Φ 0 s y)
  have i1 := integrable_linK_mul hbase hα hframe hs (Φ s 0 z) hA10 h1c h1b
  have i2 := integrable_linK_mul hbase hα hframe hs (Φ s 0 z) hA20 h2c h2b
  have hfun : (fun y : Phase => linearisedKernel α f s y (Φ s 0 z) *
        (g1 (Φ 0 s y) - g2 (Φ 0 s y))) =
      fun y => linearisedKernel α f s y (Φ s 0 z) * g1 (Φ 0 s y) -
        linearisedKernel α f s y (Φ s 0 z) * g2 (Φ 0 s y) := by
    funext y; ring
  rw [hfun, integral_sub i1 i2]

lemma genAct_tsum (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {g : ℕ → Phase → ℝ} {A : ℕ → ℝ} (hA0 : ∀ n, 0 ≤ A n) (hAsum : Summable A)
    (hgcont : ∀ n, Continuous (g n))
    (hgbd : ∀ n (y : Phase), |g n y| ≤ A n) (z : Phase) :
    genAct α f Φ s (fun y : Phase => ∑' n, g n y) z =
      ∑' n, genAct α f Φ s (g n) z := by
  obtain ⟨M, hM0, hM⟩ := genAct_bound_uniform (α := α) (T := T) (f := f) (Φ := Φ)
    hbase.toC2 hα hframe
  let As : ℝ := ∑' n, A n
  have hAs0 : 0 ≤ As := tsum_nonneg hA0
  have hsum_cont : Continuous (fun y : Phase => ∑' n, g n y) :=
    continuous_tsum hgcont hAsum (fun n y => hgbd n y)
  have hsum_bound : ∀ y : Phase, |∑' n, g n y| ≤ As := by
    intro y
    have habs : Summable (fun n => |g n y|) :=
      Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => hgbd n y) hAsum
    have h := norm_tsum_le_tsum_norm (f := fun n => g n y)
      (by simpa [Real.norm_eq_abs] using habs)
    have h2 : ∑' n, |g n y| ≤ As :=
      Summable.tsum_le_tsum (fun n => hgbd n y) habs hAsum
    calc |∑' n, g n y| = ‖∑' n, g n y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n, |g n y| := h
      _ ≤ As := h2
  let P : ℕ → Phase → ℝ := fun N y => ∑ n ∈ Finset.range N, g n y
  have hPcont : ∀ N, Continuous (P N) := by
    intro N
    exact continuous_finsetSum (Finset.range N) (fun n _ => hgcont n)
  have hPbound : ∀ N y, |P N y| ≤ ∑ n ∈ Finset.range N, A n := by
    intro N y
    calc |P N y| = ‖P N y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑ n ∈ Finset.range N, ‖g n y‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, |g n y| := by simp [Real.norm_eq_abs]
      _ ≤ ∑ n ∈ Finset.range N, A n := Finset.sum_le_sum (fun n _ => hgbd n y)
  have hP_nonneg : ∀ N, 0 ≤ ∑ n ∈ Finset.range N, A n :=
    fun N => Finset.sum_nonneg (fun n _ => hA0 n)
  have hPact : ∀ N, genAct α f Φ s (P N) z =
      ∑ n ∈ Finset.range N, genAct α f Φ s (g n) z := by
    intro N
    induction N with
    | zero =>
      have hzero : P 0 = fun _ => 0 := by funext y; simp [P]
      have h0 := hM (fun _ => (0 : ℝ)) 0 le_rfl (fun y => by simp) s hs z
      have hgen0 : genAct α f Φ s (fun _ => (0 : ℝ)) z = 0 := by
        have hb := hM (fun _ => (0 : ℝ)) 0 le_rfl (fun y => by simp) s hs z
        have hnorm0 : ‖genAct α f Φ s (fun _ => (0 : ℝ)) z‖ ≤ 0 := by
          simpa using hb
        exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
      rw [hzero, hgen0]
      simp
    | succ N ih =>
      have hPN : P (N + 1) = fun y => P N y + g N y := by
        funext y; simp [P, Finset.sum_range_succ]
      have hbN : 0 ≤ ∑ n ∈ Finset.range N, A n := hP_nonneg N
      have hcont_gN : Continuous (g N) := hgcont N
      have hb_gN : ∀ y, |g N y| ≤ A N := hgbd N
      rw [hPN]
      rw [genAct_add hbase hα hframe hs hbN (hA0 N) (hPcont N) hcont_gN
        (hPbound N) hb_gN z, ih, Finset.sum_range_succ]
  -- convergence of `genAct (P N) z` to the left side
  have htailA : Tendsto (fun N : ℕ => ∑' n, A (n + N)) atTop (𝓝 0) := by
    have hpart := hAsum.hasSum.tendsto_sum_nat
    have hlim : Tendsto (fun N : ℕ => As - ∑ n ∈ Finset.range N, A n)
        atTop (𝓝 (As - As)) := tendsto_const_nhds.sub hpart
    have hEq : ∀ N, As - ∑ n ∈ Finset.range N, A n = ∑' n, A (n + N) := by
      intro N
      have hsplit := hAsum.sum_add_tsum_nat_add N
      dsimp [As]
      linarith
    have hlim' : Tendsto (fun N : ℕ => As - ∑ n ∈ Finset.range N, A n) atTop (𝓝 0) := by
      simpa using hlim
    simpa [hEq] using hlim'
  have hleft : Tendsto (fun N : ℕ => genAct α f Φ s (P N) z) atTop
      (𝓝 (genAct α f Φ s (fun y : Phase => ∑' n, g n y) z)) := by
    have hdiff_eq : ∀ N,
        genAct α f Φ s (P N) z - genAct α f Φ s (fun y => ∑' n, g n y) z =
          - genAct α f Φ s (fun y => (∑' n, g n y) - P N y) z := by
      intro N
      have hsub := genAct_sub hbase hα hframe hs hAs0 (hP_nonneg N)
        hsum_cont (hPcont N) hsum_bound (hPbound N) z
      linarith
    have hbound_diff : ∀ N,
        ‖genAct α f Φ s (fun y => (∑' n, g n y) - P N y) z‖ ≤
          M * (∑' n, A (n + N)) := by
      intro N
      have hcont : Continuous (fun y : Phase => (∑' n, g n y) - P N y) :=
        hsum_cont.sub (hPcont N)
      have hgb : ∀ y : Phase, |(∑' n, g n y) - P N y| ≤ ∑' n, A (n + N) := by
        intro y
        have habs_y : Summable (fun n => |g n y|) :=
          Summable.of_nonneg_of_le (f := A) (g := fun n => |g n y|)
            (fun n => abs_nonneg _) (fun n => hgbd n y) hAsum
        have hg_sumable : Summable (fun n => g n y) :=
          Summable.of_norm_bounded habs_y (fun n => by rw [Real.norm_eq_abs])
        have hsplit := hg_sumable.sum_add_tsum_nat_add N
        have hEq : (∑' n, g n y) - P N y = ∑' n, g (n + N) y := by
          dsimp [P]
          linarith
        rw [hEq]
        have habs : Summable (fun n => |g (n + N) y|) :=
          Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => hgbd (n+N) y)
            (hAsum.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun n : ℕ => n + N)))
        have hnorm := norm_tsum_le_tsum_norm (f := fun n => g (n + N) y)
          (by simpa [Real.norm_eq_abs] using habs)
        have hle : ∑' n, |g (n + N) y| ≤ ∑' n, A (n + N) :=
          Summable.tsum_le_tsum (fun n => hgbd (n + N) y) habs
            (hAsum.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun n : ℕ => n + N)))
        calc |∑' n, g (n + N) y| = ‖∑' n, g (n + N) y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' n, |g (n + N) y| := hnorm
          _ ≤ ∑' n, A (n + N) := hle
      have hb := hM (fun y => (∑' n, g n y) - P N y)
        (∑' n, A (n + N)) (tsum_nonneg (fun n => hA0 (n + N))) hgb s hs z
      simpa [hcont] using hb
    have hlimzero : Tendsto (fun N : ℕ =>
        genAct α f Φ s (fun y => (∑' n, g n y) - P N y) z) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall hbound_diff) ?_
      simpa using htailA.const_mul M
    -- from diff = -genAct(...) ->0, get genAct P -> genAct sum
    have hneg : Tendsto (fun N : ℕ =>
        -(genAct α f Φ s (fun y => (∑' n, g n y) - P N y) z)) atTop (𝓝 0) := by
      simpa using hlimzero.neg
    have hsum_lim : Tendsto (fun N : ℕ =>
        genAct α f Φ s (fun y => ∑' n, g n y) z +
          -(genAct α f Φ s (fun y => (∑' n, g n y) - P N y) z)) atTop
        (𝓝 (genAct α f Φ s (fun y => ∑' n, g n y) z + 0)) :=
      tendsto_const_nhds.add hneg
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' (Eventually.of_forall fun N => ?_)
    have h := hdiff_eq N
    linarith
  -- convergence of the right-hand partial sums
  have hright : Tendsto (fun N : ℕ => genAct α f Φ s (P N) z) atTop
      (𝓝 (∑' n, genAct α f Φ s (g n) z)) := by
    have hgen_summable : Summable (fun n => genAct α f Φ s (g n) z) := by
      refine Summable.of_norm_bounded (hAsum.mul_left M) (fun n => ?_)
      have hb := hM (g n) (A n) (hA0 n) (fun y => hgbd n y) s hs z
      simpa [Real.norm_eq_abs] using hb
    have h := hgen_summable.hasSum.tendsto_sum_nat
    have hfun : (fun N : ℕ => ∑ n ∈ Finset.range N, genAct α f Φ s (g n) z) =
        fun N => genAct α f Φ s (P N) z := by
      funext N
      exact (hPact N).symm
    simpa [hfun] using h
  exact tendsto_nhds_unique hleft hright

end RieszChaos.ProofsB
