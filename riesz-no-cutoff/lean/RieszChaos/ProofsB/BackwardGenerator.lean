module

public import RieszChaos.ProofsB.BackwardTestDyson
public import RieszChaos.ProofsB.BackwardAction
public import RieszChaos.ProofsB.RowBound

/-!
# Assembling the `CbOne` endomorphism of the backward generator

Using the physical-variable identity `bp_kernelAct_eq_conv`, the transposed
pulled-back kernel action `bp_act f Φ t g` is `C¹` in `z` with a uniform
`C_b^1` bound proportional to the `C_b^1` bound of `g`.  This yields a
bounded linear endomorphism `G t : CbOne →L CbOne` realizing the action.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

noncomputable section

/-! ## The kernel action on a phase function -/

/-- The transposed pulled-back kernel action on a test function `g`. -/
def bp_act (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (g : Phase → ℝ) (z : Phase) : ℝ :=
  ∫ z' : Phase, transposedKernel (pulledBackKernel 2 f Φ t) z z' * g z'
    ∂(vlasovMeasure f 0)

lemma bp_act_eq_conv {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A) (hgd : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A)
    (z : Phase) :
    bp_act f Φ t g z =
      - bp_rieszConv (bp_Hv f Φ t g) (position (Φ t 0 z)) - bp_Epart f Φ t g :=
  bp_kernelAct_eq_conv hbase hframe ht hg0 hgval z

lemma bp_act_continuous_phase {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A)
    (hgd : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) :
    ContDiff ℝ 1 (bp_act f Φ t g) := by
  have hfun : bp_act f Φ t g =
      fun z : Phase => - bp_rieszConv (bp_Hv f Φ t g) (position (Φ t 0 z))
        - bp_Epart f Φ t g := by
    funext z
    exact bp_act_eq_conv hbase hframe ht hg0 hgval hgd z
  rw [hfun]
  obtain ⟨C1, hC10, hC1⟩ := bp_Hv_fderiv_norm_le hbase hframe ht hg0 hgval hgd
  obtain ⟨C2, hC20, hC2int, hC2pt, hC2L1⟩ := bp_Hv_integrable_and_norm_le hbase hframe ht hg0 hgval hgd
  have hHcd : ContDiff ℝ 1 (bp_Hv f Φ t g) := bp_Hv_contDiff hbase hframe ht hg0 hgval hgd
  have hHint : Integrable (bp_Hv f Φ t g) (volume : Measure Pos) := hC2int
  have hconv : ContDiff ℝ 1 (bp_rieszConv (bp_Hv f Φ t g)) :=
    bp_rieszConv_contDiff hHcd hC1 hHint
  have hx : ContDiff ℝ 1 (fun z : Phase => position (Φ t 0 z)) :=
    (ContinuousLinearMap.fst ℝ Pos Pos).contDiff.comp (bp_flow_contDiff hframe ht)
  have hcomp : ContDiff ℝ 1 (fun z : Phase =>
      bp_rieszConv (bp_Hv f Φ t g) (position (Φ t 0 z))) :=
    hconv.comp hx
  exact (hcomp.neg.sub contDiff_const)

/-- Derivative bound for the kernel action in `z`. -/
theorem bp_act_fderiv_norm_le_uniform {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ (g : Phase → ℝ) (A : ℝ),
      ContDiff ℝ 1 g → (∀ z : Phase, |g z| ≤ A) → (∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) →
      ∀ z : Phase, ‖fderiv ℝ (bp_act f Φ t g) z‖ ≤ C * A := by
  obtain ⟨C1, hC10, hC1u⟩ := bp_Hv_fderiv_norm_le_uniform hbase hframe
  obtain ⟨C2, hC20, hC2u⟩ := bp_Hv_integrable_and_norm_le_uniform hbase hframe
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := bp_flow_fderiv_bound hbase hframe
  set Kn : ℝ := ∫ z : Pos, ‖rkNear 2 z‖ ∂(volume : Measure Pos) with hKn
  have hKn0 : 0 ≤ Kn := integral_nonneg fun z => norm_nonneg _
  refine ⟨(C1 * Kn + bp_rkFarDerivBound * C2) * MΦ,
    mul_nonneg (add_nonneg (mul_nonneg hC10 hKn0)
      (mul_nonneg bp_rkFarDerivBound_nonneg hC20)) hMΦ0, ?_⟩
  intro t ht g A hg0 hgval hgd
  have hC1 : ∀ x : Pos, ‖fderiv ℝ (bp_Hv f Φ t g) x‖ ≤ C1 * A :=
    hC1u t ht g A hg0 hgval hgd
  obtain ⟨hC2int, hC2pt, hC2L1⟩ := hC2u t ht g A hg0 hgval hgd
  have hMΦt : ∀ w : Phase, ‖fderiv ℝ (fun y : Phase => Φ t 0 y) w‖ ≤ MΦ :=
    fun w => hMΦ t ht w
  have hHcd : ContDiff ℝ 1 (bp_Hv f Φ t g) := bp_Hv_contDiff hbase hframe ht hg0 hgval hgd
  have hx_cd : ContDiff ℝ 1 (fun z : Phase => position (Φ t 0 z)) :=
    (ContinuousLinearMap.fst ℝ Pos Pos).contDiff.comp (bp_flow_contDiff hframe ht)
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  have hConvD : ∀ x : Pos, ‖fderiv ℝ (bp_rieszConv (bp_Hv f Φ t g)) x‖ ≤
      (C1 * Kn + bp_rkFarDerivBound * C2) * A := by
    intro x
    have h := bp_rieszConv_fderiv_norm_le hHcd hC1 hC2int x
    have h2 : bp_rkFarDerivBound * (∫ y : Pos, ‖bp_Hv f Φ t g y‖ ∂(volume : Measure Pos)) ≤
        bp_rkFarDerivBound * (C2 * A) :=
      mul_le_mul_of_nonneg_left hC2L1 bp_rkFarDerivBound_nonneg
    calc ‖fderiv ℝ (bp_rieszConv (bp_Hv f Φ t g)) x‖
        ≤ C1 * A * Kn + bp_rkFarDerivBound *
            (∫ y : Pos, ‖bp_Hv f Φ t g y‖ ∂(volume : Measure Pos)) := by
          simpa [hKn] using h
      _ ≤ C1 * A * Kn + bp_rkFarDerivBound * (C2 * A) := by linarith
      _ = (C1 * Kn + bp_rkFarDerivBound * C2) * A := by ring
  intro z
  have hderiv_x : HasFDerivAt (fun z' : Phase => position (Φ t 0 z'))
      (fderiv ℝ (fun z' : Phase => position (Φ t 0 z')) z) z :=
    ((hx_cd.differentiable one_ne_zero) z).hasFDerivAt
  have hderiv_conv : HasFDerivAt (fun w : Pos => bp_rieszConv (bp_Hv f Φ t g) w)
      (fderiv ℝ (bp_rieszConv (bp_Hv f Φ t g)) (position (Φ t 0 z))) (position (Φ t 0 z)) :=
    ((bp_rieszConv_contDiff hHcd hC1 hC2int).differentiable one_ne_zero _).hasFDerivAt
  have hfd_comp := hderiv_conv.comp z hderiv_x
  have hEq : bp_act f Φ t g =
      fun z' : Phase => - bp_rieszConv (bp_Hv f Φ t g) (position (Φ t 0 z'))
        - bp_Epart f Φ t g := by
    funext z'
    exact bp_act_eq_conv hbase hframe ht hg0 hgval hgd z'
  have hfd_full : HasFDerivAt (fun z' : Phase =>
      - bp_rieszConv (bp_Hv f Φ t g) (position (Φ t 0 z')) - bp_Epart f Φ t g)
      (-(fderiv ℝ (bp_rieszConv (bp_Hv f Φ t g)) (position (Φ t 0 z)) ∘SL
        fderiv ℝ (fun z' : Phase => position (Φ t 0 z')) z)) z := by
    have hconst : HasFDerivAt (fun _ : Phase => bp_Epart f Φ t g)
        (0 : Phase →L[ℝ] ℝ) z := hasFDerivAt_const _ _
    have h1 := hfd_comp.neg.sub hconst
    have hfun : ((-(fun w : Pos => bp_rieszConv (bp_Hv f Φ t g) w) ∘
        fun z' : Phase => position (Φ t 0 z')) - fun x : Phase => bp_Epart f Φ t g) =
        fun z' : Phase => - bp_rieszConv (bp_Hv f Φ t g) (position (Φ t 0 z'))
          - bp_Epart f Φ t g := by
      funext x
      rfl
    rw [hfun] at h1
    simpa only [sub_zero] using h1
  rw [hEq, hfd_full.fderiv, norm_neg]
  have hx_bound : ‖fderiv ℝ (fun z' : Phase => position (Φ t 0 z')) z‖ ≤ MΦ := by
    have hΦd : HasFDerivAt (fun y : Phase => Φ t 0 y)
        (fderiv ℝ (fun y : Phase => Φ t 0 y) z) z :=
      (((bp_flow_contDiff hframe ht).differentiable one_ne_zero) z).hasFDerivAt
    have hfst : HasFDerivAt (fun w : Phase => position w)
        (ContinuousLinearMap.fst ℝ Pos Pos) (Φ t 0 z) :=
      (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt
    have hcomp := hfst.comp z hΦd
    have hfdeq : fderiv ℝ (fun z' : Phase => position (Φ t 0 z')) z =
        (ContinuousLinearMap.fst ℝ Pos Pos).comp
          (fderiv ℝ (fun y : Phase => Φ t 0 y) z) := by
      simpa [Function.comp_def, position] using hcomp.fderiv
    rw [hfdeq]
    have h2 := hMΦt z
    have h3 : ‖ContinuousLinearMap.fst ℝ Pos Pos‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [one_mul]
      exact norm_fst_le w
    calc ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
            (fderiv ℝ (fun y : Phase => Φ t 0 y) z)‖
        ≤ ‖ContinuousLinearMap.fst ℝ Pos Pos‖ * ‖fderiv ℝ (fun y : Phase => Φ t 0 y) z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * MΦ := mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
      _ = MΦ := one_mul _
  calc ‖(fderiv ℝ (bp_rieszConv (bp_Hv f Φ t g)) (position (Φ t 0 z))).comp
        (fderiv ℝ (fun z' : Phase => position (Φ t 0 z')) z)‖
      ≤ ‖fderiv ℝ (bp_rieszConv (bp_Hv f Φ t g)) (position (Φ t 0 z))‖ *
          ‖fderiv ℝ (fun z' : Phase => position (Φ t 0 z')) z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((C1 * Kn + bp_rkFarDerivBound * C2) * A) * MΦ := by
        refine mul_le_mul (hConvD (position (Φ t 0 z))) hx_bound (norm_nonneg _)
          (mul_nonneg (add_nonneg (mul_nonneg hC10 hKn0)
            (mul_nonneg bp_rkFarDerivBound_nonneg hC20)) hA0)
    _ = (C1 * Kn + bp_rkFarDerivBound * C2) * MΦ * A := by ring

theorem bp_act_fderiv_norm_le {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A)
    (hgd : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, ‖fderiv ℝ (bp_act f Φ t g) z‖ ≤ C * A := by
  obtain ⟨C, hC0, hC⟩ := bp_act_fderiv_norm_le_uniform hbase hframe
  exact ⟨C, hC0, hC t ht g A hg0 hgval hgd⟩

/-- Uniform `C_b^1` bound for the kernel action. -/
theorem bp_act_isCbOneBound_uniform {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ (g : Phase → ℝ) (A : ℝ),
      ContDiff ℝ 1 g → (∀ z : Phase, |g z| ≤ A) → (∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) →
      IsCbOneBound (bp_act f Φ t g) (C * A) := by
  obtain ⟨Crow, hCrow0, hCrow⟩ := pl_transposedKernel_action_bound hbase hframe
  obtain ⟨Cd, hCd0, hCd⟩ := bp_act_fderiv_norm_le_uniform hbase hframe
  refine ⟨Crow + Cd, add_nonneg hCrow0 hCd0, ?_⟩
  intro t ht g A hg0 hgval hgd
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  have hval : ∀ z : Phase, |bp_act f Φ t g z| ≤ Crow * A := fun z =>
    hCrow t ht g A hA0 hg0.continuous hgval z
  refine ⟨mul_nonneg (add_nonneg hCrow0 hCd0) hA0, ?_, fun z => ?_⟩
  · exact bp_act_continuous_phase hbase hframe ht hg0 hgval hgd
  · calc |bp_act f Φ t g z| + ‖fderiv ℝ (bp_act f Φ t g) z‖
        ≤ Crow * A + Cd * A := add_le_add (hval z) (hCd t ht g A hg0 hgval hgd z)
      _ = (Crow + Cd) * A := by ring

/-- `C_b^1` bound for the kernel action at a fixed time. -/
theorem bp_act_isCbOneBound {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A)
    (hgd : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ IsCbOneBound (bp_act f Φ t g) (C * A) := by
  obtain ⟨C, hC0, hC⟩ := bp_act_isCbOneBound_uniform hbase hframe
  exact ⟨C, hC0, hC t ht g A hg0 hgval hgd⟩

/-! ## Integrability and linearity of the kernel action -/

lemma bp_integrable_kernel_mul {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (z : Phase) {g : Phase → ℝ} {A : ℝ}
    (hg0 : Continuous g) (hgval : ∀ z' : Phase, |g z'| ≤ A) :
    Integrable (fun z' : Phase =>
      transposedKernel (pulledBackKernel 2 f Φ t) z z' * g z') (vlasovMeasure f 0) := by
  have hK := pl_transposedPulledBackKernel_integrable hbase hframe ht z
  have hKn := hK.norm
  have hmeas : AEStronglyMeasurable (fun z' : Phase =>
      transposedKernel (pulledBackKernel 2 f Φ t) z z' * g z') (vlasovMeasure f 0) :=
    hK.aestronglyMeasurable.mul hg0.aestronglyMeasurable
  refine (hKn.const_mul A).mono' hmeas (Filter.Eventually.of_forall fun z' => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |transposedKernel (pulledBackKernel 2 f Φ t) z z'| * |g z'|
      ≤ |transposedKernel (pulledBackKernel 2 f Φ t) z z'| * A :=
        mul_le_mul_of_nonneg_left (hgval z') (abs_nonneg _)
    _ = A * |transposedKernel (pulledBackKernel 2 f Φ t) z z'| := mul_comm _ _

lemma bp_act_add {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g1 g2 : Phase → ℝ} {A1 A2 : ℝ}
    (hg1c : Continuous g1) (hg1b : ∀ z, |g1 z| ≤ A1)
    (hg2c : Continuous g2) (hg2b : ∀ z, |g2 z| ≤ A2) :
    bp_act f Φ t (fun z => g1 z + g2 z) =
      fun z => bp_act f Φ t g1 z + bp_act f Φ t g2 z := by
  funext z
  unfold bp_act
  have h1 := bp_integrable_kernel_mul hbase hframe ht z hg1c hg1b
  have h2 := bp_integrable_kernel_mul hbase hframe ht z hg2c hg2b
  rw [← integral_add h1 h2]
  congr 1
  funext z'
  ring

lemma bp_act_smul {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (c : ℝ) {g : Phase → ℝ} {A : ℝ}
    (hg0 : Continuous g) (hgval : ∀ z, |g z| ≤ A) :
    bp_act f Φ t (fun z => c * g z) = fun z => c * bp_act f Φ t g z := by
  funext z
  unfold bp_act
  have h1 := bp_integrable_kernel_mul hbase hframe ht z hg0 hgval
  rw [← integral_const_mul]
  congr 1
  funext z'
  ring

/-! ## `CbOne` linearity and the endomorphism -/

lemma toCbOne_congr_fun {φ ψ : Phase → ℝ} {A B : ℝ}
    (hφ : IsCbOneBound φ A) (hψ : IsCbOneBound ψ B) (h : φ = ψ) :
    toCbOne φ hφ = toCbOne ψ hψ := by
  rcases h with rfl
  apply Subtype.ext
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro z
    rfl
  · apply BoundedContinuousFunction.ext
    intro z
    rfl

lemma toCbOne_add {φ1 φ2 : Phase → ℝ} {A1 A2 A12 : ℝ}
    (h1 : IsCbOneBound φ1 A1) (h2 : IsCbOneBound φ2 A2)
    (h12 : IsCbOneBound (fun z => φ1 z + φ2 z) A12) :
    toCbOne (fun z => φ1 z + φ2 z) h12 = toCbOne φ1 h1 + toCbOne φ2 h2 := by
  apply Subtype.ext
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro z
    change φ1 z + φ2 z =
      ((toCbOne φ1 h1 : CbOneAmbient).1 z) + ((toCbOne φ2 h2 : CbOneAmbient).1 z)
    simp
  · apply BoundedContinuousFunction.ext
    intro z
    change fderiv ℝ (fun z => φ1 z + φ2 z) z = fderiv ℝ φ1 z + fderiv ℝ φ2 z
    exact fderiv_add ((h1.2.1.differentiable one_ne_zero) z)
      ((h2.2.1.differentiable one_ne_zero) z)

lemma toCbOne_smul (c : ℝ) {φ : Phase → ℝ} {A B : ℝ}
    (hφ : IsCbOneBound φ A) (hc : IsCbOneBound (fun z => c * φ z) B) :
    toCbOne (fun z => c * φ z) hc = c • toCbOne φ hφ := by
  apply Subtype.ext
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro z
    simp
  · apply BoundedContinuousFunction.ext
    intro z
    change fderiv ℝ (fun z => c * φ z) z = c • fderiv ℝ φ z
    exact fderiv_const_mul ((hφ.2.1.differentiable one_ne_zero) z) c

/-- The `CbOne` value of the kernel action constructed from a `CbOne` test. -/
noncomputable def bp_Gval {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) (t : ℝ)
    (ht : t ∈ profileTimeInterval T) (g : CbOne) : CbOne :=
  let C : ℝ := Classical.choose (bp_act_isCbOneBound_uniform hbase hframe)
  let hC := Classical.choose_spec (bp_act_isCbOneBound_uniform hbase hframe)
  let hg : IsCbOneBound (g : CbOneAmbient).1.toFun (2 * ‖g‖) :=
    isCbOneBound_of_norm_le g (le_refl ‖g‖)
  toCbOne (bp_act f Φ t (g : CbOneAmbient).1.toFun)
    (hC.2 t ht (g : CbOneAmbient).1.toFun (2 * ‖g‖) hg.2.1
      (fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hg.2.2 z))
      (fun z => (le_add_of_nonneg_left (abs_nonneg _)).trans (hg.2.2 z)))

lemma bp_Gval_val {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) (t : ℝ)
    (ht : t ∈ profileTimeInterval T) (g : CbOne) (z : Phase) :
    ((bp_Gval hbase hframe t ht g : CbOneAmbient).1 z) =
      bp_act f Φ t (g : CbOneAmbient).1.toFun z := rfl

/-- The bounded linear endomorphism `CbOne →L CbOne` of the kernel action. -/
noncomputable def bp_Gclm {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) (t : ℝ)
    (ht : t ∈ profileTimeInterval T) : CbOne →L[ℝ] CbOne := by
  classical
  let C : ℝ := Classical.choose (bp_act_isCbOneBound_uniform hbase hframe)
  let hC := Classical.choose_spec (bp_act_isCbOneBound_uniform hbase hframe)
  let F : CbOne → (Phase → ℝ) := fun g => bp_act f Φ t (g : CbOneAmbient).1.toFun
  have hFbound : ∀ g : CbOne, IsCbOneBound (F g) (C * (2 * ‖g‖)) := by
    intro g
    have hgb := isCbOneBound_of_norm_le g (le_refl ‖g‖)
    exact hC.2 t ht (g : CbOneAmbient).1.toFun (2 * ‖g‖) hgb.2.1
      (fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hgb.2.2 z))
      (fun z => (le_add_of_nonneg_left (abs_nonneg _)).trans (hgb.2.2 z))
  let fval : CbOne → CbOne := fun g => toCbOne (F g) (hFbound g)
  have haddF : ∀ g1 g2 : CbOne, F (g1 + g2) = fun z => F g1 z + F g2 z := by
    intro g1 g2
    have hgb1 := isCbOneBound_of_norm_le g1 (le_refl ‖g1‖)
    have hgb2 := isCbOneBound_of_norm_le g2 (le_refl ‖g2‖)
    have hadd : ((g1 + g2 : CbOne) : CbOneAmbient).1.toFun =
        fun z => (g1 : CbOneAmbient).1 z + (g2 : CbOneAmbient).1 z := by
      funext z
      change (((g1 : CbOneAmbient) + (g2 : CbOneAmbient)).1) z =
        (g1 : CbOneAmbient).1 z + (g2 : CbOneAmbient).1 z
      rw [Prod.fst_add]
      exact BoundedContinuousFunction.add_apply ..
    show bp_act f Φ t ((g1 + g2 : CbOne) : CbOneAmbient).1.toFun = _
    rw [hadd]
    exact bp_act_add hbase hframe ht hgb1.2.1.continuous
      (fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hgb1.2.2 z))
      hgb2.2.1.continuous
      (fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hgb2.2.2 z))
  have hsmulF : ∀ (c : ℝ) (g : CbOne), F (c • g) = fun z => c * F g z := by
    intro c g
    have hgb := isCbOneBound_of_norm_le g (le_refl ‖g‖)
    have hsm : ((c • g : CbOne) : CbOneAmbient).1.toFun =
        fun z => c * (g : CbOneAmbient).1 z := by
      funext z
      change (((c • (g : CbOneAmbient)).1) z) = c * (g : CbOneAmbient).1 z
      rw [Prod.smul_fst]
      exact BoundedContinuousFunction.smul_apply ..
    show bp_act f Φ t ((c • g : CbOne) : CbOneAmbient).1.toFun = _
    rw [hsm]
    exact bp_act_smul hbase hframe ht c hgb.2.1.continuous
      (fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hgb.2.2 z))
  have map_add : ∀ g1 g2 : CbOne, fval (g1 + g2) = fval g1 + fval g2 := by
    intro g1 g2
    apply Subtype.ext
    apply Prod.ext
    · apply BoundedContinuousFunction.ext
      intro z
      have h1 : (((fval (g1 + g2) : CbOneAmbient).1) z) = F (g1 + g2) z := rfl
      have h2 : (((fval g1 + fval g2 : CbOne) : CbOneAmbient).1) z =
          F g1 z + F g2 z := by
        change ((fval g1 : CbOneAmbient).1 z) + ((fval g2 : CbOneAmbient).1 z) = _
        rfl
      rw [h1, h2, haddF g1 g2]
    · apply BoundedContinuousFunction.ext
      intro z
      have h1 : (((fval (g1 + g2) : CbOneAmbient).2) z) = fderiv ℝ (F (g1 + g2)) z := rfl
      have h2 : (((fval g1 + fval g2 : CbOne) : CbOneAmbient).2) z =
          fderiv ℝ (F g1) z + fderiv ℝ (F g2) z := by
        change ((fval g1 : CbOneAmbient).2 z) + ((fval g2 : CbOneAmbient).2 z) = _
        rfl
      rw [h1, h2, haddF g1 g2]
      have hd1 : DifferentiableAt ℝ (F g1) z :=
        ((fval g1).property.1.differentiable one_ne_zero) z
      have hd2 : DifferentiableAt ℝ (F g2) z :=
        ((fval g2).property.1.differentiable one_ne_zero) z
      exact fderiv_add hd1 hd2
  have map_smul : ∀ (c : ℝ) (g : CbOne), fval (c • g) = c • fval g := by
    intro c g
    apply Subtype.ext
    apply Prod.ext
    · apply BoundedContinuousFunction.ext
      intro z
      have h1 : (((fval (c • g) : CbOneAmbient).1) z) = F (c • g) z := rfl
      have h2 : (((c • fval g : CbOne) : CbOneAmbient).1) z = c * F g z := by
        change c * ((fval g : CbOneAmbient).1 z) = _
        rw [show ((fval g : CbOneAmbient).1 z) = F g z from rfl]
      rw [h1, h2, hsmulF c g]
    · apply BoundedContinuousFunction.ext
      intro z
      have h1 : (((fval (c • g) : CbOneAmbient).2) z) = fderiv ℝ (F (c • g)) z := rfl
      have h2 : (((c • fval g : CbOne) : CbOneAmbient).2) z = c • fderiv ℝ (F g) z := by
        change c • ((fval g : CbOneAmbient).2 z) = _
        rw [show ((fval g : CbOneAmbient).2 z) = fderiv ℝ (F g) z from rfl]
      rw [h1, h2, hsmulF c g]
      have hd : DifferentiableAt ℝ (F g) z :=
        ((fval g).property.1.differentiable one_ne_zero) z
      exact fderiv_const_mul hd c
  refine LinearMap.mkContinuous
    { toFun := fval
      map_add' := map_add
      map_smul' := map_smul } (2 * C) ?_
  intro g
  have hnorm := norm_toCbOne_le (F g) (hFbound g)
  calc ‖fval g‖ ≤ C * (2 * ‖g‖) := hnorm
    _ = 2 * C * ‖g‖ := by ring

/-- The total family of endomorphisms, clamped to `profileTimeInterval T`. -/
noncomputable def bp_G {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) (t : ℝ) :
    CbOne →L[ℝ] CbOne :=
  bp_Gclm hbase hframe (Set.projIcc (0 : ℝ) (T + 1) (by linarith [hbase.hT]) t)
    (Set.projIcc (0 : ℝ) (T + 1) (by linarith [hbase.hT]) t).2

lemma bp_G_eq_of_mem {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    bp_G hbase hframe t = bp_Gclm hbase hframe t ht := by
  unfold bp_G
  have h0le : (0 : ℝ) ≤ T + 1 := by linarith [hbase.hT]
  have hproj_sub : Set.projIcc (0 : ℝ) (T + 1) h0le t = ⟨t, ht⟩ :=
    Set.projIcc_of_mem h0le ht
  simp only [hproj_sub]

lemma bp_G_realize {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (g : CbOne) (z : Phase) :
    ((bp_G hbase hframe t g : CbOneAmbient).1 z) =
      ∫ z' : Phase, transposedKernel (pulledBackKernel 2 f Φ t) z z' *
        ((g : CbOneAmbient).1 z') ∂(vlasovMeasure f 0) := by
  rw [bp_G_eq_of_mem hbase hframe ht]
  rfl

end

end RieszChaos.ProofsB
