module

public import VPFPChaos.Tracking.S2.RefFlow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Variational equation and differentiability for the S2 Carathéodory flow

This file collects the elementary measurable-in-time facts needed to differentiate a
Carathéodory flow in its initial condition: the difference-quotient formula for `fderiv`,
measurability of the derivative in time along measurable curves, and the linearized field
`trkS2_varField`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-! ## The derivative as a limit of difference quotients -/

/-- For a differerentiable map `F : Phase → Phase` at `x`, the differences
`n • (F (x + n⁻¹ • w) - F x)` converge to `fderiv ℝ F x w`. -/
lemma trkS2_tendsto_nat_smul_sub_fderiv {F : Phase → Phase} {x w : Phase}
    {L : Phase →L[ℝ] Phase} (h : HasFDerivAt F L x) :
    Tendsto (fun n : ℕ => (n : ℝ) • (F (x + (n : ℝ)⁻¹ • w) - F x))
      atTop (𝓝 (L w)) := by
  have hderiv : HasDerivAt (fun t : ℝ => F (x + t • w)) (L w) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have hcomp := h.comp_hasDerivAt_of_eq (0 : ℝ) hlin (by simp)
    simpa [Function.comp_def, map_smul] using hcomp
  have hslope := hderiv.tendsto_slope_zero
  have hnat : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      simpa using inv_ne_zero hn0
  have hcomp := hslope.comp hnat
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  simp [inv_inv]

/-- The `fderiv` of `F r` at `γ r`, tested on `ξ r`, is measurable in `r` on `[0,T]`
provided `F` is jointly measurable and differentiable at `γ r`. -/
lemma trkS2_measurable_fderiv_apply {T : ℝ} {F : ℝ → Phase → Phase}
    (hF : Measurable (Function.uncurry F)) {γ ξ : ℝ → Phase}
    (hγ : Measurable γ) (hξ : Measurable ξ)
    (hdiff : ∀ r ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ (F r) (γ r)) :
    Measurable (fun r : ℝ =>
      if r ∈ Icc (0 : ℝ) T then fderiv ℝ (F r) (γ r) (ξ r) else 0) := by
  let g : ℕ → ℝ → Phase := fun n r =>
    if r ∈ Icc (0 : ℝ) T then
      (n : ℝ) • (F r (γ r + (n : ℝ)⁻¹ • ξ r) - F r (γ r))
    else 0
  let glim : ℝ → Phase := fun r =>
    if r ∈ Icc (0 : ℝ) T then fderiv ℝ (F r) (γ r) (ξ r) else 0
  have hgm : ∀ n, Measurable (g n) := by
    intro n
    have hsm : Measurable (fun r : ℝ => (n : ℝ)⁻¹ • ξ r) :=
      (measurable_const_smul (n : ℝ)⁻¹).comp hξ
    have h1 : Measurable (fun r : ℝ => γ r + (n : ℝ)⁻¹ • ξ r) := hγ.add hsm
    have h2 : Measurable (fun r : ℝ => F r (γ r + (n : ℝ)⁻¹ • ξ r)) :=
      hF.comp (measurable_id.prodMk h1)
    have h3 : Measurable (fun r : ℝ => F r (γ r)) :=
      hF.comp (measurable_id.prodMk hγ)
    have h4 : Measurable (fun r : ℝ =>
        (n : ℝ) • (F r (γ r + (n : ℝ)⁻¹ • ξ r) - F r (γ r))) :=
      (measurable_const_smul (n : ℝ)).comp (h2.sub h3)
    exact Measurable.ite (measurableSet_Icc (a := (0 : ℝ)) (b := T)) h4
        (measurable_const : Measurable (fun _ : ℝ => (0 : Phase)))
  have hlim : Tendsto g atTop (𝓝 glim) := by
    rw [tendsto_pi_nhds]
    intro r
    by_cases hr : r ∈ Icc (0 : ℝ) T
    · have ht : Tendsto (fun n : ℕ => g n r) atTop
          (𝓝 (fderiv ℝ (F r) (γ r) (ξ r))) := by
        simp only [g, hr, ↓reduceIte]
        exact trkS2_tendsto_nat_smul_sub_fderiv (hdiff r hr).hasFDerivAt
      have hgl : glim r = fderiv ℝ (F r) (γ r) (ξ r) := by
        dsimp [glim]
        rw [if_pos hr]
      rw [hgl]
      exact ht
    · have ht : Tendsto (fun n : ℕ => g n r) atTop (𝓝 0) := by
        simp only [g, hr, ↓reduceIte]
        exact tendsto_const_nhds
      have hgl : glim r = 0 := by
        dsimp [glim]
        rw [if_neg hr]
      rw [hgl]
      exact ht
  exact measurable_of_tendsto_metrizable hgm hlim

/-! ## The reference field is `C¹` in the phase variable -/

/-- At times `r ∈ [0,T]` the clamped reference field is `(v + q(r), E_r(x))`. -/
lemma trkS2_refField_apply_of_mem {T ν s : ℝ} {E : ℝ → Pos → Pos} (hT : 0 ≤ T)
    (p : C(ℝ≥0, Pos)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (z : Phase) :
    trkS2_refField T ν E p s r z =
      (z.2 + trkS2_noise ν p s r, E r z.1) := by
  unfold trkS2_refField
  rw [trkS2_clamp_eq hT hr]

/-- `trkS2_refField T ν E p s r` is `C¹` in the phase variable for `r ∈ [0,T]`. -/
lemma trkS2_refField_contDiff {T : ℝ} (hT : 0 ≤ T) {E : ℝ → Pos → Pos}
    (hE : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E r x))
    (ν s : ℝ) (p : C(ℝ≥0, Pos)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    ContDiff ℝ 1 (fun z : Phase => trkS2_refField T ν E p s r z) := by
  have hfun : (fun z : Phase => trkS2_refField T ν E p s r z) =
      fun z : Phase => (z.2 + trkS2_noise ν p s r, E r z.1) := by
    funext z
    exact trkS2_refField_apply_of_mem hT p hr z
  rw [hfun]
  exact (contDiff_snd.add contDiff_const).prodMk ((hE r hr).comp contDiff_fst)

/-- Derivative of the reference field in phase, at times in `[0,T]`. -/
lemma trkS2_refField_fderiv {T : ℝ} (hT : 0 ≤ T) {E : ℝ → Pos → Pos}
    (hE : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E r x))
    (ν s : ℝ) (p : C(ℝ≥0, Pos)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (z : Phase) :
    fderiv ℝ (trkS2_refField T ν E p s r) z =
      (ContinuousLinearMap.snd ℝ Pos Pos).prod
        ((fderiv ℝ (fun x : Pos => E r x) z.1).comp
          (ContinuousLinearMap.fst ℝ Pos Pos)) := by
  have hd : DifferentiableAt ℝ (fun x : Pos => E r x) z.1 :=
    ((hE r hr).differentiable one_ne_zero) z.1
  have hderiv : HasFDerivAt (fun z : Phase => trkS2_refField T ν E p s r z)
      ((ContinuousLinearMap.snd ℝ Pos Pos).prod
        ((fderiv ℝ (fun x : Pos => E r x) z.1).comp
          (ContinuousLinearMap.fst ℝ Pos Pos))) z := by
    have hfun : (fun z : Phase => trkS2_refField T ν E p s r z) =
        fun z : Phase => (z.2 + trkS2_noise ν p s r, E r z.1) := by
      funext z
      exact trkS2_refField_apply_of_mem hT p hr z
    rw [hfun]
    exact ((hasFDerivAt_snd (p := z)).add_const (trkS2_noise ν p s r)).prodMk
      (hd.hasFDerivAt.comp z hasFDerivAt_fst)
  exact hderiv.fderiv

/-- The reference field's phase derivative is continuous in the phase. -/
lemma trkS2_refField_fderiv_continuous {T : ℝ} (hT : 0 ≤ T) {E : ℝ → Pos → Pos}
    (hE : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E r x))
    (ν s : ℝ) (p : C(ℝ≥0, Pos)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    Continuous (fun z : Phase => fderiv ℝ (trkS2_refField T ν E p s r) z) := by
  have hc := (trkS2_refField_contDiff hT hE ν s p hr).continuous_fderiv one_ne_zero
  exact hc

/-- The reference field's phase derivative has norm bounded by its Lipschitz constant. -/
lemma trkS2_refField_fderiv_norm_le {T L M : ℝ} {F : ℝ → Phase → Phase}
    (hFB : trkS2_FieldBound F T L M) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (z : Phase) :
    ‖fderiv ℝ (F r) z‖ ≤ L := by
  refine norm_fderiv_le_of_lip' ℝ hFB.L_nonneg (Eventually.of_forall fun y => ?_)
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hFB.lip r hr y z

/-! ## The linearized (variational) field -/

/-- The linearized field along a measurable path `γ`:
`z ↦ DF(r, γ r) z` on `[0,T]`, and `0` outside. -/
noncomputable def trkS2_varField (F : ℝ → Phase → Phase) (T : ℝ) (γ : ℝ → Phase) :
    ℝ → Phase → Phase :=
  fun r z => if r ∈ Icc (0 : ℝ) T then fderiv ℝ (F r) (γ r) z else 0

/-- Package the `trkS2_FieldBound` of a linearized field. -/
structure trkS2_VarCtx (F : ℝ → Phase → Phase) (T L : ℝ) (γ : ℝ → Phase) : Prop where
  bound : trkS2_FieldBound (trkS2_varField F T γ) T L 0

/-- Measurability of `r ↦ DF(r, γ r) z` on `[0,T]` yields the Carathéodory bound for
the linearized field. -/
lemma trkS2_varField_bound {T L M : ℝ} {F : ℝ → Phase → Phase}
    (hFB : trkS2_FieldBound F T L M)
    (hdiff : ∀ r ∈ Icc (0 : ℝ) T, Differentiable ℝ (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) :
    trkS2_VarCtx F T L γ := by
  have hFmeas : Measurable (Function.uncurry F) := trkS2_Carath_uncurry_measurable hFB.carath
  refine ⟨⟨?_, ?_⟩, ?_, ?_, hFB.L_nonneg⟩
  · -- Carathéodory: measurable in time
    intro z
    have hconst : Measurable (fun _ : ℝ => z) := measurable_const
    have hmeas := trkS2_measurable_fderiv_apply (T := T) (ξ := fun _ : ℝ => z)
      hFmeas hγ hconst (fun r hr => (hdiff r hr) (γ r))
    simpa [trkS2_varField] using hmeas
  · -- Carathéodory: continuous in phase
    intro r
    by_cases hr : r ∈ Icc (0 : ℝ) T
    · simp only [trkS2_varField, hr, ↓reduceIte]
      exact (fderiv ℝ (F r) (γ r)).continuous
    · simp only [trkS2_varField, hr, ↓reduceIte]
      exact continuous_const
  · -- Lipschitz in phase
    intro r hr z z'
    have hnorm := trkS2_refField_fderiv_norm_le hFB hr (γ r)
    simp only [trkS2_varField, hr, ↓reduceIte]
    calc ‖fderiv ℝ (F r) (γ r) z - fderiv ℝ (F r) (γ r) z'‖
        = ‖fderiv ℝ (F r) (γ r) (z - z')‖ := by rw [map_sub]
      _ ≤ ‖fderiv ℝ (F r) (γ r)‖ * ‖z - z'‖ :=
          (fderiv ℝ (F r) (γ r)).le_opNorm _
      _ ≤ L * ‖z - z'‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  · -- base bound
    intro r hr
    simp only [trkS2_varField, hr, ↓reduceIte, map_zero, norm_zero]
    exact le_rfl

end VPFPChaos.Tracking.S2
