module

public import RieszChaos.Soft.Setup
public import RieszChaos.ProofsB.SoftPositivity
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.TangentCone.Prod

set_option autoImplicit false

/-!
# Continuity of `β(t) = π ∫_0^t I_s ds` for a soft Coulomb profile

This module proves the analytic node `continuousOn_softBeta` of
`RieszChaos/Soft/Coefficient.lean`.  It uses only the definitions in
`RieszChaos.Soft.Setup` and the positivity transport lemmas of
`RieszChaos.ProofsB.SoftPositivity`; the definitions `softBeta`,
`landauCoefficient`, `landauIntegrand`, `softPerpProjection` are mirrored
here (`...Aux`) so that the module does not import the statement file.

The proof shows that `s ↦ I_s` is continuous on `[0,T0]` by dominated
convergence on `Pos × Pos × Pos`, using the rapid decay of `f` through
order `12` and the uniform Lipschitz bound on the velocity score `ψ`.
Then `t ↦ ∫_0^t I_s ds` is continuous by the interval-integral primitive
theorem.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace RealInnerProductSpace NNReal ENNReal Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-! ## Mirrors of the Section 8 coefficient definitions -/

/-- Mirror of `RieszChaos.softPerpProjection`: the orthogonal projection
onto `w^⊥`, written as `I - (‖w‖²)⁻¹ • (w ⊗ w)` (total at `w = 0`). -/
noncomputable def softPerpProjectionAux (w : Pos) : Pos →L[ℝ] Pos :=
  (ContinuousLinearMap.id ℝ Pos) -
    ((‖w‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ w w)

lemma softPerpProjectionAux_apply (w x : Pos) :
    softPerpProjectionAux w x =
      x - ((‖w‖ ^ 2)⁻¹ * ⟪w, x⟫_ℝ) • w := by
  simp [softPerpProjectionAux, InnerProductSpace.rankOne_def, smul_smul, mul_comm]

lemma inner_softPerpProjectionAux_right (w x : Pos) :
    ⟪softPerpProjectionAux w x, w⟫_ℝ = 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [softPerpProjectionAux]
  · have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rw [softPerpProjectionAux_apply, inner_sub_left, real_inner_smul_left]
    have hww : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    rw [hww, real_inner_comm x w]
    field_simp
    ring

lemma softPerpProjectionAux_zero (x : Pos) :
    softPerpProjectionAux 0 x = x := by
  simp [softPerpProjectionAux]

lemma softPerpProjectionAux_norm_le (z u : Pos) :
    ‖softPerpProjectionAux z u‖ ≤ ‖u‖ := by
  by_cases hz : z = 0
  · subst hz
    rw [softPerpProjectionAux_zero]
  · set c : ℝ := (‖z‖ ^ 2)⁻¹ * ⟪z, u⟫_ℝ with hc
    have hdecomp : u = softPerpProjectionAux z u + c • z := by
      rw [softPerpProjectionAux_apply]
      simp [hc]
    have horth : ⟪softPerpProjectionAux z u, c • z⟫_ℝ = 0 := by
      rw [inner_smul_right, inner_softPerpProjectionAux_right, mul_zero]
    have hpy : ‖u‖ ^ 2 = ‖softPerpProjectionAux z u‖ ^ 2 + ‖c • z‖ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_real
        (x := softPerpProjectionAux z u) (y := c • z) horth
      conv_lhs => rw [hdecomp]
      simpa [pow_two] using h
    have hnn : 0 ≤ ‖c • z‖ ^ 2 := sq_nonneg _
    have hsq : ‖softPerpProjectionAux z u‖ ^ 2 ≤ ‖u‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (softPerpProjectionAux z u), norm_nonneg u]

/-- The basic quotient bound for the Landau integrand: on the cone
`‖u‖ ≤ L ‖z‖`, `‖P_z u‖² / ‖z‖ ≤ L² ‖z‖` (both sides zero at `z = 0`). -/
lemma projection_quotient_le {z u : Pos} {L : ℝ} (hL : 0 ≤ L)
    (hu : ‖u‖ ≤ L * ‖z‖) :
    ‖softPerpProjectionAux z u‖ ^ 2 / ‖z‖ ≤ L ^ 2 * ‖z‖ := by
  by_cases hz : ‖z‖ = 0
  · have hz0 : z = 0 := norm_eq_zero.mp hz
    have hu0 : ‖u‖ = 0 := by
      have : ‖u‖ ≤ 0 := by simpa [hz] using hu
      exact le_antisymm this (norm_nonneg u)
    have hu_eq : u = 0 := norm_eq_zero.mp hu0
    simp [hz0, hu_eq, softPerpProjectionAux]
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    have h1 : ‖softPerpProjectionAux z u‖ ≤ ‖u‖ := softPerpProjectionAux_norm_le z u
    have h2 : ‖u‖ ≤ L * ‖z‖ := hu
    have hsq : ‖softPerpProjectionAux z u‖ ^ 2 ≤ (L * ‖z‖) ^ 2 := by
      have ha : 0 ≤ ‖softPerpProjectionAux z u‖ := norm_nonneg _
      have hb : 0 ≤ ‖u‖ := norm_nonneg _
      have hc : 0 ≤ L * ‖z‖ := mul_nonneg hL (norm_nonneg z)
      nlinarith
    calc ‖softPerpProjectionAux z u‖ ^ 2 / ‖z‖
        ≤ (L * ‖z‖) ^ 2 / ‖z‖ := div_le_div_of_nonneg_right hsq hzpos.le
      _ = L ^ 2 * ‖z‖ := by
          field_simp

/-- Continuity of the Landau quotient `q ↦ ‖P_{z q}(u q)‖² / ‖z q‖` on any
set where `z, u` are continuous and `‖u‖ ≤ L ‖z‖`. -/
lemma continuousOn_projection_quotient {X : Type*} [TopologicalSpace X] {s : Set X}
    {z u : X → Pos} (hz : ContinuousOn z s) (hu : ContinuousOn u s)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ q ∈ s, ‖u q‖ ≤ L * ‖z q‖) :
    ContinuousOn (fun q => ‖softPerpProjectionAux (z q) (u q)‖ ^ 2 / ‖z q‖) s := by
  have hz' : Continuous (fun q : s => z q) :=
    continuousOn_iff_continuous_domRestrict.mp hz
  have hu' : Continuous (fun q : s => u q) :=
    continuousOn_iff_continuous_domRestrict.mp hu
  have hbound' : ∀ q : s, ‖u q‖ ≤ L * ‖z q‖ := fun q => hbound q q.2
  have hcont : Continuous (fun q : s => ‖softPerpProjectionAux (z q) (u q)‖ ^ 2 / ‖z q‖) := by
    rw [continuous_iff_continuousAt]
    intro q0
    rw [ContinuousAt]
    by_cases hz0 : ‖z q0‖ = 0
    · have hz0_eq : z q0 = 0 := norm_eq_zero.mp hz0
      have hu0_eq : u q0 = 0 := by
        have hle : ‖u q0‖ ≤ 0 := by simpa [hz0] using hbound' q0
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have hval : ‖softPerpProjectionAux (z q0) (u q0)‖ ^ 2 / ‖z q0‖ = 0 := by
        simp [hz0_eq, hu0_eq, softPerpProjectionAux]
      have hcontlim : Continuous (fun q : s => L ^ 2 * ‖z q‖) :=
        continuous_const.mul hz'.norm
      have hlim : Tendsto (fun q : s => L ^ 2 * ‖z q‖) (𝓝 q0) (𝓝 0) := by
        have h := hcontlim.tendsto q0
        simpa [hz0] using h
      have hlow : (fun _ : s => (0 : ℝ)) ≤
          fun q : s => ‖softPerpProjectionAux (z q) (u q)‖ ^ 2 / ‖z q‖ :=
        fun q => by positivity
      have hup : (fun q : s => ‖softPerpProjectionAux (z q) (u q)‖ ^ 2 / ‖z q‖) ≤
          fun q : s => L ^ 2 * ‖z q‖ :=
        fun q => projection_quotient_le hL (hbound' q)
      have : Tendsto (fun q : s => ‖softPerpProjectionAux (z q) (u q)‖ ^ 2 / ‖z q‖)
          (𝓝 q0) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlow hup
      simpa [hval] using this
    · have hz2ne : ‖z q0‖ ^ 2 ≠ 0 := pow_ne_zero 2 hz0
      have hz2 : ContinuousAt (fun q : s => ‖z q‖ ^ 2) q0 := (hz'.norm.pow 2).continuousAt
      have hinv : ContinuousAt (fun q : s => (‖z q‖ ^ 2)⁻¹) q0 := hz2.inv₀ hz2ne
      have hinner : ContinuousAt (fun q : s => ⟪z q, u q⟫_ℝ) q0 :=
        (hz'.continuousAt.inner hu'.continuousAt)
      have hterm : ContinuousAt
          (fun q : s => (((‖z q‖ ^ 2)⁻¹ * ⟪z q, u q⟫_ℝ) • z q)) q0 :=
        (hinv.mul hinner).smul hz'.continuousAt
      have hP : ContinuousAt (fun q : s => softPerpProjectionAux (z q) (u q)) q0 := by
        have hsub : ContinuousAt
            (fun q : s => u q - ((‖z q‖ ^ 2)⁻¹ * ⟪z q, u q⟫_ℝ) • z q) q0 :=
          hu'.continuousAt.sub hterm
        refine hsub.congr ?_
        exact Eventually.of_forall fun q => (softPerpProjectionAux_apply (z q) (u q)).symm
      have hnum : ContinuousAt (fun q : s => ‖softPerpProjectionAux (z q) (u q)‖ ^ 2) q0 :=
        (hP.norm).pow 2
      have hden : ContinuousAt (fun q : s => ‖z q‖) q0 := hz'.norm.continuousAt
      exact hnum.div hden hz0
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

/-! ## Basic profile bounds and joint continuity of the score -/

lemma phaseDist_same_fst (x v w : Pos) :
    phaseDist ((x, v) : Phase) (x, w) = ‖v - w‖ := by
  unfold phaseDist phaseNorm phaseNormSq
  simp

lemma soft_value_bound_six {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖f t z‖ ≤ C * (1 + phaseNormSq z) ^ (-6 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hreg.rapid_decay 0 (by norm_num) 12
  refine ⟨C, hC, ?_⟩
  intro t ht z
  have h := hbound t ht z
  rw [norm_iteratedFDeriv_zero] at h
  have hbr : japaneseBracket z ^ (12 : ℕ) = (1 + phaseNormSq z) ^ (6 : ℕ) := by
    have h2 : japaneseBracket z ^ 2 = 1 + phaseNormSq z := japaneseBracket_sq z
    calc japaneseBracket z ^ (12 : ℕ) = (japaneseBracket z ^ 2) ^ (6 : ℕ) := by ring
      _ = (1 + phaseNormSq z) ^ (6 : ℕ) := by rw [h2]
  have hpos : 0 < 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have h6 : 0 < (1 + phaseNormSq z) ^ (6 : ℕ) := by positivity
  have hle : (1 + phaseNormSq z) ^ (6 : ℕ) * ‖f t z‖ ≤ C := by
    rwa [hbr] at h
  have hup : ‖f t z‖ ≤ C / ((1 + phaseNormSq z) ^ (6 : ℕ)) := by
    rw [le_div_iff₀ h6]
    simpa [mul_comm] using hle
  have hinv : C / ((1 + phaseNormSq z) ^ (6 : ℕ)) =
      C * (1 + phaseNormSq z) ^ (-6 : ℝ) := by
    rw [div_eq_mul_inv]
    congr 1
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast]
  exact hup.trans_eq hinv

lemma one_add_phaseNormSq_rpow_neg_six_le (x v : Pos) :
    (1 + phaseNormSq ((x, v) : Phase)) ^ (-6 : ℝ) ≤
      (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) := by
  simp only [phaseNormSq]
  set a := ‖x‖ ^ 2
  set b := ‖v‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hA : 0 < 1 + a := by positivity
  have hB : 0 < 1 + b := by positivity
  have hAB : 0 < 1 + (a + b) := by positivity
  have hsq : (1 + a) * (1 + b) ≤ (1 + (a + b)) ^ (2 : ℕ) := by
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  have hcube : ((1 + a) * (1 + b)) ^ (3 : ℕ) ≤ ((1 + (a + b)) ^ (2 : ℕ)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hsq 3
  have hL : ((1 + a) * (1 + b)) ^ (3 : ℕ) =
      (1 + a) ^ (3 : ℕ) * (1 + b) ^ (3 : ℕ) := mul_pow _ _ _
  have hR : ((1 + (a + b)) ^ (2 : ℕ)) ^ (3 : ℕ) = (1 + (a + b)) ^ (6 : ℕ) := by
    rw [← pow_mul]
  rw [hL, hR] at hcube
  have hinv : (((1 + (a + b)) ^ (6 : ℕ) : ℝ))⁻¹ ≤
      (((1 + a) ^ (3 : ℕ) * (1 + b) ^ (3 : ℕ) : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) hcube
  have h6 : (1 + (a + b)) ^ (-6 : ℝ) =
      (((1 + (a + b)) ^ (6 : ℕ) : ℝ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hAB.le,
      Real.rpow_natCast]
  have h3a : (1 + a) ^ (-3 : ℝ) = (((1 + a) ^ (3 : ℕ) : ℝ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hA.le,
      Real.rpow_natCast]
  have h3b : (1 + b) ^ (-3 : ℝ) = (((1 + b) ^ (3 : ℕ) : ℝ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hB.le,
      Real.rpow_natCast]
  rw [h6, h3a, h3b, ← mul_inv]
  exact hinv

/-- The velocity score is jointly continuous in `(t, z)` on `[0,T0] × Phase`
under `SoftProfileCoulomb`, adapting `Proofs.pr_score_continuousOn`. -/
lemma soft_velocityScore_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) := by
  set S := softTimeInterval T0 ×ˢ (univ : Set Phase) with hS
  have hSdiff : UniqueDiffOn ℝ S := by
    apply UniqueDiffOn.prod
    · exact uniqueDiffOn_Icc (by linarith)
    · exact uniqueDiffOn_univ
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × Phase => f q.1 q.2) S :=
    hf.regularity.joint_contDiff
  let J : Pos →L[ℝ] ℝ × Phase :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  let D : ℝ × Phase → (Pos →L[ℝ] ℝ) := fun p =>
    (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S p).comp J
  have hD : ContinuousOn D S :=
    (hF.continuousOn_fderivWithin hSdiff (by norm_num)).clm_comp continuousOn_const
  have hkey : ∀ p ∈ S, velocityScore f p.1 p.2 =
      (f p.1 p.2)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm (D p) := by
    rintro ⟨t, z⟩ hp
    have ht : t ∈ softTimeInterval T0 := hp.1
    have hpos : 0 < f t z := SoftProfileCoulomb.positive_at hf ht z
    have hQ : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)) J z.2 := by
      have h1 : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase))
          ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)))
          z.2 :=
        (hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
      convert h1 using 1
      refine ContinuousLinearMap.ext fun w => ?_
      simp [J]
    have hQS : ∀ w : Pos, ((t, (z.1, w)) : ℝ × Phase) ∈ S := fun w => ⟨ht, mem_univ _⟩
    have hFd : HasFDerivWithinAt (fun q : ℝ × Phase => f q.1 q.2)
        (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)) S (t, z) :=
      (hF.differentiableOn (by norm_num) (t, z) hp).hasFDerivWithinAt
    have hcomp : HasFDerivWithinAt ((fun q : ℝ × Phase => f q.1 q.2) ∘
        (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)))
        ((fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J) univ z.2 :=
      HasFDerivWithinAt.comp z.2 hFd hQ.hasFDerivWithinAt (fun w _ => hQS w)
    have hG : HasFDerivAt (fun w : Pos => f t (z.1, w))
        ((fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J) z.2 :=
      hasFDerivWithinAt_univ.1 hcomp
    have hlog := hG.log (show f t (z.1, z.2) ≠ 0 from hpos.ne')
    rw [velocityScore_of_pos f t z hpos]
    unfold gradient
    have hfd : fderiv ℝ (fun w : Pos => Real.log (f t (z.1, w))) z.2 =
        (f t z)⁻¹ • (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J :=
      hlog.fderiv
    rw [hfd, map_smul]
  have hcont : ContinuousOn (fun p : ℝ × Phase =>
      (f p.1 p.2)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm (D p)) S :=
    ((hF.continuousOn.inv₀ (fun p hp => (SoftProfileCoulomb.positive_at hf hp.1 p.2).ne')).smul
      ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hD))
  exact hcont.congr (fun p hp => hkey p hp)


/-! ## Mirrors of the coefficient, and the pointwise Landau bound -/

/-- Mirror of `RieszChaos.landauIntegrand`: the Landau entropy-dissipation
integrand at fixed spatial point `x` and velocities `v, w`. -/
noncomputable def landauIntegrandAux (f : ℝ → Phase → ℝ) (s : ℝ)
    (x v w : Pos) : ℝ :=
  f s (x, v) * f s (x, w) *
    ‖softPerpProjectionAux (v - w)
      (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ^ 2 /
    ‖v - w‖

/-- Mirror of `RieszChaos.landauCoefficient`: the coefficient `I_s`. -/
noncomputable def landauCoefficientAux (f : ℝ → Phase → ℝ) (s : ℝ) : ℝ :=
  ∫ x : Pos, ∫ v : Pos, ∫ w : Pos, landauIntegrandAux f s x v w

/-- Mirror of `RieszChaos.softBeta`: `β(t) = π ∫_0^t I_s ds`. -/
noncomputable def softBetaAux (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  Real.pi * ∫ s in (0)..t, landauCoefficientAux f s

lemma landauIntegrandAux_nonneg {f : ℝ → Phase → ℝ} {s : ℝ} {x v w : Pos}
    (hv : 0 ≤ f s (x, v)) (hw : 0 ≤ f s (x, w)) :
    0 ≤ landauIntegrandAux f s x v w := by
  unfold landauIntegrandAux
  have hnum : 0 ≤ f s (x, v) * f s (x, w) *
      ‖softPerpProjectionAux (v - w)
        (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ^ 2 := by
    positivity
  exact div_nonneg hnum (norm_nonneg _)

lemma norm_landauIntegrandAux {f : ℝ → Phase → ℝ} {s : ℝ} {x v w : Pos}
    (hv : 0 ≤ f s (x, v)) (hw : 0 ≤ f s (x, w)) :
    ‖landauIntegrandAux f s x v w‖ = landauIntegrandAux f s x v w :=
  Real.norm_of_nonneg (landauIntegrandAux_nonneg hv hw)

lemma norm_sub_le_one_add_sq (v w : Pos) :
    ‖v - w‖ ≤ (1 + ‖v‖ ^ 2) + (1 + ‖w‖ ^ 2) := by
  have hv : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v‖ - 1)]
  have hw : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖w‖ - 1)]
  linarith [norm_sub_le v w]

lemma rpow_neg_three_mul_self (t : ℝ) (ht : 0 < t) :
    t ^ (-3 : ℝ) * t = t ^ (-2 : ℝ) := by
  calc t ^ (-3 : ℝ) * t = t ^ (-3 : ℝ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = t ^ (-3 + 1 : ℝ) := (Real.rpow_add ht (-3 : ℝ) 1).symm
    _ = t ^ (-2 : ℝ) := by norm_num

lemma rpow_neg_three_mul_self' (t : ℝ) (ht : 0 < t) :
    t ^ (-3 : ℝ) * t ^ (-3 : ℝ) = t ^ (-6 : ℝ) := by
  rw [← Real.rpow_add ht]
  norm_num

/-- Algebraic rearrangement of the Landau majorant. -/
lemma landau_majorant_factor (C L : ℝ) (x v w : Pos) :
    (C * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-3 : ℝ)) *
      (C * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-3 : ℝ)) *
      (L ^ 2 * ((1 + ‖v‖ ^ 2) + (1 + ‖w‖ ^ 2))) =
    C * C * L * L * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
      ((1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-3 : ℝ) +
       (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-2 : ℝ)) := by
  have hx : (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) =
      (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) :=
    rpow_neg_three_mul_self' (1 + ‖x‖ ^ 2) (by positivity)
  have hv : (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖v‖ ^ 2) =
      (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) :=
    rpow_neg_three_mul_self (1 + ‖v‖ ^ 2) (by positivity)
  have hw : (1 + ‖w‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖w‖ ^ 2) =
      (1 + ‖w‖ ^ 2) ^ (-2 : ℝ) :=
    rpow_neg_three_mul_self (1 + ‖w‖ ^ 2) (by positivity)
  rw [← hx, ← hv, ← hw]
  ring

/-- Pointwise domination of the Landau integrand by the integrable majorant. -/
lemma soft_landauIntegrand_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      ∀ s ∈ softTimeInterval T0, ∀ x v w : Pos,
        ‖landauIntegrandAux f s x v w‖ ≤
          C * C * L * L * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
            ((1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-3 : ℝ) +
             (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-2 : ℝ)) := by
  obtain ⟨C, hC, hCbound⟩ := soft_value_bound_six hf.regularity
  obtain ⟨L, hL, hLbound⟩ := hf.score_boundedLipschitz.lipschitz
  refine ⟨C, L, hC, hL, ?_⟩
  intro s hs x v w
  have hpos1 : 0 < f s (x, v) := SoftProfileCoulomb.positive_at hf hs (x, v)
  have hpos2 : 0 < f s (x, w) := SoftProfileCoulomb.positive_at hf hs (x, w)
  have hf1 : f s (x, v) ≤
      C * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) := by
    have h1 := hCbound s hs (x, v)
    have h2 := one_add_phaseNormSq_rpow_neg_six_le x v
    calc f s (x, v) = ‖f s (x, v)‖ := (Real.norm_of_nonneg hpos1.le).symm
      _ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-6 : ℝ) := h1
      _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hC
      _ = C * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) := by ring
  have hf2 : f s (x, w) ≤
      C * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-3 : ℝ) := by
    have h1 := hCbound s hs (x, w)
    have h2 := one_add_phaseNormSq_rpow_neg_six_le x w
    calc f s (x, w) = ‖f s (x, w)‖ := (Real.norm_of_nonneg hpos2.le).symm
      _ ≤ C * (1 + phaseNormSq ((x, w) : Phase)) ^ (-6 : ℝ) := h1
      _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hC
      _ = C * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-3 : ℝ) := by ring
  have hscore : ‖velocityScore f s (x, v) - velocityScore f s (x, w)‖ ≤ L * ‖v - w‖ := by
    have h := hLbound s hs (x, v) (x, w)
    rwa [phaseDist_same_fst] at h
  have hq : ‖softPerpProjectionAux (v - w)
        (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ^ 2 / ‖v - w‖ ≤
      L ^ 2 * ‖v - w‖ :=
    projection_quotient_le hL hscore
  have hq' : ‖softPerpProjectionAux (v - w)
        (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ^ 2 / ‖v - w‖ ≤
      L ^ 2 * ((1 + ‖v‖ ^ 2) + (1 + ‖w‖ ^ 2)) :=
    hq.trans (mul_le_mul_of_nonneg_left (norm_sub_le_one_add_sq v w) (sq_nonneg L))
  have hprod : f s (x, v) * f s (x, w) ≤
      (C * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-3 : ℝ)) *
        (C * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-3 : ℝ)) :=
    mul_le_mul hf1 hf2 hpos2.le (by positivity)
  have hNN : 0 ≤ ‖softPerpProjectionAux (v - w)
      (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ^ 2 / ‖v - w‖ := by positivity
  calc ‖landauIntegrandAux f s x v w‖
      = f s (x, v) * f s (x, w) *
          (‖softPerpProjectionAux (v - w)
            (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ^ 2 / ‖v - w‖) := by
        rw [norm_landauIntegrandAux hpos1.le hpos2.le]
        unfold landauIntegrandAux
        ring
    _ ≤ (C * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-3 : ℝ)) *
          (C * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-3 : ℝ)) *
          (L ^ 2 * ((1 + ‖v‖ ^ 2) + (1 + ‖w‖ ^ 2))) :=
        mul_le_mul hprod hq' hNN (by positivity)
    _ = C * C * L * L * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
          ((1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-3 : ℝ) +
           (1 + ‖v‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖w‖ ^ 2) ^ (-2 : ℝ)) :=
        landau_majorant_factor C L x v w

/-- The integrable majorant for the Landau integrand on
`Pos × Pos × Pos`. -/
noncomputable def softLandauMajorant (C L : ℝ) (q : Pos × Pos × Pos) : ℝ :=
  C * C * L * L * (1 + ‖q.1‖ ^ 2) ^ (-6 : ℝ) *
    ((1 + ‖q.2.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖q.2.2‖ ^ 2) ^ (-3 : ℝ) +
     (1 + ‖q.2.1‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖q.2.2‖ ^ 2) ^ (-2 : ℝ))

lemma integrable_softLandauMajorant (C L : ℝ) :
    Integrable (softLandauMajorant C L) (volume : Measure (Pos × Pos × Pos)) := by
  have h2 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have h3 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-3 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 3) (by norm_num)
  have h6 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)
  have h23 : Integrable (fun q : Pos × Pos =>
      (1 + ‖q.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖q.2‖ ^ 2) ^ (-3 : ℝ))
      (volume : Measure (Pos × Pos)) := h2.mul_prod h3
  have h32 : Integrable (fun q : Pos × Pos =>
      (1 + ‖q.1‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖q.2‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure (Pos × Pos)) := h3.mul_prod h2
  have h1 : Integrable (fun q : Pos × Pos × Pos =>
      (1 + ‖q.1‖ ^ 2) ^ (-6 : ℝ) *
        ((1 + ‖q.2.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖q.2.2‖ ^ 2) ^ (-3 : ℝ)))
      (volume : Measure (Pos × Pos × Pos)) := h6.mul_prod h23
  have h2' : Integrable (fun q : Pos × Pos × Pos =>
      (1 + ‖q.1‖ ^ 2) ^ (-6 : ℝ) *
        ((1 + ‖q.2.1‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖q.2.2‖ ^ 2) ^ (-2 : ℝ)))
      (volume : Measure (Pos × Pos × Pos)) := h6.mul_prod h32
  have hsum := h1.add h2'
  have hfun : softLandauMajorant C L = fun q : Pos × Pos × Pos =>
      (C * C * L * L) *
        ((1 + ‖q.1‖ ^ 2) ^ (-6 : ℝ) *
            ((1 + ‖q.2.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖q.2.2‖ ^ 2) ^ (-3 : ℝ)) +
         (1 + ‖q.1‖ ^ 2) ^ (-6 : ℝ) *
            ((1 + ‖q.2.1‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖q.2.2‖ ^ 2) ^ (-2 : ℝ))) := by
    funext q
    unfold softLandauMajorant
    ring
  rw [hfun]
  exact hsum.const_mul (C * C * L * L)

/-- Joint continuity of the Landau integrand on `[0,T0] × Pos³`. -/
lemma soft_landauIntegrand_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    ContinuousOn
      (fun p : ℝ × (Pos × Pos × Pos) =>
        landauIntegrandAux f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (softTimeInterval T0 ×ˢ (univ : Set (Pos × Pos × Pos))) := by
  obtain ⟨L, hL, hLbound⟩ := hf.score_boundedLipschitz.lipschitz
  set S : Set (ℝ × (Pos × Pos × Pos)) :=
    softTimeInterval T0 ×ˢ (univ : Set (Pos × Pos × Pos)) with hS
  set T : Set (ℝ × Phase) := softTimeInterval T0 ×ˢ (univ : Set Phase) with hT
  have hFcont : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) T :=
    hf.regularity.joint_contDiff.continuousOn
  have hψcont : ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2) T :=
    soft_velocityScore_continuousOn hf hT0
  have hmap1 : Continuous (fun p : ℝ × (Pos × Pos × Pos) =>
      ((p.1, (p.2.1, p.2.2.1)) : ℝ × Phase)) := by fun_prop
  have hmap2 : Continuous (fun p : ℝ × (Pos × Pos × Pos) =>
      ((p.1, (p.2.1, p.2.2.2)) : ℝ × Phase)) := by fun_prop
  have hmem : ∀ p ∈ S,
      ((p.1, (p.2.1, p.2.2.1)) : ℝ × Phase) ∈ T ∧
      ((p.1, (p.2.1, p.2.2.2)) : ℝ × Phase) ∈ T :=
    fun p hp => ⟨⟨hp.1, mem_univ _⟩, ⟨hp.1, mem_univ _⟩⟩
  have hf1 : ContinuousOn (fun p : ℝ × (Pos × Pos × Pos) =>
      f p.1 (p.2.1, p.2.2.1)) S :=
    hFcont.comp hmap1.continuousOn (fun p hp => (hmem p hp).1)
  have hf2 : ContinuousOn (fun p : ℝ × (Pos × Pos × Pos) =>
      f p.1 (p.2.1, p.2.2.2)) S :=
    hFcont.comp hmap2.continuousOn (fun p hp => (hmem p hp).2)
  have hψ1 : ContinuousOn (fun p : ℝ × (Pos × Pos × Pos) =>
      velocityScore f p.1 (p.2.1, p.2.2.1)) S :=
    hψcont.comp hmap1.continuousOn (fun p hp => (hmem p hp).1)
  have hψ2 : ContinuousOn (fun p : ℝ × (Pos × Pos × Pos) =>
      velocityScore f p.1 (p.2.1, p.2.2.2)) S :=
    hψcont.comp hmap2.continuousOn (fun p hp => (hmem p hp).2)
  have hz : Continuous (fun p : ℝ × (Pos × Pos × Pos) => p.2.2.1 - p.2.2.2) := by fun_prop
  have hu : ContinuousOn (fun p : ℝ × (Pos × Pos × Pos) =>
      velocityScore f p.1 (p.2.1, p.2.2.1) -
        velocityScore f p.1 (p.2.1, p.2.2.2)) S := hψ1.sub hψ2
  have hbound : ∀ p ∈ S, ‖velocityScore f p.1 (p.2.1, p.2.2.1) -
      velocityScore f p.1 (p.2.1, p.2.2.2)‖ ≤ L * ‖p.2.2.1 - p.2.2.2‖ := by
    intro p hp
    have h := hLbound p.1 hp.1 (p.2.1, p.2.2.1) (p.2.1, p.2.2.2)
    rwa [phaseDist_same_fst] at h
  have hQ : ContinuousOn (fun p : ℝ × (Pos × Pos × Pos) =>
      ‖softPerpProjectionAux (p.2.2.1 - p.2.2.2)
        (velocityScore f p.1 (p.2.1, p.2.2.1) -
          velocityScore f p.1 (p.2.1, p.2.2.2))‖ ^ 2 /
        ‖p.2.2.1 - p.2.2.2‖) S :=
    continuousOn_projection_quotient hz.continuousOn hu hL hbound
  have hprod : ContinuousOn (fun p : ℝ × (Pos × Pos × Pos) =>
      f p.1 (p.2.1, p.2.2.1) * f p.1 (p.2.1, p.2.2.2) *
        (‖softPerpProjectionAux (p.2.2.1 - p.2.2.2)
          (velocityScore f p.1 (p.2.1, p.2.2.1) -
            velocityScore f p.1 (p.2.1, p.2.2.2))‖ ^ 2 /
          ‖p.2.2.1 - p.2.2.2‖)) S :=
    (hf1.mul hf2).mul hQ
  refine hprod.congr ?_
  intro p hp
  unfold landauIntegrandAux
  ring


/-! ## Continuity of `I_s`, Fubini identification, and the soft Beta function -/

theorem continuousOn_landauCoefficientAux {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    ContinuousOn (landauCoefficientAux f) (softTimeInterval T0) := by
  obtain ⟨C, L, hC, hL, hbound⟩ := soft_landauIntegrand_bound hf
  have hcontInt : ContinuousOn (fun p : ℝ × (Pos × Pos × Pos) =>
      landauIntegrandAux f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (softTimeInterval T0 ×ˢ (univ : Set (Pos × Pos × Pos))) :=
    soft_landauIntegrand_continuousOn hf hT0
  have hBint : Integrable (softLandauMajorant C L)
      (volume : Measure (Pos × Pos × Pos)) :=
    integrable_softLandauMajorant C L
  have hGcont : ∀ s ∈ softTimeInterval T0, Continuous (fun q : Pos × Pos × Pos =>
      landauIntegrandAux f s q.1 q.2.1 q.2.2) := by
    intro s hs
    have hmap : Continuous (fun q : Pos × Pos × Pos => (s, q)) :=
      continuous_const.prodMk continuous_id
    have h := hcontInt.comp (g := fun p : ℝ × (Pos × Pos × Pos) =>
        landauIntegrandAux f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (hmap.continuousOn (s := (univ : Set (Pos × Pos × Pos))))
      (fun q _ => ⟨hs, mem_univ q⟩)
    exact continuousOn_univ.mp h
  have hGint : ∀ s ∈ softTimeInterval T0, Integrable (fun q : Pos × Pos × Pos =>
      landauIntegrandAux f s q.1 q.2.1 q.2.2)
      (volume : Measure (Pos × Pos × Pos)) := by
    intro s hs
    refine hBint.mono' (hGcont s hs).aestronglyMeasurable ?_
    filter_upwards with q
    exact hbound s hs q.1 q.2.1 q.2.2
  have hcont_outer : ContinuousOn (fun s : ℝ =>
      ∫ q : Pos × Pos × Pos, landauIntegrandAux f s q.1 q.2.1 q.2.2)
      (softTimeInterval T0) := by
    refine continuousOn_of_dominated
      (μ := (volume : Measure (Pos × Pos × Pos)))
      (s := softTimeInterval T0)
      (F := fun s q => landauIntegrandAux f s q.1 q.2.1 q.2.2)
      (bound := softLandauMajorant C L) ?_ ?_ hBint ?_
    · intro s hs
      exact (hGcont s hs).aestronglyMeasurable
    · intro s hs
      filter_upwards with q
      exact hbound s hs q.1 q.2.1 q.2.2
    · filter_upwards with q
      have hmap : ContinuousOn (fun s : ℝ => (s, q))
          (softTimeInterval T0) :=
        (continuous_id.prodMk continuous_const).continuousOn
      exact hcontInt.comp hmap (fun s hs => ⟨hs, mem_univ q⟩)
  have hEq : ∀ s ∈ softTimeInterval T0,
      landauCoefficientAux f s =
        ∫ q : Pos × Pos × Pos, landauIntegrandAux f s q.1 q.2.1 q.2.2 := by
    intro s hs
    have hGs := hGint s hs
    unfold landauCoefficientAux
    trans ∫ x : Pos, ∫ q' : Pos × Pos,
        landauIntegrandAux f s x q'.1 q'.2
    · apply integral_congr_ae
      filter_upwards [hGs.prod_right_ae] with x hx
      exact (integral_prod (fun q' : Pos × Pos =>
        landauIntegrandAux f s x q'.1 q'.2) hx).symm
    · exact (integral_prod (fun q : Pos × Pos × Pos =>
        landauIntegrandAux f s q.1 q.2.1 q.2.2) hGs).symm
  exact hcont_outer.congr (fun s hs => hEq s hs)

theorem continuousOn_softBeta_closed {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ContinuousOn (softBetaAux f) (softTimeInterval T0) := by
  by_cases hT0 : 0 < T0
  · have hI : ContinuousOn (landauCoefficientAux f) (softTimeInterval T0) :=
      continuousOn_landauCoefficientAux hf hT0
    have hIint : IntegrableOn (landauCoefficientAux f) (uIcc 0 T0)
        (volume : Measure ℝ) := by
      rw [uIcc_of_le hT0.le]
      exact hI.integrableOn_Icc
    have hprim : ContinuousOn (fun t : ℝ =>
        ∫ s in (0)..t, landauCoefficientAux f s) (uIcc 0 T0) :=
      intervalIntegral.continuousOn_primitive_interval
        (μ := (volume : Measure ℝ)) hIint
    rw [uIcc_of_le hT0.le] at hprim
    have hpi : ContinuousOn (fun t : ℝ =>
        Real.pi * ∫ s in (0)..t, landauCoefficientAux f s)
        (softTimeInterval T0) :=
      continuousOn_const.mul hprim
    unfold softBetaAux
    exact hpi
  · have hle : T0 ≤ 0 := le_of_not_gt hT0
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hempty : softTimeInterval T0 = ∅ := by
        apply Set.Icc_eq_empty
        linarith
      rw [hempty]
      exact continuousOn_empty _
    · subst heq
      have hsingle : softTimeInterval 0 = {0} := by
        ext t
        simp [softTimeInterval]
      rw [hsingle]
      exact continuousOn_singleton _ _

end RieszChaos.ProofsB
