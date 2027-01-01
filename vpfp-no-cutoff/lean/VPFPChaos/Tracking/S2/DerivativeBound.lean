module

public import VPFPChaos.Tracking.S2.GlobalFlow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# S2 derivative bound

This file proves the derivative bound `‖D_v X_{s,t}‖ ≤ C (t-s)` for the fixed-noise
reference flow of `S2`.  The starting point is the difference estimate for two reference
solutions with the same initial position and different initial velocities: the position
difference at time `u` is the integral of the velocity difference, so it is `O(u-s)` times
the initial velocity difference.  Grönwall's inequality gives a Lipschitz constant uniform
in the initial data, and letting the difference quotient tend to zero yields the bound on
the Fréchet derivative, without assuming differentiability of the flow (the default value
of `fderiv` is zero when the derivative does not exist).

The constant is `exp ((1 + max C₀ 0) * T)`; it depends only on `T` and `C₀`, and in
particular is independent of the noise path, of `s, t`, and of the diffusivity `ν`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-- Second coordinate is dominated by the product norm on phase space. -/
lemma trkS2_norm_snd_le (z : Phase) : ‖z.2‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  exact le_max_right _ _

/-- First coordinate is dominated by the product norm on phase space. -/
lemma trkS2_norm_fst_le (z : Phase) : ‖z.1‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  exact le_max_left _ _

/-- The product norm on phase space is at most the sum of the coordinate norms. -/
lemma trkS2_norm_phase_le (z : Phase) : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  rw [Prod.norm_def]
  exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])

/-- Difference estimate for two reference solutions with the same initial position:
the position difference at time `u` is bounded by `(u-s) |v₁-v₂| exp(C T)`. -/
theorem trkS2_ref_diff_bound
    {ν : ℝ} {E : ℝ → Pos → Pos} {T C₀ s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {p : C(ℝ≥0, Pos)} {z₁ z₂ : Phase} (hpos : z₁.1 = z₂.1)
    {γ₁ γ₂ : ℝ → Phase}
    (h₁ : trkS2IsRefFrom ν E s t z₁ p γ₁)
    (h₂ : trkS2IsRefFrom ν E s t z₂ p γ₂) :
    ∀ u ∈ Icc s t,
      ‖(γ₁ u).1 - (γ₂ u).1‖ ≤
        (u - s) * ‖z₁.2 - z₂.2‖ * Real.exp ((1 + max C₀ 0) * T) := by
  set C : ℝ := 1 + max C₀ 0 with hCdef
  have hCnonneg : 0 ≤ C := by
    rw [hCdef]
    have := le_max_right C₀ 0
    linarith
  have hcont₁ : ContinuousOn γ₁ (Icc s t) := h₁.1
  have hcont₂ : ContinuousOn γ₂ (Icc s t) := h₂.1
  have hintE₁ : IntervalIntegrable (fun r : ℝ => E r (γ₁ r).1) volume s t := h₁.2.1
  have hintE₂ : IntervalIntegrable (fun r : ℝ => E r (γ₂ r).1) volume s t := h₂.2.1
  have hpos₁ : ∀ u ∈ Icc s t, (γ₁ u).1 = z₁.1 + ∫ r in s..u, (γ₁ r).2 :=
    fun u hu => h₁.2.2.2.1 u hu
  have hpos₂ : ∀ u ∈ Icc s t, (γ₂ u).1 = z₂.1 + ∫ r in s..u, (γ₂ r).2 :=
    fun u hu => h₂.2.2.2.1 u hu
  have hvel₁ : ∀ u ∈ Icc s t, (γ₁ u).2 = z₁.2 + (∫ r in s..u, E r (γ₁ r).1) +
      Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s) :=
    fun u hu => h₁.2.2.2.2 u hu
  have hvel₂ : ∀ u ∈ Icc s t, (γ₂ u).2 = z₂.2 + (∫ r in s..u, E r (γ₂ r).1) +
      Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s) :=
    fun u hu => h₂.2.2.2.2 u hu
  -- The integrated Grönwall inequality for the full phase difference.
  have hphase : ∀ u ∈ Icc s t,
      ‖γ₁ u - γ₂ u‖ ≤ ‖z₁.2 - z₂.2‖ + C * ∫ r in s..u, ‖γ₁ r - γ₂ r‖ := by
    intro u hu
    have hsub : Icc s u ⊆ Icc s t := fun r hr => ⟨hr.1, hr.2.trans hu.2⟩
    have hintV₁u : IntervalIntegrable (fun r : ℝ => (γ₁ r).2) volume s u :=
      (((hcont₁.mono hsub).snd).intervalIntegrable_of_Icc hu.1)
    have hintV₂u : IntervalIntegrable (fun r : ℝ => (γ₂ r).2) volume s u :=
      (((hcont₂.mono hsub).snd).intervalIntegrable_of_Icc hu.1)
    have hintE₁u : IntervalIntegrable (fun r : ℝ => E r (γ₁ r).1) volume s u :=
      hintE₁.mono_set (by
        rw [uIcc_of_le hu.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hu.2)
    have hintE₂u : IntervalIntegrable (fun r : ℝ => E r (γ₂ r).1) volume s u :=
      hintE₂.mono_set (by
        rw [uIcc_of_le hu.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hu.2)
    have hintgamma : IntervalIntegrable (fun r : ℝ => ‖γ₁ r - γ₂ r‖) volume s u :=
      ((((hcont₁.mono hsub).sub (hcont₂.mono hsub)).norm).intervalIntegrable_of_Icc hu.1)
    have hintgamma_nonneg : 0 ≤ ∫ r in s..u, ‖γ₁ r - γ₂ r‖ :=
      intervalIntegral.integral_nonneg hu.1 (fun r _ => norm_nonneg _)
    -- position difference
    have hXeq : (γ₁ u).1 - (γ₂ u).1 =
        ∫ r in s..u, ((γ₁ r).2 - (γ₂ r).2) := by
      rw [hpos₁ u hu, hpos₂ u hu, hpos, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hintV₁u hintV₂u]
    have hXnorm : ‖(γ₁ u).1 - (γ₂ u).1‖ ≤ ∫ r in s..u, ‖γ₁ r - γ₂ r‖ := by
      rw [hXeq]
      refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
      refine intervalIntegral.integral_mono_on hu.1 (hintV₁u.sub hintV₂u).norm
        hintgamma ?_
      intro r hr
      have h1 : ‖(γ₁ r).2 - (γ₂ r).2‖ ≤ ‖γ₁ r - γ₂ r‖ := by
        have := trkS2_norm_snd_le (γ₁ r - γ₂ r)
        simpa using this
      exact h1
    -- velocity difference
    have hVeq : (γ₁ u).2 - (γ₂ u).2 =
        (z₁.2 - z₂.2) + ∫ r in s..u, (E r (γ₁ r).1 - E r (γ₂ r).1) := by
      rw [hvel₁ u hu, hvel₂ u hu]
      calc (z₁.2 + (∫ r in s..u, E r (γ₁ r).1) + Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s)) -
            (z₂.2 + (∫ r in s..u, E r (γ₂ r).1) + Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s))
          = (z₁.2 - z₂.2) + ((∫ r in s..u, E r (γ₁ r).1) - ∫ r in s..u, E r (γ₂ r).1) := by
            abel
        _ = (z₁.2 - z₂.2) + ∫ r in s..u, (E r (γ₁ r).1 - E r (γ₂ r).1) := by
            rw [intervalIntegral.integral_sub hintE₁u hintE₂u]
    have hVnorm : ‖(γ₁ u).2 - (γ₂ u).2‖ ≤
        ‖z₁.2 - z₂.2‖ + max C₀ 0 * ∫ r in s..u, ‖γ₁ r - γ₂ r‖ := by
      rw [hVeq]
      refine (norm_add_le _ _).trans ?_
      have hIntNorm : ‖∫ r in s..u, (E r (γ₁ r).1 - E r (γ₂ r).1)‖ ≤
          ∫ r in s..u, max C₀ 0 * ‖γ₁ r - γ₂ r‖ := by
        refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
        refine intervalIntegral.integral_mono_on hu.1 (hintE₁u.sub hintE₂u).norm
          (hintgamma.const_mul (max C₀ 0)) ?_
        intro r hr
        have hrT : r ∈ Icc (0 : ℝ) T :=
          ⟨hs.trans hr.1, (hr.2.trans hu.2).trans htT⟩
        have hlip := hE_lip r hrT (γ₁ r).1 (γ₂ r).1
        have hle1 : C₀ * ‖(γ₁ r).1 - (γ₂ r).1‖ ≤ max C₀ 0 * ‖(γ₁ r).1 - (γ₂ r).1‖ :=
          mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg _)
        have hle2 : ‖(γ₁ r).1 - (γ₂ r).1‖ ≤ ‖γ₁ r - γ₂ r‖ := by
          have := trkS2_norm_fst_le (γ₁ r - γ₂ r)
          simpa using this
        exact hlip.trans (hle1.trans (mul_le_mul_of_nonneg_left hle2 (le_max_right C₀ 0)))
      have hIntMul : ∫ r in s..u, max C₀ 0 * ‖γ₁ r - γ₂ r‖ =
          max C₀ 0 * ∫ r in s..u, ‖γ₁ r - γ₂ r‖ :=
        intervalIntegral.integral_const_mul (max C₀ 0) _
      calc ‖z₁.2 - z₂.2‖ + ‖∫ r in s..u, (E r (γ₁ r).1 - E r (γ₂ r).1)‖
          ≤ ‖z₁.2 - z₂.2‖ + ∫ r in s..u, max C₀ 0 * ‖γ₁ r - γ₂ r‖ := by
            gcongr
        _ = ‖z₁.2 - z₂.2‖ + max C₀ 0 * ∫ r in s..u, ‖γ₁ r - γ₂ r‖ := by
            rw [hIntMul]
    have hphase_norm : ‖γ₁ u - γ₂ u‖ ≤
        ‖(γ₁ u).1 - (γ₂ u).1‖ + ‖(γ₁ u).2 - (γ₂ u).2‖ := by
      have hpair : γ₁ u - γ₂ u =
          ((γ₁ u).1 - (γ₂ u).1, (γ₁ u).2 - (γ₂ u).2) := by
        ext <;> simp
      rw [hpair]
      exact trkS2_norm_phase_le _
    have hmaxC : max C₀ 0 ≤ C := by rw [hCdef]; linarith
    have hXle : ‖(γ₁ u).1 - (γ₂ u).1‖ ≤ ‖z₁.2 - z₂.2‖ + C * ∫ r in s..u, ‖γ₁ r - γ₂ r‖ := by
      have h1 : ∫ r in s..u, ‖γ₁ r - γ₂ r‖ ≤ C * ∫ r in s..u, ‖γ₁ r - γ₂ r‖ := by
        have hC1 : (1 : ℝ) ≤ C := by rw [hCdef]; linarith [le_max_right C₀ 0]
        nlinarith
      have h2 : ‖z₁.2 - z₂.2‖ = ‖z₁.2 - z₂.2‖ + 0 := by ring
      linarith [norm_nonneg (z₁.2 - z₂.2)]
    have hVle : ‖(γ₁ u).2 - (γ₂ u).2‖ ≤ ‖z₁.2 - z₂.2‖ + C * ∫ r in s..u, ‖γ₁ r - γ₂ r‖ := by
      have h1 : max C₀ 0 * ∫ r in s..u, ‖γ₁ r - γ₂ r‖ ≤
          C * ∫ r in s..u, ‖γ₁ r - γ₂ r‖ :=
        mul_le_mul_of_nonneg_right hmaxC hintgamma_nonneg
      linarith
    linarith
  have hcont_norm : ContinuousOn (fun r : ℝ => ‖γ₁ r - γ₂ r‖) (Icc s t) :=
    (hcont₁.sub hcont₂).norm
  have hgw := trkS2_gronwall_integral (u := fun r : ℝ => ‖γ₁ r - γ₂ r‖)
    (a := s) (b := t) (c := ‖z₁.2 - z₂.2‖) (L := C) hst hcont_norm
    (fun r _ => norm_nonneg _) (norm_nonneg _) hCnonneg hphase
  intro u hu
  have hsub : Icc s u ⊆ Icc s t := fun r hr => ⟨hr.1, hr.2.trans hu.2⟩
  have hintV₁u : IntervalIntegrable (fun r : ℝ => (γ₁ r).2) volume s u :=
    (((hcont₁.mono hsub).snd).intervalIntegrable_of_Icc hu.1)
  have hintV₂u : IntervalIntegrable (fun r : ℝ => (γ₂ r).2) volume s u :=
    (((hcont₂.mono hsub).snd).intervalIntegrable_of_Icc hu.1)
  have hintgamma : IntervalIntegrable (fun r : ℝ => ‖γ₁ r - γ₂ r‖) volume s u :=
    ((((hcont₁.mono hsub).sub (hcont₂.mono hsub)).norm).intervalIntegrable_of_Icc hu.1)
  have hXeq : (γ₁ u).1 - (γ₂ u).1 =
      ∫ r in s..u, ((γ₁ r).2 - (γ₂ r).2) := by
    rw [hpos₁ u hu, hpos₂ u hu, hpos, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hintV₁u hintV₂u]
  have hXnorm : ‖(γ₁ u).1 - (γ₂ u).1‖ ≤ ∫ r in s..u, ‖γ₁ r - γ₂ r‖ := by
    rw [hXeq]
    refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
    refine intervalIntegral.integral_mono_on hu.1 (hintV₁u.sub hintV₂u).norm hintgamma ?_
    intro r hr
    have h1 : ‖(γ₁ r).2 - (γ₂ r).2‖ ≤ ‖γ₁ r - γ₂ r‖ := by
      have := trkS2_norm_snd_le (γ₁ r - γ₂ r)
      simpa using this
    exact h1
  have hbdd : ∀ r ∈ Icc s u,
      ‖γ₁ r - γ₂ r‖ ≤ ‖z₁.2 - z₂.2‖ * Real.exp (C * (u - s)) := by
    intro r hr
    have hrt : r ∈ Icc s t := ⟨hr.1, hr.2.trans hu.2⟩
    have h1 := hgw r hrt
    have hexp_le : Real.exp (C * (r - s)) ≤ Real.exp (C * (u - s)) := by
      apply Real.exp_le_exp.mpr
      have hle : r - s ≤ u - s := by linarith [hr.2]
      exact mul_le_mul_of_nonneg_left hle hCnonneg
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
  have hIntBound : ∫ r in s..u, ‖γ₁ r - γ₂ r‖ ≤
      ∫ r in s..u, ‖z₁.2 - z₂.2‖ * Real.exp (C * (u - s)) := by
    refine intervalIntegral.integral_mono_on hu.1 hintgamma intervalIntegrable_const ?_
    intro r hr
    exact hbdd r hr
  have hIntVal : ∫ r in s..u, ‖z₁.2 - z₂.2‖ * Real.exp (C * (u - s)) =
      (u - s) * ‖z₁.2 - z₂.2‖ * Real.exp (C * (u - s)) := by
    rw [intervalIntegral.integral_const]
    simp [sub_eq_add_neg, mul_comm, mul_left_comm]
  have hExpT : Real.exp (C * (u - s)) ≤ Real.exp (C * T) := by
    apply Real.exp_le_exp.mpr
    have hle : u - s ≤ T := by linarith [hu.2, htT, hs]
    exact mul_le_mul_of_nonneg_left hle hCnonneg
  calc ‖(γ₁ u).1 - (γ₂ u).1‖
      ≤ ∫ r in s..u, ‖γ₁ r - γ₂ r‖ := hXnorm
    _ ≤ ∫ r in s..u, ‖z₁.2 - z₂.2‖ * Real.exp (C * (u - s)) := hIntBound
    _ = (u - s) * ‖z₁.2 - z₂.2‖ * Real.exp (C * (u - s)) := hIntVal
    _ ≤ (u - s) * ‖z₁.2 - z₂.2‖ * Real.exp (C * T) := by
        have hnn : 0 ≤ (u - s) * ‖z₁.2 - z₂.2‖ :=
          mul_nonneg (by linarith [hu.1]) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hExpT hnn

/-- If a map `g : Pos → Pos` has bounded difference quotients along every line through
`v₀`, then its Fréchet derivative at `v₀` obeys the same bound.  No differentiability is
assumed: when `g` is not differentiable, `fderiv` is zero. -/
lemma trkS2_fderiv_le_of_line_bound {g : Pos → Pos} {v₀ : Pos} {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ (w : Pos) (τ : ℝ), τ ≠ 0 → ‖g (v₀ + τ • w) - g v₀‖ ≤ M * |τ| * ‖w‖) :
    ‖fderiv ℝ g v₀‖ ≤ M := by
  by_cases hg : DifferentiableAt ℝ g v₀
  · refine ContinuousLinearMap.opNorm_le_bound _ hM ?_
    intro w
    have hline : HasDerivAt (fun τ : ℝ => v₀ + τ • w) w 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => τ • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      simpa using h1.const_add v₀
    have hg' : HasFDerivAt g (fderiv ℝ g v₀) (v₀ + (0 : ℝ) • w) := by
      simpa using hg.hasFDerivAt
    have hcomp : HasDerivAt (fun τ : ℝ => g (v₀ + τ • w)) (fderiv ℝ g v₀ w) 0 :=
      hg'.comp_hasDerivAt 0 hline
    have htend : Tendsto (fun τ : ℝ => ‖τ⁻¹ • (g (v₀ + τ • w) - g v₀)‖)
        (𝓝[≠] (0 : ℝ)) (𝓝 ‖fderiv ℝ g v₀ w‖) := by
      simpa [Function.comp_def] using (continuous_norm.tendsto _).comp hcomp.tendsto_slope_zero
    have hevent : ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
        ‖τ⁻¹ • (g (v₀ + τ • w) - g v₀)‖ ≤ M * ‖w‖ := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτne : τ ≠ 0 := by simpa using hτ
      have hτpos : 0 < |τ| := abs_pos.mpr hτne
      have hb := h w τ hτne
      calc ‖τ⁻¹ • (g (v₀ + τ • w) - g v₀)‖
          = |τ⁻¹| * ‖g (v₀ + τ • w) - g v₀‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ = |τ|⁻¹ * ‖g (v₀ + τ • w) - g v₀‖ := by rw [abs_inv]
        _ ≤ |τ|⁻¹ * (M * |τ| * ‖w‖) :=
            mul_le_mul_of_nonneg_left hb (inv_pos.mpr hτpos).le
        _ = (|τ|⁻¹ * |τ|) * (M * ‖w‖) := by ring
        _ = M * ‖w‖ := by
            rw [inv_mul_cancel₀ hτpos.ne']
            ring
    exact le_of_tendsto htend hevent
  · rw [fderiv_zero_of_not_differentiableAt hg, norm_zero]
    exact hM

/-- Bound `‖D_v X_{s,t}‖ ≤ C (t-s)` for any family satisfying the reference flow equation.
The constant `C = exp ((1 + max C₀ 0) * T)` depends only on `T` and `C₀`, and is
independent of the noise path, of the times `s ≤ t`, and of the diffusivity `ν`. -/
theorem trkS2_deriv_bound_of_flowEq
    {ν C₀ T : ℝ}
    {E : ℝ → Pos → Pos}
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase}
    (hΦ : trkS2FlowEq ν E T Φ) :
    ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T → ∀ z : Phase,
      ‖trkS2DvX Φ p s t z‖ ≤ Real.exp ((1 + max C₀ 0) * T) * (t - s) := by
  intro p s t hs hst htT z
  have hM_nonneg : 0 ≤ Real.exp ((1 + max C₀ 0) * T) * (t - s) :=
    mul_nonneg (Real.exp_pos _).le (by linarith)
  set g : Pos → Pos := fun v => (Φ p s t (z.1, v)).1 with hg
  have hline : ∀ (w : Pos) (τ : ℝ), τ ≠ 0 →
      ‖g (z.2 + τ • w) - g z.2‖ ≤
        (Real.exp ((1 + max C₀ 0) * T) * (t - s)) * |τ| * ‖w‖ := by
    intro w τ hτ
    set z₁ : Phase := (z.1, z.2) with hz₁
    set z₂ : Phase := (z.1, z.2 + τ • w) with hz₂
    obtain ⟨γ₁, h₁, hΦ₁⟩ := hΦ p s t hs hst htT z₁
    obtain ⟨γ₂, h₂, hΦ₂⟩ := hΦ p s t hs hst htT z₂
    have hdiff := trkS2_ref_diff_bound hs hst htT hE_lip (p := p)
      (z₁ := z₁) (z₂ := z₂) (by simp [hz₁, hz₂]) h₁ h₂ t ⟨hst, le_rfl⟩
    have hz₁val : (Φ p s t (z.1, z.2)).1 = (γ₁ t).1 := by
      have := congrArg (fun q : Phase => q.1) hΦ₁
      simpa [hz₁] using this
    have hz₂val : (Φ p s t (z.1, z.2 + τ • w)).1 = (γ₂ t).1 := by
      have := congrArg (fun q : Phase => q.1) hΦ₂
      simpa [hz₂] using this
    have hgdiff : ‖g (z.2 + τ • w) - g z.2‖ = ‖(γ₂ t).1 - (γ₁ t).1‖ := by
      simp only [hg, hz₂val, hz₁val]
    rw [hgdiff]
    have hnormv : ‖z₁.2 - z₂.2‖ = |τ| * ‖w‖ := by
      have hzv : z₁.2 - z₂.2 = -(τ • w) := by
        simp only [hz₁, hz₂]
        simp [sub_eq_add_neg]
      rw [hzv, norm_neg, norm_smul, Real.norm_eq_abs]
    calc ‖(γ₂ t).1 - (γ₁ t).1‖ = ‖(γ₁ t).1 - (γ₂ t).1‖ := norm_sub_rev _ _
      _ ≤ (t - s) * ‖z₁.2 - z₂.2‖ * Real.exp ((1 + max C₀ 0) * T) := hdiff
      _ = (Real.exp ((1 + max C₀ 0) * T) * (t - s)) * |τ| * ‖w‖ := by
          rw [hnormv]; ring
  have hbound := trkS2_fderiv_le_of_line_bound (g := g) (v₀ := z.2)
    (M := Real.exp ((1 + max C₀ 0) * T) * (t - s)) hM_nonneg hline
  simpa [trkS2DvX, g] using hbound

end VPFPChaos.Tracking.S2
