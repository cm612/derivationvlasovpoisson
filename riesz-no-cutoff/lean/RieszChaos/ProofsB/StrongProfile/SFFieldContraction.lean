module

public import RieszChaos.ProofsB.StrongProfile.SFDensityDiff

/-!
# Contraction bound for the Riesz field map

Combining the density difference bound with the `L¹` kernel bound at decay
rate `1/32`, we obtain a uniform contraction estimate in the sup norm of
fields.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace
open Classical

namespace RieszChaos.I1

open RieszChaos

/-- Chosen uniform kernel constant at decay rate `1/32`. -/
noncomputable def spKernelC32 (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  Classical.choose (spKernelIntegralBound (α := α) (c := 1 / 32) hα hα2 (by norm_num))

lemma spKernelC32_spec (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    0 ≤ spKernelC32 α hα hα2 ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2)) volume) ∧
      (∀ x : Pos, (∫ y : Pos, ‖rieszKernel α (x - y)‖ *
        Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2)) ≤ spKernelC32 α hα hα2) :=
  Classical.choose_spec (spKernelIntegralBound (α := α) (c := 1 / 32) hα hα2 (by norm_num))

/-- Difference of the field maps of two bounded Lipschitz fields, in terms of
a uniform bound `D` on their difference. -/
lemma sp_fieldMap_diff_bound {α τ M L D : ℝ} {E1 E2 : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    (hEc1 : Continuous (fun p : ℝ × Pos => E1 p.1 p.2))
    (hEc2 : Continuous (fun p : ℝ × Pos => E2 p.1 p.2))
    (hLip1 : ∀ (t : ℝ) (x y : Pos), ‖E1 t x - E1 t y‖ ≤ L * ‖x - y‖)
    (hLip2 : ∀ (t : ℝ) (x y : Pos), ‖E2 t x - E2 t y‖ ≤ L * ‖x - y‖)
    (hM1 : ∀ (t : ℝ) (x : Pos), ‖E1 t x‖ ≤ M)
    (hM2 : ∀ (t : ℝ) (x : Pos), ‖E2 t x‖ ≤ M)
    (hD : ∀ (r : ℝ) (x : Pos), ‖E1 r x - E2 r x‖ ≤ D) :
    ∀ (t : ℝ) (x : Pos),
      ‖spFieldMap α τ E1 t x - spFieldMap α τ E2 t x‖ ≤
        ((spDatumDerivC * Real.exp (1 / 16)) * (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ)) *
          Real.exp ((max 1 L) * τ) * (D * τ) * spKernelC32 α hα hα2 := by
  obtain ⟨hCk0, hKint, hKbd⟩ := spKernelC32_spec α hα hα2
  intro t x
  set t' := spClamp τ t with ht'_def
  obtain ⟨ht'0, ht'τ⟩ := spClamp_mem hτ0 t
  let ρ1 : Pos → ℝ := spatialDensity (spTransDens E1) t'
  let ρ2 : Pos → ℝ := spatialDensity (spTransDens E2) t'
  have hint1 := sp_fieldIntegrand_integrable (E := E1) (τ := τ) (M := M) (L := L)
    hα hα2 hL0 hEc1 hLip1 hM1 hτ1 hMτ x ht'0 ht'τ
  have hint2 := sp_fieldIntegrand_integrable (E := E2) (τ := τ) (M := M) (L := L)
    hα hα2 hL0 hEc2 hLip2 hM2 hτ1 hMτ x ht'0 ht'τ
  have hdiff_int : Integrable (fun y : Pos =>
      ρ1 y • rieszKernel α (x - y) - ρ2 y • rieszKernel α (x - y)) volume := by
    have h1 : Integrable (fun y : Pos => ρ1 y • rieszKernel α (x - y)) volume := hint1
    have h2 : Integrable (fun y : Pos => ρ2 y • rieszKernel α (x - y)) volume := hint2
    exact h1.sub h2
  have hdifference : (∫ y : Pos, ρ1 y • rieszKernel α (x - y)) -
        (∫ y : Pos, ρ2 y • rieszKernel α (x - y)) =
      ∫ y : Pos, (ρ1 y • rieszKernel α (x - y) - ρ2 y • rieszKernel α (x - y)) := by
    exact (integral_sub hint1 hint2).symm
  have hnorm_le : ‖spFieldMap α τ E1 t x - spFieldMap α τ E2 t x‖ ≤
      ∫ y : Pos, ‖ρ1 y • rieszKernel α (x - y) - ρ2 y • rieszKernel α (x - y)‖ := by
    have hfun : spFieldMap α τ E1 t x - spFieldMap α τ E2 t x =
        (∫ y : Pos, ρ1 y • rieszKernel α (x - y)) -
          (∫ y : Pos, ρ2 y • rieszKernel α (x - y)) := rfl
    rw [hfun, hdifference]
    exact norm_integral_le_integral_norm _
  let Cdens : ℝ := (spDatumDerivC * Real.exp (1 / 16)) *
    (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ)
  have hCdens0 : 0 ≤ Cdens := by
    have hCg0 : 0 ≤ spDatumDerivC * Real.exp (1 / 16) := by
      have := spDatumDerivC_spec.1; positivity
    have hpi0 : 0 ≤ (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_nonneg (div_pos Real.pi_pos (by norm_num)).le _
    simp only [Cdens]; positivity
  let Cfac : ℝ := Cdens * (Real.exp ((max 1 L) * τ) * (D * t'))
  have hCfac0 : 0 ≤ Cfac := by
    have hexpt : 0 ≤ Real.exp ((max 1 L) * τ) * (D * t') := by
      have := Real.exp_pos ((max 1 L) * τ)
      exact mul_nonneg this.le (mul_nonneg hD0 ht'0)
    positivity
  have hpoint : ∀ y : Pos,
      ‖ρ1 y • rieszKernel α (x - y) - ρ2 y • rieszKernel α (x - y)‖ ≤
        Cfac * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2)) := by
    intro y
    have hρ := sp_density_diff_bound (E1 := E1) (E2 := E2) (M := M) (L := L) (D := D)
      hL0 hD0 hτ1 hMτ hEc1 hEc2 hLip1 hLip2 hM1 hM2 hD ht'0 ht'τ y
    have hsub : ρ1 y • rieszKernel α (x - y) - ρ2 y • rieszKernel α (x - y) =
        (ρ1 y - ρ2 y) • rieszKernel α (x - y) := by
      rw [sub_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have h1 : ‖ρ1 y - ρ2 y‖ * ‖rieszKernel α (x - y)‖ ≤
        (Cdens * (Real.exp ((max 1 L) * τ) * (D * t')) *
          Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ := by
      exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    calc ‖ρ1 y - ρ2 y‖ * ‖rieszKernel α (x - y)‖
        ≤ (Cdens * (Real.exp ((max 1 L) * τ) * (D * t')) *
            Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ := h1
      _ = Cfac * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2)) := by
          simp only [Cfac, Cdens]; ring
  have hmajor : Integrable (fun y : Pos =>
      Cfac * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2))) volume :=
    (hKint x).const_mul Cfac
  have hnormdiff_int : Integrable (fun y : Pos =>
      ‖ρ1 y • rieszKernel α (x - y) - ρ2 y • rieszKernel α (x - y)‖) volume :=
    hdiff_int.norm
  have hmono : (∫ y : Pos,
        ‖ρ1 y • rieszKernel α (x - y) - ρ2 y • rieszKernel α (x - y)‖) ≤
      ∫ y : Pos, Cfac * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2)) :=
    integral_mono hnormdiff_int hmajor hpoint
  have hint_eq : (∫ y : Pos,
        Cfac * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2))) =
      Cfac * (∫ y : Pos, ‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2)) :=
    integral_const_mul _ _
  have hDτ : Cfac * spKernelC32 α hα hα2 ≤
      Cdens * Real.exp ((max 1 L) * τ) * (D * τ) * spKernelC32 α hα hα2 := by
    have hCk0' : 0 ≤ spKernelC32 α hα hα2 := hCk0
    have hDt_le : D * t' ≤ D * τ := mul_le_mul_of_nonneg_left ht'τ hD0
    have hExp0 : 0 ≤ Real.exp ((max 1 L) * τ) := (Real.exp_pos _).le
    have h1 : Cdens * (Real.exp ((max 1 L) * τ) * (D * t')) ≤
        Cdens * (Real.exp ((max 1 L) * τ) * (D * τ)) := by
      gcongr
    calc Cfac * spKernelC32 α hα hα2
        = (Cdens * (Real.exp ((max 1 L) * τ) * (D * t'))) *
            spKernelC32 α hα hα2 := rfl
      _ ≤ (Cdens * (Real.exp ((max 1 L) * τ) * (D * τ))) *
            spKernelC32 α hα hα2 := by gcongr
      _ = Cdens * Real.exp ((max 1 L) * τ) * (D * τ) * spKernelC32 α hα hα2 := by ring
  calc ‖spFieldMap α τ E1 t x - spFieldMap α τ E2 t x‖
      ≤ ∫ y : Pos, ‖ρ1 y • rieszKernel α (x - y) - ρ2 y • rieszKernel α (x - y)‖ := hnorm_le
    _ ≤ ∫ y : Pos, Cfac * (‖rieszKernel α (x - y)‖ *
          Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2)) := hmono
    _ = Cfac * (∫ y : Pos, ‖rieszKernel α (x - y)‖ *
          Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2)) := hint_eq
    _ ≤ Cfac * spKernelC32 α hα hα2 := mul_le_mul_of_nonneg_left (hKbd x) hCfac0
    _ ≤ Cdens * Real.exp ((max 1 L) * τ) * (D * τ) * spKernelC32 α hα hα2 := hDτ
    _ = ((spDatumDerivC * Real.exp (1 / 16)) * (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ)) *
          Real.exp ((max 1 L) * τ) * (D * τ) * spKernelC32 α hα hα2 := by
        simp only [Cdens]

end RieszChaos.I1
