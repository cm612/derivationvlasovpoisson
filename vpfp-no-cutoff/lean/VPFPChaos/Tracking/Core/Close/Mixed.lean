module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Directional derivatives of an integral identity

For a family `g r` of functions on a normed space `V` and a direction `h`, if
`f s z = f t z - ∫ r in s..t, g r z` for `s ∈ [0,t]`, then the directional derivatives satisfy the
same identity: `D_h f s z = D_h f t z - ∫ r in s..t, D_h g r z`.

Main declarations: `trkCL_line_deriv`, `trkCL_dir_integral`, `trkCL_mixed_identity`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open Set Filter Topology MeasureTheory
open scoped Interval

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivative of a differentiable function along a line through `z`. -/
theorem trkCL_line_deriv {F : V → ℝ} {z h : V} (hF : DifferentiableAt ℝ F z) :
    HasDerivAt (fun τ : ℝ => F (z + τ • h)) (fderiv ℝ F z h) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => z + τ • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)

/-- Derivative along a line of the integral `∫ r in s..t, g r (z + τ h)`. -/
theorem trkCL_dir_integral {g : ℝ → V → ℝ} {s t : ℝ} {z h : V}
    (hs : s ∈ Icc (0 : ℝ) t) (ht : t ∈ Icc (0 : ℝ) t)
    (hgd : ∀ r ∈ Icc (0 : ℝ) t, ∀ w : V, DifferentiableAt ℝ (g r) w)
    (hgc : ContinuousOn (fun p : ℝ × V => g p.1 p.2) (Icc 0 t ×ˢ univ))
    (hDg : ContinuousOn (fun p : ℝ × V => fderiv ℝ (g p.1) p.2 h) (Icc 0 t ×ˢ univ)) :
    HasDerivAt (fun τ : ℝ => ∫ r in s..t, g r (z + τ • h))
      (∫ r in s..t, fderiv ℝ (g r) z h) 0 := by
  have hsub : uIcc s t ⊆ Icc 0 t := uIcc_subset_Icc hs ht
  have hIoc : Ι s t ⊆ uIcc s t := Set.uIoc_subset_uIcc
  have hIoc' : Ι s t ⊆ Icc 0 t := hIoc.trans hsub
  -- the integrand and its derivative are continuous in `r` for each fixed shift
  have hcont_g : ∀ τ : ℝ, ContinuousOn (fun r => g r (z + τ • h)) (uIcc s t) := by
    intro τ
    exact (hgc.comp (f := fun r : ℝ => (r, z + τ • h)) (s := uIcc s t)
      (by fun_prop) (fun r hr => ⟨hsub hr, mem_univ _⟩))
  have hcont_D : ∀ τ : ℝ, ContinuousOn (fun r => fderiv ℝ (g r) (z + τ • h) h) (uIcc s t) := by
    intro τ
    exact (hDg.comp (f := fun r : ℝ => (r, z + τ • h)) (s := uIcc s t)
      (by fun_prop) (fun r hr => ⟨hsub hr, mem_univ _⟩))
  -- uniform bound of the derivative for `τ ∈ closedBall 0 1`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ r ∈ uIcc s t, ∀ τ ∈ Metric.closedBall (0 : ℝ) 1,
      ‖fderiv ℝ (g r) (z + τ • h) h‖ ≤ M := by
    have hK : IsCompact (uIcc s t ×ˢ Metric.closedBall (0 : ℝ) 1) :=
      isCompact_uIcc.prod (isCompact_closedBall _ _)
    have hc : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (g p.1) (z + p.2 • h) h)
        (uIcc s t ×ˢ Metric.closedBall (0 : ℝ) 1) :=
      hDg.comp (f := fun p : ℝ × ℝ => (p.1, z + p.2 • h))
        (s := uIcc s t ×ˢ Metric.closedBall (0 : ℝ) 1) (by fun_prop)
        (fun p hp => ⟨hsub hp.1, mem_univ _⟩)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨M, fun r hr τ hτ => hM (r, τ) (Set.mk_mem_prod hr hτ)⟩
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := s) (b := t) (F := fun τ r => g r (z + τ • h)) (F' := fun τ r => fderiv ℝ (g r) (z + τ • h) h)
    (x₀ := 0) (s := Metric.ball (0 : ℝ) 1) (bound := fun _ => M) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall fun τ =>
      ContinuousOn.aestronglyMeasurable ((hcont_g τ).mono hIoc) measurableSet_uIoc)
    ((hcont_g 0).intervalIntegrable)
    (ContinuousOn.aestronglyMeasurable ((hcont_D 0).mono hIoc) measurableSet_uIoc)
    (ae_of_all _ fun r hr τ hτ => hM r (hIoc hr) τ (Metric.ball_subset_closedBall hτ))
    intervalIntegrable_const
    (ae_of_all _ fun r hr τ _ => by
      have h1 : HasDerivAt (fun σ : ℝ => z + σ • h) h τ := by
        simpa using ((hasDerivAt_id τ).smul_const h).const_add z
      exact (hgd r (hIoc' hr) (z + τ • h)).hasFDerivAt.comp_hasDerivAt τ h1)
  have h0 := key.2
  simp only [zero_smul, add_zero] at h0
  exact h0

/-- Directional derivative of the integral identity `f s z = f t z - ∫ r in s..t, g r z`. -/
theorem trkCL_mixed_identity {f g : ℝ → V → ℝ} {t : ℝ} {h : V}
    (hfg : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : V, f s z = f t z - ∫ r in s..t, g r z)
    (hfd : ∀ s ∈ Icc (0 : ℝ) t, ∀ w : V, DifferentiableAt ℝ (f s) w)
    (hgd : ∀ r ∈ Icc (0 : ℝ) t, ∀ w : V, DifferentiableAt ℝ (g r) w)
    (hgc : ContinuousOn (fun p : ℝ × V => g p.1 p.2) (Icc 0 t ×ˢ univ))
    (hDg : ContinuousOn (fun p : ℝ × V => fderiv ℝ (g p.1) p.2 h) (Icc 0 t ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (z : V) :
    fderiv ℝ (f s) z h = fderiv ℝ (f t) z h - ∫ r in s..t, fderiv ℝ (g r) z h := by
  have ht : t ∈ Icc (0 : ℝ) t := ⟨hs.1.trans hs.2, le_rfl⟩
  have hA := trkCL_line_deriv (h := h) (hfd s hs z)
  have hB := trkCL_line_deriv (h := h) (hfd t ht z)
  have hC := trkCL_dir_integral hs ht hgd hgc hDg (z := z)
  have hEq : (fun τ : ℝ => f s (z + τ • h)) =
      fun τ : ℝ => f t (z + τ • h) - ∫ r in s..t, g r (z + τ • h) :=
    funext fun τ => hfg s hs _
  rw [hEq] at hA
  exact hA.unique (hB.sub hC)

end VPFPChaos.Tracking.Core
