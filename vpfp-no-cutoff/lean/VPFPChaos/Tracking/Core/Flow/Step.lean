module

public import VPFPChaos.Tracking.Core.Flow.Induct

/-!
# Components of the augmented flow and the linear identification

For a solution `γ₁` of the augmented system, its first component solves the original equation,
its second component satisfies the integral form of the cut-off linearised equation, and it is
bounded by a fixed multiple of its initial value. When that initial value is small, the cut-off is
inactive, so the second component solves the linearised equation.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core.Flow

open Set Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

/-- Growth constant of the linearised flow on `[0, T]`. -/
noncomputable def trkCF_Dc (M₁ T : ℝ) : ℝ := 1 + max M₁ 0 * T * Real.exp (max M₁ 0 * T)

/-- The first component of a solution of the augmented system solves the original system. -/
theorem trkCF_aug_fst {ι : Type} {F : ι → ℝ → V → V} {i : ι} {T s t : ℝ}
    (hsub : Icc s t ⊆ Icc 0 T)
    (hc : ContinuousOn (fun p : ℝ × (V × V) => trkCF_aug F i p.1 p.2) (Icc 0 T ×ˢ univ))
    {γ₁ : ℝ → V × V} (h : trkCF_IsSol (trkCF_aug F i) s t γ₁) :
    trkCF_IsSol (F i) s t (fun u => (γ₁ u).1) := by
  obtain ⟨hcont, hrep⟩ := h
  refine ⟨continuous_fst.comp_continuousOn hcont, fun u hu => ?_⟩
  have hint := trkCF_integrand_continuousOn hc hsub hcont
  have hI : IntervalIntegrable (fun r => trkCF_aug F i r (γ₁ r)) volume s u :=
    (hint.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
  have hfst : (∫ r in s..u, (trkCF_aug F i r (γ₁ r)).1) =
      (∫ r in s..u, trkCF_aug F i r (γ₁ r)).1 := by
    simpa using (ContinuousLinearMap.fst ℝ V V).intervalIntegral_comp_comm hI
  show (γ₁ u).1 = (γ₁ s).1 + ∫ r in s..u, (trkCF_aug F i r (γ₁ r)).1
  rw [hrep u hu, Prod.fst_add, hfst]

/-- The second component of a solution of the augmented system has the integral form of the
cut-off linearised equation. -/
theorem trkCF_aug_snd {ι : Type} {F : ι → ℝ → V → V} {i : ι} {T s t : ℝ}
    (hsub : Icc s t ⊆ Icc 0 T)
    (hc : ContinuousOn (fun p : ℝ × (V × V) => trkCF_aug F i p.1 p.2) (Icc 0 T ×ˢ univ))
    {γ₁ : ℝ → V × V} (h : trkCF_IsSol (trkCF_aug F i) s t γ₁) :
    ∀ u ∈ Icc s t, (γ₁ u).2 = (γ₁ s).2 +
      ∫ r in s..u, fderiv ℝ (F i r) (γ₁ r).1 (trkCF_cut (γ₁ r).2) := by
  obtain ⟨hcont, hrep⟩ := h
  intro u hu
  have hint := trkCF_integrand_continuousOn hc hsub hcont
  have hI : IntervalIntegrable (fun r => trkCF_aug F i r (γ₁ r)) volume s u :=
    (hint.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
  have hsnd : (∫ r in s..u, (trkCF_aug F i r (γ₁ r)).2) =
      (∫ r in s..u, trkCF_aug F i r (γ₁ r)).2 := by
    simpa using (ContinuousLinearMap.snd ℝ V V).intervalIntegral_comp_comm hI
  show (γ₁ u).2 = (γ₁ s).2 + ∫ r in s..u, (trkCF_aug F i r (γ₁ r)).2
  rw [hrep u hu, Prod.snd_add, hsnd]

/-- Growth of the second component of a solution of the augmented system. -/
theorem trkCF_aug_growth {ι : Type} {F : ι → ℝ → V → V} {i : ι} {M₁ T s t : ℝ}
    (hM : ∀ r y, ‖fderiv ℝ (F i r) y‖ ≤ M₁) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hc : ContinuousOn (fun p : ℝ × (V × V) => trkCF_aug F i p.1 p.2) (Icc 0 T ×ˢ univ))
    {γ₁ : ℝ → V × V} (h : trkCF_IsSol (trkCF_aug F i) s t γ₁) :
    ∀ u ∈ Icc s t, ‖(γ₁ u).2‖ ≤ trkCF_Dc M₁ T * ‖(γ₁ s).2‖ := by
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT
  have hLm : 0 ≤ max M₁ 0 := le_max_right _ _
  have hint := trkCF_integrand_continuousOn hc hsub h.1
  have hfc : ContinuousOn (fun r => fderiv ℝ (F i r) (γ₁ r).1 (trkCF_cut (γ₁ r).2)) (Icc s t) :=
    continuous_snd.comp_continuousOn hint
  have hf : ∀ r ∈ Icc s t, ‖fderiv ℝ (F i r) (γ₁ r).1 (trkCF_cut (γ₁ r).2)‖ ≤
      max M₁ 0 * ‖(γ₁ r).2‖ := by
    intro r _
    have h1 := (fderiv ℝ (F i r) (γ₁ r).1).le_opNorm (trkCF_cut (γ₁ r).2)
    have h2 : ‖fderiv ℝ (F i r) (γ₁ r).1‖ ≤ max M₁ 0 := (hM r _).trans (le_max_left _ _)
    have h3 := trkCF_cut_norm_le (γ₁ r).2
    calc ‖fderiv ℝ (F i r) (γ₁ r).1 (trkCF_cut (γ₁ r).2)‖
        ≤ ‖fderiv ℝ (F i r) (γ₁ r).1‖ * ‖trkCF_cut (γ₁ r).2‖ := h1
      _ ≤ max M₁ 0 * ‖trkCF_cut (γ₁ r).2‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ max M₁ 0 * ‖(γ₁ r).2‖ := mul_le_mul_of_nonneg_left h3 hLm
  have hη : ContinuousOn (fun u => (γ₁ u).2) (Icc s t) :=
    continuous_snd.comp_continuousOn h.1
  exact trkCF_lin_grow hs hst htT hLm hη hfc (fun u hu => trkCF_aug_snd hsub hc h u hu) hf

/-- When the initial variation is small, the second component of the augmented trajectory solves
the linearised equation along the first component (the cut-off is inactive). -/
theorem trkCF_aug_linear {ι : Type} {F : ι → ℝ → V → V} {i : ι} {M₁ T s t : ℝ}
    (hM : ∀ r y, ‖fderiv ℝ (F i r) y‖ ≤ M₁) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hc : ContinuousOn (fun p : ℝ × (V × V) => trkCF_aug F i p.1 p.2) (Icc 0 T ×ˢ univ))
    {γ₁ : ℝ → V × V} (h : trkCF_IsSol (trkCF_aug F i) s t γ₁)
    (hsmall : trkCF_Dc M₁ T * ‖(γ₁ s).2‖ ≤ 1) :
    trkCF_linSol (fun r y => fderiv ℝ (F i r) y) (fun u => (γ₁ u).1) s t
      (fun u => (γ₁ u).2) (γ₁ s).2 := by
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT
  have hη : ContinuousOn (fun u => (γ₁ u).2) (Icc s t) := continuous_snd.comp_continuousOn h.1
  have hgr := trkCF_aug_growth hM hs hst htT hc h
  have hone : ∀ u ∈ Icc s t, ‖(γ₁ u).2‖ ≤ 1 := fun u hu => (hgr u hu).trans hsmall
  refine ⟨⟨hη, fun u hu => ?_⟩, rfl⟩
  show (γ₁ u).2 = (γ₁ s).2 + ∫ r in s..u,
    fderiv ℝ (F i r) (γ₁ (trkCF_clamp s t r)).1 (γ₁ r).2
  rw [trkCF_aug_snd hsub hc h u hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hu.1] at hr
  have hr' : r ∈ Icc s t := ⟨hr.1, hr.2.trans hu.2⟩
  show fderiv ℝ (F i r) (γ₁ r).1 (trkCF_cut (γ₁ r).2) =
    fderiv ℝ (F i r) (γ₁ (trkCF_clamp s t r)).1 (γ₁ r).2
  rw [trkCF_clamp_eq hr', trkCF_cut_eq (hone r hr')]

end VPFPChaos.Tracking.Core.Flow
