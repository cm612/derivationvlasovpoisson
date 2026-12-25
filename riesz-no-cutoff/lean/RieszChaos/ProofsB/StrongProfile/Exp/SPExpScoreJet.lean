module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpLogJet

/-!
# Lipschitz velocity score from all-order logarithmic derivative bounds

If all positive-order phase derivatives of `log f_t` are bounded uniformly on
`[0, T+1]`, then the velocity score `∇_v log f_t` is uniformly bounded and
Lipschitz in the phase variable: the first derivative gives the bound and the
second derivative gives Lipschitz continuity by the mean value theorem.  In
particular the transported non-Gaussian density satisfies
`UniformBoundedLipschitzScore` under an all-order jet of the transporting
field.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos
open RepulsiveChaos.ExampleSplit

/-- Uniform all-order logarithmic derivative bounds imply a uniformly bounded
Lipschitz velocity score. -/
lemma uniformBoundedLipschitzScore_of_logDerivBounds {f : ℝ → Phase → ℝ} {T : ℝ}
    (hpos : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 < f t z)
    (hcd : ∀ t ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => Real.log (f t z)))
    (hlog : UniformLogDerivativeBounds T f) :
    UniformBoundedLipschitzScore T f := by
  obtain ⟨C1, -, hC1⟩ := hlog.bound 1 (by norm_num)
  obtain ⟨C2, -, hC2⟩ := hlog.bound 2 (by norm_num)
  have hscore_eq : ∀ (t : ℝ) (ht : t ∈ profileTimeInterval T) (z : Phase),
      velocityScore f t z =
        (toDual ℝ Pos).symm ((fderiv ℝ (fun z' : Phase => Real.log (f t z')) z).comp
          (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    intro t ht z
    rw [velocityScore_of_pos f t z (hpos t ht z)]
    have hdiff : DifferentiableAt ℝ (fun z' : Phase => Real.log (f t z')) z :=
      (hcd t ht).differentiable (by simp) z
    have hin : HasFDerivAt (fun w : Pos => ((z.1, w) : Phase))
        (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    have hsl := hdiff.hasFDerivAt.comp z.2 hin
    rw [gradient]
    exact congrArg (toDual ℝ Pos).symm hsl.fderiv
  constructor
  · refine ⟨max C1 0, le_max_right _ _, fun t ht z => ?_⟩
    rw [hscore_eq t ht z]
    rw [(toDual ℝ Pos).symm.norm_map]
    calc ‖(fderiv ℝ (fun z' : Phase => Real.log (f t z')) z).comp
          (ContinuousLinearMap.inr ℝ Pos Pos)‖
        ≤ ‖fderiv ℝ (fun z' : Phase => Real.log (f t z')) z‖ *
            ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (fun z' : Phase => Real.log (f t z')) z‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
      _ = ‖fderiv ℝ (fun z' : Phase => Real.log (f t z')) z‖ := mul_one _
      _ = ‖iteratedFDeriv ℝ 1 (fun z' : Phase => Real.log (f t z')) z‖ :=
          (norm_iteratedFDeriv_one _).symm
      _ ≤ C1 := hC1 t ht z
      _ ≤ max C1 0 := le_max_left _ _
  · refine ⟨max C2 0, le_max_right _ _, fun t ht z z' => ?_⟩
    rw [hscore_eq t ht z, hscore_eq t ht z']
    let g : Phase → ℝ := fun z' => Real.log (f t z')
    let F : Phase → (Phase →L[ℝ] ℝ) := fderiv ℝ g
    have hcdt : ContDiff ℝ (⊤ : ℕ∞) g := hcd t ht
    have hFdiff : Differentiable ℝ F :=
      (contDiff_infty_iff_fderiv.mp hcdt).2.differentiable (by simp)
    have hFbound : ∀ w : Phase, ‖fderiv ℝ F w‖ ≤ max C2 0 := by
      intro w
      rw [← norm_iteratedFDeriv_one (f := F) (x := w),
        show ‖iteratedFDeriv ℝ 1 F w‖ = ‖iteratedFDeriv ℝ 2 g w‖ from
          norm_iteratedFDeriv_fderiv]
      exact (hC2 t ht w).trans (le_max_left _ _)
    have hmvt : ‖F z' - F z‖ ≤ max C2 0 * ‖z' - z‖ :=
      (convex_univ).norm_image_sub_le_of_norm_fderiv_le
        (f := F) (s := Set.univ) (C := max C2 0)
        (fun w _ => hFdiff w) (fun w _ => hFbound w) (Set.mem_univ z) (Set.mem_univ z')
    have hsub : (toDual ℝ Pos).symm ((F z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) -
          (toDual ℝ Pos).symm ((F z').comp (ContinuousLinearMap.inr ℝ Pos Pos)) =
        (toDual ℝ Pos).symm (((F z) - F z').comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
      rw [← map_sub]
      rfl
    rw [hsub, (toDual ℝ Pos).symm.norm_map]
    calc ‖((F z) - F z').comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
        ≤ ‖F z - F z'‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖F z - F z'‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
      _ = ‖F z - F z'‖ := mul_one _
      _ = ‖F z' - F z‖ := norm_sub_rev _ _
      _ ≤ max C2 0 * ‖z' - z‖ := hmvt
      _ = max C2 0 * ‖z - z'‖ := by rw [norm_sub_rev]
      _ ≤ max C2 0 * phaseDist z z' := by
          gcongr
          exact prod_norm_le_phaseDist z z'

/-- **Uniformly bounded Lipschitz velocity score** for the transported
non-Gaussian density under an all-order jet of the given field. -/
theorem spExpTransDens_uniformBoundedLipschitzScore_of_jet {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hEjet : ∀ m : ℕ, 1 ≤ m →
      JetH unitW 0 m Pos (fun t : ℝ => fun x : Pos => E t x)) :
    UniformBoundedLipschitzScore (τ - 1) (spExpTransDens E) := by
  have hpos : ∀ t ∈ profileTimeInterval (τ - 1), ∀ z : Phase, 0 < spExpTransDens E t z := by
    intro t _ z
    unfold spExpTransDens spExpDatum spExpRaw
    exact mul_pos (inv_pos.mpr spExpRaw_integral_pos) (Real.exp_pos _)
  have hsch := spExpTransDens_uniformSchwartz_of_jet hL0 hEc hLip hM hτ0 hτ1 hMτ hEjet
  exact uniformBoundedLipschitzScore_of_logDerivBounds hpos
    (fun t ht => (hsch.contDiff t ht).log (fun z => ne_of_gt (hpos t ht z)))
    (spExpTransDens_uniformLogDerivativeBounds_of_jet hL0 hEc hLip hM hτ0 hτ1 hMτ hEjet)

end RieszChaos.I1
