module

public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.Soft.ExactCoulombDefs

/-!
# Frozen `exactCoulomb_projection_bound` reduced to the `O(ℓ)` shell estimate

Instantiates `exactCoulomb_projection_bound_of_shell_soft` for a full
`ExactCoulombSetup`, discharging every record field from the operator package
except the single analytic input `ExactCoulombTruncatedShellHSBound Td T`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Frame fields of `IsSoftVlasovFrameOn` are `SoftVlasovFrameFields`. -/
lemma softVlasovFrameFields_of_isSoftVlasovFrameOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : IsSoftVlasovFrameOn T0 f Φ) :
    SoftVlasovFrameFields T0 f Φ where
  identity := h.identity
  composition := h.composition
  contDiffOn := h.contDiffOn
  contDiffOn_backward := h.contDiffOn_backward
  deriv := h.deriv
  pushes_measure := h.pushes_measure
  pushes_measure_backward := h.pushes_measure_backward

/-- `softTruncationScale` agrees with `exactTruncationScale`. -/
lemma softTruncationScale_eq_exactTruncationScale (N : ℕ) :
    softTruncationScale N = exactTruncationScale N := rfl

/-- The kernel in the conclusion of `exactCoulomb_projection_bound_of_shell_soft`
is the frozen `exactCoulombProjectionKernel`. -/
lemma projectionKernel_eq_exactCoulombProjectionKernel
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) :
    (fun z z' : Phase =>
      kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
          (projectionDifferenceKernel χ f D.Φ σ N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (projectionDifferenceKernel χ f D.Φ σ N s))
          (D.ops.Pkernel N s t) z z') =
      exactCoulombProjectionKernel D N s t := by
  funext z z'
  unfold exactCoulombProjectionKernel projectionDifferenceKernel
  rw [softTruncationScale_eq_exactTruncationScale]

/-- **Frozen `exactCoulomb_projection_bound`, conditional on the regularised
`eq:U` shell estimate.**  All record fields of the exact-Coulomb operator
package are discharged; the regularised shell hypothesis is
`ExactCoulombTruncatedShellHSBound D.ops.Td T`. -/
theorem exactCoulomb_projection_bound_of_shell_setup
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hShell : ExactCoulombTruncatedShellHSBound (σ := σ) (f := f) D.ops.Td T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Real.sqrt (kernelHSSq (vlasovMeasure f 0)
            (exactCoulombProjectionKernel D N s t)) ≤
          C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by
  have hσ0 : 0 < σ := D.base.hσ0
  have hσ6 : σ < 1 / 6 := D.base.hσ
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hΦ : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have hPcont : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T0,
      ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ContDiff ℝ 1 (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
    Eventually.of_forall fun N s hs t ht =>
      D.ops.Pkernel_phase_contDiff N s ⟨hs.1, hs.2⟩ t ⟨ht.1, ht.2⟩
  have hPbdd : ∃ CP : ℝ, 0 ≤ CP ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T0, ∀ t ∈ Set.Icc (0 : ℝ) T0,
        ∀ z z' : Phase, |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N := by
    obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
    refine ⟨CP, hCP0, Filter.eventually_ge_atTop 1 |>.mono fun N hN s hs t ht z z' => ?_⟩
    exact hCP N hN s ⟨hs.1, hs.2⟩ t ⟨ht.1, ht.2⟩ z z'
  obtain ⟨C, hC0, hbound⟩ := exactCoulomb_projection_bound_of_shell_soft
    hTpos hT hσ0 hσ6 hT0 hχ hf hΦ (fun N s t => D.ops.Pkernel N s t)
    D.ops.Td D.ops.Ud D.ops.Pkernel_rep hPcont hPbdd D.ops.Td_rep D.ops.Ud_prop hShell
  refine ⟨C, hC0, hbound.mono fun N hN s hs t ht => ?_⟩
  rw [← projectionKernel_eq_exactCoulombProjectionKernel D N s t]
  exact hN s hs t ht

end RieszChaos.ProofsB
