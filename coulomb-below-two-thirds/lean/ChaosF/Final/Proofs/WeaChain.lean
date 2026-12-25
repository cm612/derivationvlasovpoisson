module

public import ChaosF.Final.Proofs.WeaDefs

/-! # Job W, step (a) chain rule (prefix `wea_`)

`wea_chain`: along a curve `γ` with `γ' = (V, F)` where `V = (γ u).2` (the Newton flow), the function `s ↦ φ s (γ s)`
of a `WeakTest` test has derivative `D_0 φ (γ u) + ⟪∇_v φ(γ u), F⟫`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

theorem wea_chain (T pad K : ℝ) (φ : ℝ → Phase → ℝ) (hφ : WeakTest T pad K φ) {u : ℝ}
    (hu : u ∈ paddedWindow T pad) (γ : ℝ → Phase) (F : Pos)
    (hγ : HasDerivAt γ ((γ u).2, F) u) :
    HasDerivAt (fun s => φ s (γ s))
      (timeTransport φ u (γ u) + inner ℝ (velocityGrad φ u (γ u)) F) u := by
  set Φ : ℝ × Phase → ℝ := fun p => φ p.1 p.2 with hΦdef
  have hmem : paddedWindow T pad ×ˢ (univ : Set Phase) ∈ nhds (u, γ u) := by
    apply IsOpen.mem_nhds _ (mk_mem_prod hu (mem_univ _))
    unfold paddedWindow
    exact isOpen_Ioo.prod isOpen_univ
  have hΦd : DifferentiableAt ℝ Φ (u, γ u) :=
    ((hφ.time_C1.contDiffAt hmem).differentiableAt (by norm_num))
  have hΦf : HasFDerivAt Φ (fderiv ℝ Φ (u, γ u)) (u, γ u) := hΦd.hasFDerivAt
  have hcurve : HasDerivAt (fun s => (s, γ s)) (1, ((γ u).2, F)) u :=
    (hasDerivAt_id u).prodMk hγ
  have hD : HasDerivAt (fun s => Φ (s, γ s)) (fderiv ℝ Φ (u, γ u) (1, ((γ u).2, F))) u :=
    HasFDerivAt.comp_hasDerivAt (l := Φ) (f := fun s => (s, γ s)) u hΦf hcurve
  -- the split of the direction `(1, (V, F))`
  have hsplit : ((1 : ℝ), (((γ u).2 : Pos), F)) = (1, ((γ u).2, 0)) + (0, (0, F)) := by
    simp
  -- the velocity derivative as the inner product with the gradient
  have hvel : fderiv ℝ Φ (u, γ u) (0, (0, F)) = inner ℝ (velocityGrad φ u (γ u)) F := by
    set z := γ u
    have hg := (hasFDerivAt_const (𝕜 := ℝ) u z.2).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))
    have hc := HasFDerivAt.comp z.2 hΦf hg
    have hfd : fderiv ℝ (fun v : Pos => φ u (z.1, v)) z.2 F = fderiv ℝ Φ (u, z) (0, (0, F)) := by
      have h := congrArg (fun L => L F) hc.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
        ContinuousLinearMap.id_apply] at h
      exact h
    simp only [velocityGrad, gradient, InnerProductSpace.toDual_symm_apply]
    exact hfd.symm
  have hTT : timeTransport φ u (γ u) = fderiv ℝ Φ (u, γ u) (1, ((γ u).2, 0)) := rfl
  convert hD using 1
  rw [hTT, hsplit, map_add, hvel]

/-- The chain-rule direction: `D_0 phi(z) + <nabla_v phi(z), F> = D phi(u,z) (1, (z.2, F))`. -/
theorem wea_dir (T pad K : ℝ) (φ : ℝ → Phase → ℝ) (hφ : WeakTest T pad K φ) {u : ℝ}
    (hu : u ∈ paddedWindow T pad) (z : Phase) (F : Pos) :
    timeTransport φ u z + inner ℝ (velocityGrad φ u z) F =
      fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (u, z) (1, (z.2, F)) := by
  set Φ : ℝ × Phase → ℝ := fun p => φ p.1 p.2 with hΦdef
  have hmem : paddedWindow T pad ×ˢ (univ : Set Phase) ∈ nhds (u, z) := by
    apply IsOpen.mem_nhds _ (mk_mem_prod hu (mem_univ _))
    unfold paddedWindow
    exact isOpen_Ioo.prod isOpen_univ
  have hΦf : HasFDerivAt Φ (fderiv ℝ Φ (u, z)) (u, z) :=
    ((hφ.time_C1.contDiffAt hmem).differentiableAt (by norm_num)).hasFDerivAt
  have hsplit : ((1 : ℝ), (z.2, F)) = (1, (z.2, 0)) + (0, (0, F)) := by
    simp
  have hvel : fderiv ℝ Φ (u, z) (0, (0, F)) = inner ℝ (velocityGrad φ u z) F := by
    have hg := (hasFDerivAt_const (𝕜 := ℝ) u z.2).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))
    have hc := HasFDerivAt.comp z.2 hΦf hg
    have hfd : fderiv ℝ (fun v : Pos => φ u (z.1, v)) z.2 F = fderiv ℝ Φ (u, z) (0, (0, F)) := by
      have h := congrArg (fun L => L F) hc.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
        ContinuousLinearMap.id_apply] at h
      exact h
    simp only [velocityGrad, gradient, InnerProductSpace.toDual_symm_apply]
    exact hfd.symm
  rw [hsplit, map_add, hvel]
  rfl

end ChaosF
