module

public import RieszChaos.ProofsB.Lead.SfnC
public import RieszChaos.ProofsB.ECM1SoftOps
public import RieszChaos.ProofsB.ECM1UniformOpNorm
public import RieszChaos.ProofsB.ECM1KernelBounds
public import RieszChaos.ProofsB.InfoGram.ShortS4Endpoint
public import RieszChaos.ProofsB.Schatten4Bridge
public import RieszChaos.ProofsB.PhysCompGlue

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Uniform pointwise bound of the regularised physical kernel. -/
theorem sfn_regLin_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ B CE : ℝ, 0 ≤ B ∧ 0 ≤ CE ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0,
      ∀ w p : Phase,
        |regularisedLinearisedKernel 2 χ R f t w p| ≤
          (B * (1 + CE)) * (‖w.1 - p.1‖ ^ (-(2 : ℝ)) + 1) := by
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨CE, hCE0, hCE⟩ := ecm1_regField_bound hf hT0 hχ
  refine ⟨B, CE, hB0, hCE0, fun R hR t ht w p => ?_⟩
  have hinner := abs_real_inner_le_norm (velocityScore f t w)
    (regularisedForceKernel 2 χ R f t w p)
  have hforce : ‖regularisedForceKernel 2 χ R f t w p‖ ≤
      (‖w.1 - p.1‖ ^ (-(2 : ℝ)) + 1) + CE := by
    unfold regularisedForceKernel
    have h1 : ‖regularisedKernel 2 χ R (position w - position p)‖ ≤
        ‖w.1 - p.1‖ ^ (-(2 : ℝ)) + 1 :=
      (ecm1_regKernel_le_riesz hχ R _).trans
        (norm_rieszKernel_le_inv_sq_add_one (by norm_num) le_rfl _)
    calc ‖regularisedKernel 2 χ R (position w - position p) -
          regularisedRieszField 2 χ R f t (position w)‖
        ≤ ‖regularisedKernel 2 χ R (position w - position p)‖ +
            ‖regularisedRieszField 2 χ R f t (position w)‖ := norm_sub_le _ _
      _ ≤ (‖w.1 - p.1‖ ^ (-(2 : ℝ)) + 1) + CE :=
          add_le_add h1 (hCE R t ht _)
  have hpow := Real.rpow_nonneg (norm_nonneg (w.1 - p.1)) (-(2 : ℝ))
  have hB' := hB t ht w
  calc |regularisedLinearisedKernel 2 χ R f t w p|
      = |⟪velocityScore f t w, regularisedForceKernel 2 χ R f t w p⟫_ℝ| := rfl
    _ ≤ ‖velocityScore f t w‖ * ‖regularisedForceKernel 2 χ R f t w p‖ := hinner
    _ ≤ B * ((‖w.1 - p.1‖ ^ (-(2 : ℝ)) + 1) + CE) :=
        mul_le_mul hB' hforce (norm_nonneg _) hB0
    _ ≤ (B * (1 + CE)) * (‖w.1 - p.1‖ ^ (-(2 : ℝ)) + 1) := by
        nlinarith [mul_nonneg (mul_nonneg hB0 hCE0) hpow]

/-- Uniform density cap for the soft profile. -/
theorem sfn_density_cap {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ t ∈ softTimeInterval T0, ∀ x : Pos, |spatialDensity f t x| ≤ F := by
  obtain ⟨C, hC0, hC⟩ := soft_spatialDensity_bound hf.regularity
  refine ⟨C, hC0, fun t ht x => ?_⟩
  refine (hC t ht x).trans ?_
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  have h2 : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  nlinarith

end RieszChaos.ProofsB
