module

public import RieszChaos.Infra.Isonormal
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The observed direction in the two-copy Hilbert space. -/
noncomputable def varSupObserved (p : ℝ) (x : H) : WithLp 2 (H × H) :=
  WithLp.toLp 2 (Real.sqrt p • x, Real.sqrt (1 - p) • x)

/-- The residual direction orthogonal to the observed direction. -/
noncomputable def varSupResidual (p : ℝ) (x : H) : WithLp 2 (H × H) :=
  WithLp.toLp 2 (Real.sqrt (1 - p) • x, -(Real.sqrt p) • x)

theorem varSup_observed_inner {p : ℝ} (hp : p ∈ Icc 0 1) (x y : H) :
    ⟪varSupObserved p x, varSupObserved p y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [varSupObserved, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    real_inner_smul_left, real_inner_smul_right]
  calc
    _ = ((Real.sqrt p)^2 + (Real.sqrt (1 - p))^2) * ⟪x, y⟫_ℝ := by ring
    _ = _ := by rw [Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]; ring

theorem varSup_residual_inner {p : ℝ} (hp : p ∈ Icc 0 1) (x y : H) :
    ⟪varSupResidual p x, varSupResidual p y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [varSupResidual, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    real_inner_smul_left, real_inner_smul_right]
  calc
    _ = ((Real.sqrt p)^2 + (Real.sqrt (1 - p))^2) * ⟪x, y⟫_ℝ := by ring
    _ = _ := by rw [Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]; ring

theorem varSup_rotation_orthogonal {p : ℝ} (_hp : p ∈ Icc 0 1) (x y : H) :
    ⟪varSupObserved p x, varSupResidual p y⟫_ℝ = 0 := by
  simp only [varSupObserved, varSupResidual, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem varSup_rotation_sum {p : ℝ} (hp : p ∈ Icc 0 1) (x : H) :
    Real.sqrt p • varSupObserved p x + Real.sqrt (1 - p) • varSupResidual p x =
      WithLp.toLp 2 (x, 0) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change Real.sqrt p • (Real.sqrt p • x) + Real.sqrt (1 - p) • (Real.sqrt (1 - p) • x) = x
    rw [smul_smul, smul_smul, ← add_smul, ← sq, ← sq, Real.sq_sqrt hp.1,
      Real.sq_sqrt (sub_nonneg.mpr hp.2)]
    rw [show p + (1 - p) = 1 by ring, one_smul]
  · change Real.sqrt p • (Real.sqrt (1 - p) • x) +
      Real.sqrt (1 - p) • (-(Real.sqrt p) • x) = 0
    rw [smul_smul, smul_smul, ← add_smul]
    rw [show Real.sqrt p * Real.sqrt (1 - p) + Real.sqrt (1 - p) * -(Real.sqrt p) = 0 by ring,
      zero_smul]

/-- Restriction of an isonormal process to either rotated copy yields an
isonormal process on the original Hilbert space. -/
theorem varSup_rotation_iso {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : WithLp 2 (H × H) → Ω → ℝ}
    (hW : IsonormalProcess μ W) {p : ℝ} (hp : p ∈ Icc 0 1) :
    IsonormalProcess μ (fun x => W (varSupObserved p x)) ∧
      IsonormalProcess μ (fun x => W (varSupResidual p x)) := by
  have hprecomp (Q : H → WithLp 2 (H × H)) (hQ : ∀ x y, ⟪Q x, Q y⟫_ℝ = ⟪x, y⟫_ℝ) :
      IsonormalProcess μ (fun x => W (Q x)) := by
    refine ⟨fun x => hW.measurable_coord (Q x), ?_⟩
    intro n a
    rw [hW.joint_law (fun i => Q (a i))]
    congr 1
    ext i j
    exact hQ (a i) (a j)
  exact ⟨hprecomp _ (varSup_observed_inner hp), hprecomp _ (varSup_residual_inner hp)⟩

end RieszChaos.ProofsB
