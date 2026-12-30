module

public import RieszChaos.ProofsB.Dense.CutoffCompression
public import RieszChaos.Proofs.TbGram2

/-! # Orthonormal raw bump grid for the omitted-core projection -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable def denseRawBumpLp (μ : Measure Phase) [IsFiniteMeasure μ]
    (m : ℕ) (c : Phase) : Lp ℝ 2 μ :=
  smoothBoundedLp μ (bumpAt m c) (bumpAt_isSmoothBounded m c)

noncomputable def denseUnitBumpLp (μ : Measure Phase) [IsFiniteMeasure μ]
    (m : ℕ) (c : Phase) : Lp ℝ 2 μ :=
  (Real.sqrt (tbDen μ m c))⁻¹ • denseRawBumpLp μ m c

/-- Normalize the exact uncentered lattice bumps, whose supports are
disjoint in the initial probability space. -/
theorem dense_raw_grid_orthonormal (μ : Measure Phase) [IsFiniteMeasure μ]
    {m : ℕ} (hm : 0 < m) (R : ℝ)
    (hpos : ∀ a ∈ tbCentres R m, 0 < tbDen μ m a) :
    Orthonormal ℝ (fun i => denseUnitBumpLp μ m (tbCen R m i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp only [denseUnitBumpLp, real_inner_smul_left, real_inner_smul_right,
    denseRawBumpLp, smoothBoundedLp_inner, measuredIntegralInner]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    have H : 0 < tbDen μ m (tbCen R m i) := hpos _ (tbCen_mem R m i)
    have ht : 0 < Real.sqrt (tbDen μ m (tbCen R m i)) := Real.sqrt_pos.mpr H
    have he : (∫ z, bumpAt m (tbCen R m i) z * bumpAt m (tbCen R m i) z ∂μ) =
        (Real.sqrt (tbDen μ m (tbCen R m i)))^2 := by
      rw [Real.sq_sqrt H.le,tbDen]
      simp only [pow_two]
    rw [he]
    field_simp
  · rw [if_neg h]
    have hs := tb_bump_support_disjoint hm
      (tb_centres_sep hm (tbCen_mem R m i) (tbCen_mem R m j)
        (fun H=>h (tbCen_injective R m H)))
    have he : (∫ z, bumpAt m (tbCen R m i) z * bumpAt m (tbCen R m j) z ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun z=>by
        by_contra H
        obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp H
        exact Set.disjoint_left.mp hs h₁ h₂
    rw [he,mul_zero,mul_zero]

end RieszChaos.ProofsB
