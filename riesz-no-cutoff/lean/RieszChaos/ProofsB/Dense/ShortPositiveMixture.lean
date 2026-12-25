module

public import RieszChaos.ProofsB.Dense.PositiveDistance
public import RieszChaos.ProofsB.InfoGram.MixtureCost

/-! # The original-N optional mixture preserves the positive Fisher gain -/

@[expose] public section
namespace RieszChaos.ProofsB
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- A small full-grid entrywise perturbation cannot destroy the
positive spectral part of the uncut Fisher gap. -/
theorem dense_short_positive_mixture {n : ℕ} (X Y : RieszChaos.Proofs.Mat n)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    {G : ℝ} (hG : 0≤G)
    (hYpos : G≤matrixHSSq (matrixPositivePart Y))
    (hMix : matrixHSSq (X-Y)≤G/4) :
    G/4≤matrixHSSq (matrixPositivePart X) := by
  have he : matrixHSSq (Y-X)=matrixHSSq (X-Y) := by
    unfold matrixHSSq
    simp only [Matrix.sub_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _=>by ring
  have h := RieszChaos.Proofs.dense_positive_perturbation X Y hX hY
  rw [he] at h
  have h₁ := Real.sqrt_le_sqrt hYpos
  have h₂ := Real.sqrt_le_sqrt hMix
  have hsqrt : Real.sqrt (G/4)=Real.sqrt G/2 := by
    rw [Real.sqrt_div hG]
    norm_num
  rw [hsqrt] at h₂
  have hnon := Real.sqrt_nonneg (matrixHSSq (matrixPositivePart X))
  have hs : Real.sqrt G/2≤Real.sqrt (matrixHSSq (matrixPositivePart X)) := by linarith
  have H := pow_le_pow_left₀ (by positivity [Real.sqrt_nonneg G] :
    0≤Real.sqrt G/2) hs 2
  rw [div_pow,Real.sq_sqrt hG,Real.sq_sqrt (matrixHSSq_nonneg _)] at H
  norm_num at H
  exact H

end RieszChaos.ProofsB
