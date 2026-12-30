module

public import RieszChaos.ProofsB.VarSup.Integrate
public import RieszChaos.Infra.CentredL2

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory
open scoped InnerProduct InnerProductSpace Topology

/-- Operator-norm convergence of full propagators passes to their centered covariances. -/
theorem varSup_shift_restrict {μ : Measure Phase} [IsFiniteMeasure μ]
    (U : ℕ → VarSupOp μ) (V : VarSupOp μ)
    (A : ℕ → centredL2 μ →L[ℝ] centredL2 μ) (C : centredL2 μ →L[ℝ] centredL2 μ)
    (hU : Tendsto U atTop (𝓝 V))
    (hA : ∀ n (x : centredL2 μ), (A n x : Lp ℝ 2 μ) = (U n * (U n)†) x)
    (hC : ∀ x : centredL2 μ, (C x : Lp ℝ 2 μ) = (V * V†) x) :
    Tendsto A atTop (𝓝 C) := by
  have hAdj : Tendsto (fun n => (U n)†) atTop (𝓝 (V†)) :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp hU
  have hfull : Tendsto (fun n => U n * (U n)†) atTop (𝓝 (V * V†)) := hU.mul hAdj
  have hnorm (n : ℕ) : ‖A n - C‖ ≤ ‖U n * (U n)† - V * V†‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖(A n x : Lp ℝ 2 μ) - (C x : Lp ℝ 2 μ)‖ ≤
      ‖U n * (U n)† - V * V†‖ * ‖(x : Lp ℝ 2 μ)‖
    rw [hA, hC]
    exact ContinuousLinearMap.le_opNorm (U n * (U n)† - V * V†) (x : Lp ℝ 2 μ)
  apply (tendsto_iff_norm_sub_tendsto_zero (f := A) (b := C)).mpr
  exact squeeze_zero (fun n => norm_nonneg (A n - C)) hnorm ((tendsto_iff_norm_sub_tendsto_zero (f := fun n => U n * (U n)†) (b := V * V†)).mp hfull)

/-- When the full covariance fixes constants, the centered covariance can be
identity only when the full covariance is identity. -/
theorem varSup_shift_restrict_ne_one {μ : Measure Phase} [IsProbabilityMeasure μ]
    (V : VarSupOp μ) (C : centredL2 μ →L[ℝ] centredL2 μ)
    (hC : ∀ x : centredL2 μ, (C x : Lp ℝ 2 μ) = (V * V†) x)
    (hconst : (V * V†) (Lp.const 2 μ (1 : ℝ)) = Lp.const 2 μ (1 : ℝ)) (hV : V * V† ≠ 1) :
    C ≠ 1 := by
  intro h
  apply hV
  apply ContinuousLinearMap.ext
  intro x
  change (V * V†) x = x
  let one : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have hmean : integralCLM₂ μ one = 1 := by
    rw [integralCLM₂_apply]
    exact (integral_congr_ae (Lp.coeFn_const (p := 2) (μ := μ) (c := (1 : ℝ)))).trans
      (by
        change (∫ _ : Phase, (1 : ℝ) ∂μ) = 1
        rw [integral_const, probReal_univ, one_smul])
  have hcenter : x - integralCLM₂ μ x • one ∈ centredL2 μ := by
    change integralCLM₂ μ (x - integralCLM₂ μ x • one) = 0
    rw [map_sub, map_smul, hmean, smul_eq_mul, mul_one, sub_self]
  let y : centredL2 μ := ⟨x - integralCLM₂ μ x • one, hcenter⟩
  have hy : (V * V†) (y : Lp ℝ 2 μ) = (y : Lp ℝ 2 μ) := by
    rw [← hC y, h]
    rfl
  have hx : (y : Lp ℝ 2 μ) + integralCLM₂ μ x • one = x :=
    sub_add_cancel _ _
  calc
    (V * V†) x = (V * V†) ((y : Lp ℝ 2 μ) + integralCLM₂ μ x • one) :=
      congrArg (V * V†) hx.symm
    _ = (y : Lp ℝ 2 μ) + integralCLM₂ μ x • one := by
      rw [map_add, map_smul, hy, hconst]
    _ = x := hx

end RieszChaos.ProofsB
