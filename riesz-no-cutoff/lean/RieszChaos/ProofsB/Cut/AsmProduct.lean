module

public import RieszChaos.ProofsB.Cut.AsmOffsets
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace RieszChaos.ProofsB

set_option maxHeartbeats 400000 in
/-- The transport-minus-offset product rule for the switched prediction.
The two configuration directions are the reference field and its Newton
discrepancy. The offset derivative of the gate has positive sign here. -/
theorem cut_asm_product_residual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : X → ℝ} {η : ℝ → ℝ} {L : (ℝ × X) → ℝ → ℝ}
    {s u : ℝ} {Z : X} (V Δ : X)
    {C' : X →L[ℝ] ℝ} {η' : ℝ} {L' : (ℝ × X) →L[ℝ] ℝ} {v : ℝ}
    (hC : HasFDerivAt C C' Z) (hη : HasDerivAt η η' u)
    (hL₁ : HasFDerivAt (fun p => L p u) L' (s,Z))
    (hL₂ : HasDerivAt (fun w => L (s,Z) w) v u) :
    let P (p : ℝ × X) (w : ℝ) := (1 - η w * C p.2) * L p w
    HasDerivAt (fun w => P (s,Z) w)
      ((1 - η u * C Z) * v - η' * C Z * L (s,Z) u) u ∧
    fderiv ℝ (fun p => P p u) (s,Z) ((1 : ℝ), V + Δ) -
      deriv (fun w => P (s,Z) w) u =
    (1 - η u * C Z) * (L' ((1 : ℝ), V + Δ) - v) -
      η u * L (s,Z) u * C' V - η u * L (s,Z) u * C' Δ +
      η' * C Z * L (s,Z) u := by
  intro P
  have hsnd : HasFDerivAt (fun p : ℝ × X => p.2)
      (ContinuousLinearMap.snd ℝ ℝ X) (s, Z) := (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt
  have hCZ := HasFDerivAt.comp (s,Z) hC hsnd
  have hG := (hCZ.const_mul (η u)).const_sub 1
  have hPL := hG.mul hL₁
  have hD := ((hη.mul_const (C Z)).const_sub 1).mul hL₂
  have hPu : HasDerivAt (fun w => P (s,Z) w)
      ((1 - η u * C Z) * v - η' * C Z * L (s,Z) u) u := by
    convert hD using 1
    ring
  refine ⟨hPu, ?_⟩
  change fderiv ℝ (fun p => (1 - η u * C p.2) * L p u) (s,Z) ((1 : ℝ), V + Δ) -
    deriv (fun w => P (s,Z) w) u = _
  change HasFDerivAt (fun p => (1 - η u * C p.2) * L p u) _ (s,Z) at hPL
  rw [hPL.fderiv, hPu.deriv]
  change (1 - η u * C Z) * L' ((1 : ℝ), V + Δ) + L (s,Z) u * (-(η u * C' (V + Δ))) -
    ((1 - η u * C Z) * v - η' * C Z * L (s,Z) u) = _
  rw [map_add]
  ring

end RieszChaos.ProofsB
