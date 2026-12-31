module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxuB

/-! # The fixed symbol is good for large particle numbers -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- A fixed symbol satisfies `MxuGoodFixed`: the corrections of `SymbolInput` are good, with the
residual controlled by the error bound at the given `ε`. -/
theorem mxu_good_fixed : MxuGoodFixed := by
  intro T f hSI a ha S hS ε hε
  obtain ⟨P, hPm, hPt, ⟨C₁, hC₁, hPb⟩, hMI, hCE⟩ := hSI a ha S hS
  obtain ⟨C₂, hC₂, hev⟩ := hCE ε hε
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  refine ⟨P N, hPm N, hPt N, fun s hs Z => (hPb N s hs Z).trans (le_max_left _ _),
    fun s hs => hMI N s hs, fun s hs => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h := hN s hs
  unfold microCoulombError at h
  show configL1Norm f s (fun Z => particleTransportDerivative T (S N) (P N) s Z +
    pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) Z) ≤
      max C₁ C₂ * (N : ℝ) ^ (coulombOmega + ε)
  set R := configL1Norm f s (fun Z => particleTransportDerivative T (S N) (P N) s Z +
    pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) Z)
    with hR
  set A := configL1Norm f s (P N s) with hA
  have hA0 : 0 ≤ A := integral_nonneg fun Z => abs_nonneg _
  have hR0 : 0 ≤ R := integral_nonneg fun Z => abs_nonneg _
  have hWp : 0 ≤ (N : ℝ) ^ coulombOmega := Real.rpow_nonneg hNpos.le _
  have hWm : 0 ≤ (N : ℝ) ^ (-coulombOmega) := Real.rpow_nonneg hNpos.le _
  have hWpm : (N : ℝ) ^ coulombOmega * (N : ℝ) ^ (-coulombOmega) = 1 := by
    rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
  have hadd : (N : ℝ) ^ (coulombOmega + ε) = (N : ℝ) ^ coulombOmega * (N : ℝ) ^ ε :=
    Real.rpow_add hNpos _ _
  have hfirst : 0 ≤ (N : ℝ) ^ coulombOmega * A := mul_nonneg hWp hA0
  have hmid : (N : ℝ) ^ (-coulombOmega) * R ≤ C₂ * (N : ℝ) ^ ε := by linarith
  have hR_eq : R = (N : ℝ) ^ coulombOmega * ((N : ℝ) ^ (-coulombOmega) * R) := by
    rw [← mul_assoc, hWpm, one_mul]
  have hR_le : R ≤ (N : ℝ) ^ coulombOmega * (C₂ * (N : ℝ) ^ ε) := by
    calc R = (N : ℝ) ^ coulombOmega * ((N : ℝ) ^ (-coulombOmega) * R) := hR_eq
      _ ≤ (N : ℝ) ^ coulombOmega * (C₂ * (N : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hmid hWp
  have hpow : (N : ℝ) ^ coulombOmega * (C₂ * (N : ℝ) ^ ε) = C₂ * (N : ℝ) ^ (coulombOmega + ε) := by
    rw [hadd]
    ring
  have hpow0 : 0 ≤ (N : ℝ) ^ (coulombOmega + ε) := Real.rpow_nonneg hNpos.le _
  calc R ≤ C₂ * (N : ℝ) ^ (coulombOmega + ε) := hpow ▸ hR_le
    _ ≤ max C₁ C₂ * (N : ℝ) ^ (coulombOmega + ε) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hpow0

end RieszChaos.ProofsB.Mxw
