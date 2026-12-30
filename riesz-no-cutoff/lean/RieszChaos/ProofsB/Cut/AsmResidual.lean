module

public import RieszChaos.ProofsB.Cut.AsmSmooth
public import RieszChaos.ProofsB.Cut.CutMicroEnd

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped BigOperators

theorem cut_asm_raw_zero (D : CutTrial) (n : ℕ) {N : ℕ} (s : ℝ)
    (hs : s ∈ profileTimeInterval D.T) (i j : Fin N) (Z : Config N) :
    cut_raw D n N s i j 0 Z = cut_Q D N s (Z i) (Z j) := by
  unfold cut_raw cutPredictedSymbol
  dsimp only
  rw [predictedPath_zero D.flow.characteristic hs D.χ D.row n N i j i Z,
    predictedPath_zero D.flow.characteristic hs D.χ D.row n N i j j Z,
    add_zero, flowClamp_eq_of_mem hs]
  rfl

/-- The endpoint in the tapered transport identity is exactly the frozen
shell-source pair statistic with its original normalization. -/
theorem cut_asm_zero_pair (D : CutTrial) (n : ℕ) {N : ℕ} (s : ℝ)
    (hs : s ∈ profileTimeInterval D.T) (Z : Config N) :
    (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), cut_raw D n N s i j 0 Z) =
      pairKernelAverage (cut_Q D N s) Z := by
  classical
  simp_rw [cut_asm_raw_zero D n s hs]
  unfold pairKernelAverage
  simp_rw [Finset.sum_filter]

set_option maxHeartbeats 450000 in
/-- The exact shell residual has first norm bounded by the averaged
prediction and the integrated transport-minus-offset error. -/
theorem cut_asm_residual_l1 (D : CutTrial) (n : ℕ) {N : ℕ} (s : ℝ)
    (hs : s ∈ profileTimeInterval D.T) (J : Config N → ℝ)
    (hJ : Integrable J (productLaw (D.F N) s N)) :
    let L := cutL D.χ D.row (cut_raw D n N)
    let A := cutA D.row L s
    Integrable A (productLaw (D.F N) s N) →
    (∀ᵐ Z ∂productLaw (D.F N) s N,
      particleTransportDerivative D.T (D.S N) (cut_primitive D n N) s Z =
        -((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          cut_raw D n N s i j 0 Z) + A Z + J Z) →
    midResidualL1 D.T (D.F N) (D.S N) (cut_primitive D n N) (cut_Q D N) s ≤
      configL1Norm (D.F N) s A + configL1Norm (D.F N) s J := by
  intro L A hA hder
  let μ := productLaw (D.F N) s N
  have hEq : (fun Z => particleTransportDerivative D.T (D.S N) (cut_primitive D n N) s Z +
      pairKernelAverage (cut_Q D N s) Z) =ᵐ[μ] fun Z => A Z + J Z := by
    filter_upwards [hder] with Z hZ
    rw [hZ, cut_asm_zero_pair D n s hs]
    ring
  unfold midResidualL1 configL1Norm
  calc
    _ = ∫ Z, |A Z + J Z| ∂μ := integral_congr_ae (hEq.mono fun Z h => congrArg abs h)
    _ ≤ ∫ Z, (|A Z| + |J Z|) ∂μ :=
      integral_mono (hA.add hJ).abs (hA.abs.add hJ.abs) (fun _ => abs_add_le ..)
    _ = _ := by
      rw [integral_add hA.abs hJ.abs]

end RieszChaos.ProofsB
