module
public import RieszChaos.ProofsB.SignCore.SgePathCoordinates
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepBasic

@[expose] public section
open Set

namespace RieszChaos.ProofsB

theorem sge_background_coordinates_eq {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) {s u : ℝ} (hs : s ∈ Icc 0 T) (hT : 0 ≤ T) (hu : u ∈ Icc 0 (signH row N))
    {n t : ℕ} {i j p : Fin N} (hp : p ∈ predictionIndexSet i j) :
    sgePathCoordinates row (backgroundPath α χ row Φ n s N i j (t+1) p) u =
      sgeCoordinateUpdate α χ row (sgeBackgroundStep n t) p ((predictionIndexSet i j).erase p)
        (backgroundPath α χ row Φ n s N i j t p) (backgroundPath α χ row Φ n s N i j t) u := by
  funext x
  refine sge_background_coordinates_succ x hN hu.1 hp ?_
  intro q hq Z
  have hbg := continuousOn_backgroundPath_all hΦ hχ hrow hN hs hT n i j Z
  exact ((continuousOn_predictionQ_comp hχ ((hbg t p).sub (hbg t q))).const_smul
    ((N : ℝ)⁻¹)).mono (Icc_subset_Icc_right hu.2)

theorem sge_tested_coordinates_eq {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) {s u : ℝ} (hs : s ∈ Icc 0 T) (hT : 0 ≤ T) (hu : u ∈ Icc 0 (signH row N))
    {n t : ℕ} {i j p : Fin N} :
    sgePathCoordinates row (testedPath α χ row Φ n s N i j p (t+1)) u =
      sgeCoordinateUpdate α χ row .tested p (predictionIndexSet i j)
        (testedPath α χ row Φ n s N i j p t) (backgroundPath α χ row Φ n s N i j n) u := by
  funext x
  refine sge_tested_coordinates_succ x hN hu.1 ?_
  intro q hq Z
  have hbg := continuousOn_backgroundPath_all hΦ hχ hrow hN hs hT n i j Z
  have ht := continuousOn_testedPath_all hΦ hχ hrow hN hs hT n i j p Z
  exact ((continuousOn_predictionQ_comp hχ ((ht t).sub (hbg n q))).const_smul
    ((N : ℝ)⁻¹)).mono (Icc_subset_Icc_right hu.2)

#print axioms sge_background_coordinates_eq
#print axioms sge_tested_coordinates_eq

end RieszChaos.ProofsB
