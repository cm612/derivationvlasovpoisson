module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.Bounds01
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS7S7Bounds

/-! Version for two laws of
`RieszChaos.ProofsB.M7RowFibre.S11.Weighted.Bounds01`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

lemma m7rf_measure_fiberGood_fiberRelGood_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : GPack α T f lawN lawD) {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) (u : ℝ) (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z)
    {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec : ∀ z : Phase, lawD s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ))
    {r : ℝ} (hr : 0 ≤ r) :
    oneParticleMeasure (lawD s)
      ({z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z} ∩
        {z : Phase | m7rf_fiberRelGood α χ row flow n s N i j u Z z ≤ r}) ≤
      ENNReal.ofReal ((20 * Cdec * dirichletI2) * r ^ 3) := by
  rw [m7rf_fiberGood_inter_fiberRelGood_le]
  exact m7rf_oneParticleMeasure_fiber_r3_le_gen hf hN hs u Z hS5 hr hCdec0 hCdec

end RieszChaos.ProofsB.S11
