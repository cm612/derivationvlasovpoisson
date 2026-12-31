module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationAssembly
public import RieszChaos.ProofsB.TwoLaw.S11MigrateM7M7VariationCore

/-! Version for two laws of
`RieszChaos.ProofsB.S11Migrate.M7.M7VariationAssembly`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

lemma m7_clamped_zero_hasDerivAt_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (z : Phase) :
    HasDerivAt (fun r : ℝ => Φ r 0 z) (vlasovField α f 0 z) 0 := by
  have hmem0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hfield : flowClampedRieszField α T f 0 = rieszField α f 0 := by
    funext x
    unfold flowClampedRieszField
    rw [flowClamp_eq_of_mem hmem0]
  have hder := hclamped.deriv 0 z 0
  have hself := hclamped.self 0 z
  rw [hself] at hder
  have hval : CoulombCutoff.vlasovField (flowClampedRieszField α T f) 0 z =
      vlasovField α f 0 z := by
    simp [CoulombCutoff.vlasovField, RieszChaos.vlasovField, hfield,
      velocity, position]
  rwa [hval] at hder

theorem m7_variationInputJK_of_clamped_steps_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ}
    (hbase : GPath α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hn : 1 ≤ n) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    {N : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {i j : Fin N} (Z : Config N) (hN : 2 ≤ N) (hij : i ≠ j)
    (hbg : M7BackgroundSteps c K α T f χ row flow n s N i j Z)
    (htau : M7TestedSteps c K α T f χ row flow n s N i j Z) :
    Nonempty (M7VariationInputJK c K α T f χ row flow n s N i j Z
      (m7InitC_gen hbase) (m7InitC_gen hbase)) := by
  have hN1 : 1 ≤ N := by omega
  have hC0 : 0 ≤ m7InitC_gen hbase := m7InitC_nonneg_gen hbase
  refine ⟨m7_variationInputJK_of_steps (hrow := hrow) hN hn hK hc hC0 hC0
    ?_ ?_ hbg htau⟩
  · 
    intro k _hk u hu
    exact m7_backgroundVariationTs_zero_le_gen (χ := χ) (row := row)
      (n := n) (s := s) (N := N)
      (i := i) (j := j) (k := k) (Z := Z) (u := u)
      hbase hrow hN hs hu.1 hu.2
      (fun hs0 => by
        subst hs0
        exact m7_clamped_zero_hasDerivAt_gen hbase hclamped (Z k))
  · 
    intro u hu
    exact m7_testedVariationTs_zero_le_gen (χ := χ) (row := row)
      (n := n) (s := s) (N := N)
      (i := i) (j := j) (start := i) (Z := Z) (u := u)
      hbase hrow hN hs hu.1 hu.2
      (fun hs0 => by
        subst hs0
        exact m7_clamped_zero_hasDerivAt_gen hbase hclamped (Z i))

end RieszChaos.ProofsB.S11Migrate.M7
