module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.Local.S5LocalGoodChain
public import RieszChaos.ProofsB.TwoLaw.RieszFlowPotential

/-! Version for two laws of
`RieszChaos.ProofsB.S5.Local.S5LocalGoodChain`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

lemma continuousOn_rieszField_independent_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : GPath α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {row : ScalesRow} {N : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hT : 0 ≤ T) (hhle : signH row N ≤ 1) (Z : Phase) :
    ContinuousOn (fun r : ℝ => rieszField α f (s + r)
      (position (independentPath Φ s r Z))) (Set.Icc (0 : ℝ) (signH row N)) := by
  have hbaseC2 := hf
  have hF : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) :=
    RieszChaos.ProofsB.rieszField_continuousOn_gen (α := α) (T := T) (f := f) hα hbaseC2
  have hpath : ContinuousOn (fun r : ℝ => independentPath Φ s r Z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_independentPath hΦ hs hT hhle Z
  have hpos : ContinuousOn (fun r : ℝ => position (independentPath Φ s r Z))
      (Set.Icc (0 : ℝ) (signH row N)) :=
    (continuous_fst : Continuous fun q : Phase => q.1).comp_continuousOn hpath
  have hmap : ContinuousOn (fun r : ℝ => (s + r, position (independentPath Φ s r Z)))
      (Set.Icc (0 : ℝ) (signH row N)) :=
    ((continuous_const.add continuous_id).continuousOn).prodMk hpos
  have hmaps : Set.MapsTo (fun r : ℝ => (s + r, position (independentPath Φ s r Z)))
      (Set.Icc (0 : ℝ) (signH row N))
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
    intro r hr
    refine ⟨?_, Set.mem_univ _⟩
    unfold profileTimeInterval
    constructor
    · linarith [hs.1, hr.1]
    · linarith [hs.2, hr.2, hhle]
  have hcomp := hF.comp hmap hmaps
  simpa [Function.comp_def] using hcomp

end RieszChaos
