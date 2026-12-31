module

public import RieszChaos.ProofsB.S3.MixGoodBasic

/-!
# Field Lipschitz bound for a flat profile with a Vlasov frame
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

lemma mix_s2_field_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ profileTimeInterval T, ∀ x y : Pos,
      ‖rieszField α f t x - rieszField α f t y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := (mix_field_boundedLipschitz hα hflat hframe).lipschitz
  refine ⟨L, hL0, fun t ht x y => ?_⟩
  have h := hL t ht (x, (0 : Pos)) (y, (0 : Pos))
  have hdist : phaseDist ((x, (0 : Pos)) : Phase) (y, (0 : Pos)) = ‖x - y‖ := by
    unfold phaseDist phaseNorm phaseNormSq
    simp
  simpa [UniformBoundedLipschitzField, position, hdist] using h

end RieszChaos.ProofsB
