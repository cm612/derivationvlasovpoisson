module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S3.GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.S3.GoodMeasure`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

lemma productLaw_eq_pi_gen {lawN : ℕ → ℝ → Phase → ℝ} (s : ℝ) (N : ℕ) :
    productLaw (lawN N) s N = Measure.pi (fun _ : Fin N => vlasovMeasure (lawN N) s) := rfl

lemma measurePreserving_flow_ts_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ)
    (hT : 0 < T) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) :
    MeasurePreserving (fun z => Φ t s z) (vlasovMeasure lawD s) (vlasovMeasure lawD t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hcomp : MeasurePreserving (fun z => Φ t 0 (Φ 0 s z))
      (vlasovMeasure lawD s) (vlasovMeasure lawD t) :=
    ((hbase.lawD_pushes Φ hframe.characteristics t ht).1).comp
      ((hbase.lawD_pushes Φ hframe.characteristics s hs).2)
  have hcont : Continuous (fun z : Phase => Φ t s z) := by
    have h1 : Continuous (fun z => Φ 0 s z) :=
      continuous_flow_fixed_right hframe.characteristics hs
    have h2 : Continuous (fun z => Φ t 0 z) :=
      continuous_flow_fixed_left hframe.characteristics ht
    have heq : (fun z : Phase => Φ t 0 (Φ 0 s z)) = fun z => Φ t s z := by
      funext z
      exact hframe.characteristics.composition t ht 0 h0 s hs z
    rw [← heq]
    exact h2.comp h1
  refine hcomp.congr hcont.measurable ?_
  filter_upwards with z
  exact hframe.characteristics.composition t ht 0 h0 s hs z

lemma integral_comp_flow_ts_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ)
    (hT : 0 < T) {s t : ℝ} (hs : s ∈ profileTimeInterval T)
    (ht : t ∈ profileTimeInterval T) {g : Phase → E}
    (hg : AEStronglyMeasurable g (vlasovMeasure lawD t)) :
    ∫ z, g (Φ t s z) ∂(vlasovMeasure lawD s) = ∫ y, g y ∂(vlasovMeasure lawD t) := by
  have hmp := measurePreserving_flow_ts_gen hbase hframe hT hs ht
  rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm

end RieszChaos
