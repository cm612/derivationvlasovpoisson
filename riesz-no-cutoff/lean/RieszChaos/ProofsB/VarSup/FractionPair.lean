module

public import RieszChaos.ProofsB.VarSup.FractionSplit

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- The retained configuration and a measurable observation of the discarded
configuration have the product of their respective laws. -/
theorem varSup_fraction_pair {N k : ℕ} (hk : k ≤ N) (μ : Measure Phase)
    [IsProbabilityMeasure μ] {E : Type*} [MeasurableSpace E]
    (v : Config (N - k) → E) (hv : Measurable v) :
    (productMeasure μ N).map (fun z =>
      ((fun i => z (Fin.castLE hk i)), v ((configSplitEquiv hk z).2))) =
      (productMeasure μ k).prod ((productMeasure μ (N - k)).map v) := by
  let _ : SFinite (productMeasure μ (N - k)) := by
    change SFinite (Measure.pi (fun _ : Fin (N - k) => μ))
    infer_instance
  have hmap : Measurable (Prod.map (id : Config k → Config k) v) :=
    measurable_id.prodMap hv
  have hfun : (fun z : Config N =>
      ((fun i => z (Fin.castLE hk i)), v ((configSplitEquiv hk z).2))) =
      Prod.map id v ∘ configSplitEquiv hk := by
    funext z
    exact Prod.ext (configSplitEquiv_fst hk z).symm rfl
  rw [hfun, ← Measure.map_map hmap (configSplitEquiv hk).measurable,
    (varSup_fraction_split hk μ).map_eq, ← Measure.map_prod_map _ _ measurable_id hv,
    Measure.map_id]

/-- The same pair law holds after a measure-preserving map into the full
product configuration space. -/
theorem varSup_fraction_pair_comp {N k : ℕ} (hk : k ≤ N) (μ : Measure Phase)
    [IsProbabilityMeasure μ] {E : Type*} [MeasurableSpace E]
    (v : Config (N - k) → E) (hv : Measurable v)
    {Ω : Type*} [MeasurableSpace Ω] {G : Measure Ω} {g : Ω → Config N}
    (hg : MeasurePreserving g G (productMeasure μ N)) :
    G.map (fun ω =>
      ((fun i => g ω (Fin.castLE hk i)), v ((configSplitEquiv hk (g ω)).2))) =
      (productMeasure μ k).prod ((productMeasure μ (N - k)).map v) := by
  let p (z : Config N) := ((fun i => z (Fin.castLE hk i)), v ((configSplitEquiv hk z).2))
  have hp : Measurable p :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castLE hk i)).prodMk
      (hv.comp (configSplitEquiv hk).measurable.snd)
  change G.map (p ∘ g) = _
  rw [← Measure.map_map hp hg.measurable, hg.map_eq]
  exact varSup_fraction_pair hk μ v hv

end RieszChaos.ProofsB
