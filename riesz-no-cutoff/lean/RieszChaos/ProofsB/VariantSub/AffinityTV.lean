module

public import RieszChaos.ProofsB.VariantSub.LawDensity
public import RieszChaos.Information.ShortDenseDefs

/-! # Hellinger separation implies variation separation for the variant laws -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Filter
open scoped ENNReal Topology

theorem variant_one_sub_affinity_le_tv {M N : ℕ} {T t : ℝ} {a r : ℕ → ℝ}
    {χ : ℝ → ℝ} {x : VariantDatumRaw} (hx : IsFiniteVariantDatum M T a r χ x)
    (hN : 2 ≤ N) (ht : t ∈ fixedTimeInterval T) (choice : FixedQChoice) :
    1 - variantDatumAffinity x N choice t ≤ variantDatumTV x N choice t := by
  let f := variantDatumProfile x N
  let S := variantDatumFlows x N
  let q : Config N → ℝ := productDensity (fixedQ choice f N t)
  have he : f 0 = variantDatumInitial x := hx.initial_eq N hN
  have hft : Measurable (f t) := (hx.contDiff_time N hN t ht).continuous.measurable
  have hft₀ (z : Phase) : 0 ≤ f t z := (hx.positive N hN t ht z).le
  obtain ⟨d, hd, hd₀, hF⟩ := variant_particle_density (hx.flows N hN)
    hx.contDiff_initial.continuous.measurable hx.initial_nonneg t
  have hq : Measurable q := measurable_productDensity (measurable_fixedQ choice hft)
  have hq₀ (Z : Config N) : 0 ≤ q Z :=
    Finset.prod_nonneg fun i _ => fixedQ_nonneg choice hft₀ (Z i)
  have hQ := fixedReferenceLaw_eq_withDensity_productDensity choice f N t hft hft₀
  haveI : SigmaFinite (volume : Measure (Config N)) := sigmaFinite_volume_config N
  have H := one_sub_rnAffinityReal_le_tvDistPaper_withDensity
    (lam := (volume : Measure (Config N))) hd hq hd₀ hq₀
    (by rw [← hF]; exact hx.particleLaw_isProbability N t)
    (by rw [← hQ]; exact hx.referenceLaw_isProbability choice hN ht)
  change 1 - rnAffinityReal volume (particleLaw S (f 0) t) (fixedReferenceLaw choice f N t) ≤
    tvDistPaper (particleLaw S (variantDatumInitial x) t) (fixedReferenceLaw choice f N t)
  rw [he, hF, hQ]
  exact H

theorem variant_tv_tendsto_of_affinity {M : ℕ} {T : ℝ} {a r : ℕ → ℝ}
    {χ : ℝ → ℝ} {x : VariantDatumRaw} (hx : IsFiniteVariantDatum M T a r χ x)
    (s : ℕ → ℕ) (hs : ∀ j, 2 ≤ s j) (choice : FixedQChoice)
    (h : Tendsto (fun j => variantDatumAffinity x (s j) choice T) atTop (𝓝 0)) :
    Tendsto (fun j => variantDatumTV x (s j) choice T) atTop (𝓝 1) := by
  have hT : T ∈ fixedTimeInterval T := ⟨hx.hT.le, le_rfl⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun j => 1 - variantDatumAffinity x (s j) choice T) (h := fun _ => 1)
  · simpa using tendsto_const_nhds.sub h
  · exact tendsto_const_nhds
  · exact Eventually.of_forall fun j => variant_one_sub_affinity_le_tv hx (hs j) hT choice
  · exact Eventually.of_forall fun j => variantDatumTV_le_one hx.toIsVariantDatumCore (hs j) choice

end RieszChaos
