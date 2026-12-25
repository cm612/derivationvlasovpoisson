module
public import RieszChaos.ProofsB.InfoData.VariantDatumClamp

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

theorem w1_variant_finite_congr {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ}
    {x y : VariantDatumRaw} (hx : IsFiniteVariantDatum M T α ρ χ x)
    (hi : variantDatumInitial y=variantDatumInitial x)
    (he : ∀ N≥2,∀ t∈fixedTimeInterval T,variantDatumProfile y N t=variantDatumProfile x N t)
    (hflows : ∀ N≥2,IsVariantRieszParticleFlow (α N) (ρ N) χ (variantDatumFlows y N)) :
    IsFiniteVariantDatum M T α ρ χ y := by
  have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  have hcore : IsVariantDatumCore T α ρ χ y := by
    refine ⟨hx.hT,fun N hN=>(by rw [he N hN 0 h0,hi,hx.initial_eq N hN]),?_,?_,?_,?_,?_,hflows⟩
    · intro N hN t ht z
      rw [he N hN t ht]
      exact hx.positive N hN t ht z
    · intro N hN
      let f := variantDatumProfile x N
      let g := variantDatumProfile y N
      have hEq : EqOn (fun p : ℝ×Phase=>f p.1 p.2) (fun p : ℝ×Phase=>g p.1 p.2) (fixedTimeInterval T ×ˢ (univ:Set Phase)) :=
        fun p hp=>congrFun (he N hN p.1 hp.1).symm p.2
      have H := hx.classical N hN
      refine ⟨H.contDiffOn.congr (fun p hp=>(hEq hp).symm),?_,?_,?_,?_⟩
      · intro t ht; rw [he N hN t ht]; exact H.integrable t ht
      · intro t ht y; rw [he N hN t ht]; exact H.spatialDensity_integrable t ht y
      · intro t ht y; unfold spatialDensity; rw [he N hN t ht]; exact H.field_integrable t ht y
      · intro t ht z
        rw [← fderivWithin_congr hEq (congrFun (he N hN t ht).symm z)]
        have hF : variantRieszField (α N) (ρ N) χ g t (position z)=variantRieszField (α N) (ρ N) χ f t (position z) := by
          unfold variantRieszField spatialDensity
          have he' : g t=f t := he N hN t ht
          rw [he']
        rw [hF]
        exact H.equation t ht z
    · intro N hN t ht; rw [he N hN t ht]; exact hx.mass_one N hN t ht
    · intro N hN
      obtain ⟨⟨R,hR,hb⟩,⟨K,hK,hL⟩⟩ := hx.field_boundedLipschitz N hN
      have hE (t : ℝ) (ht : t∈fixedTimeInterval T) : variantRieszField (α N) (ρ N) χ (variantDatumProfile y N) t =
          variantRieszField (α N) (ρ N) χ (variantDatumProfile x N) t := by
        funext z; unfold variantRieszField spatialDensity; rw [he N hN t ht]
      exact ⟨⟨R,hR,fun t ht z=>hE t ht ▸ hb t ht z⟩,⟨K,hK,fun t ht z w=>hE t ht ▸ hL t ht z w⟩⟩
    · intro N hN
      obtain ⟨⟨R,hR,hb⟩,⟨K,hK,hL⟩⟩ := hx.score_boundedLipschitz N hN
      have hS (t : ℝ) (ht : t∈fixedTimeInterval T) :
        velocityScore (variantDatumProfile y N) t=velocityScore (variantDatumProfile x N) t := by
        funext z; unfold velocityScore; rw [he N hN t ht]
      exact ⟨⟨R,hR,fun t ht z=>hS t ht ▸ hb t ht z⟩,⟨K,hK,fun t ht z w=>hS t ht ▸ hL t ht z w⟩⟩
  refine ⟨hcore,(hi ▸ hx.contDiff_initial),?_,?_⟩
  · intro N hN t ht; rw [he N hN t ht]; exact hx.contDiff_time N hN t ht
  · intro j hj k
    obtain ⟨C,hC,H⟩ := hx.rapid_decay j hj k
    exact ⟨C,hC,fun N hN t ht z=>he N hN t ht ▸ H N hN t ht z⟩


end RieszChaos.ProofsB
