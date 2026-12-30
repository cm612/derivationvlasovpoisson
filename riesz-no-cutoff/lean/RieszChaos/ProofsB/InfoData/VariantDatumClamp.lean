module
public import RieszChaos.ProofsB.InfoData.VariantRestrict
public import RieszChaos.ProofsB.InfoData.VariantAffinityFamilyMeas

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff

/-- A global extension of the same finite datum, clamped only outside
the relevant observation interval. The particle flow is unchanged. -/
noncomputable def w1ClampVariantDatum (T : ℝ) (x : VariantDatumRaw) : VariantDatumRaw :=
  (variantDatumInitial x,fun N t=>variantDatumProfile x N (clampLE T t),variantDatumFlows x)

theorem w1_variant_clamp_eq {T t : ℝ} (ht : t∈fixedTimeInterval T) :
    clampLE T t=t := by unfold clampLE; rw [min_eq_right ht.2,max_eq_right (by linarith [ht.1,ht.2])]

theorem w1_variant_clamp_finite {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ}
    {x : VariantDatumRaw} (hx : IsFiniteVariantDatum M T α ρ χ x) :
    IsFiniteVariantDatum M T α ρ χ (w1ClampVariantDatum T x) := by
  have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  have he (N : ℕ) (t : ℝ) (ht : t∈fixedTimeInterval T) :
      variantDatumProfile (w1ClampVariantDatum T x) N t=variantDatumProfile x N t := by
    change variantDatumProfile x N (clampLE T t)=_
    rw [w1_variant_clamp_eq ht]
  have hcore : IsVariantDatumCore T α ρ χ (w1ClampVariantDatum T x) := by
    refine ⟨hx.hT,fun N hN=>he N 0 h0 ▸ hx.initial_eq N hN,?_,?_,?_,?_,?_,hx.flows⟩
    · intro N hN t ht z
      rw [he N t ht]
      exact hx.positive N hN t ht z
    · intro N hN
      let f := variantDatumProfile x N
      let g := variantDatumProfile (w1ClampVariantDatum T x) N
      have hEq : EqOn (fun p : ℝ×Phase=>f p.1 p.2) (fun p : ℝ×Phase=>g p.1 p.2) (fixedTimeInterval T ×ˢ (univ:Set Phase)) :=
        fun p hp=>congrFun (he N p.1 hp.1).symm p.2
      have H := hx.classical N hN
      refine ⟨H.contDiffOn.congr (fun p hp=>(hEq hp).symm),?_,?_,?_,?_⟩
      · intro t ht; rw [he N t ht]; exact H.integrable t ht
      · intro t ht y; rw [he N t ht]; exact H.spatialDensity_integrable t ht y
      · intro t ht y; unfold spatialDensity; rw [he N t ht]; exact H.field_integrable t ht y
      · intro t ht z
        rw [← fderivWithin_congr hEq (congrFun (he N t ht).symm z)]
        have hF : variantRieszField (α N) (ρ N) χ g t (position z)=variantRieszField (α N) (ρ N) χ f t (position z) := by
          unfold variantRieszField spatialDensity
          have he' : g t=f t := he N t ht
          rw [he']
        rw [hF]
        exact H.equation t ht z
    · intro N hN t ht; rw [he N t ht]; exact hx.mass_one N hN t ht
    · intro N hN
      obtain ⟨⟨R,hR,hb⟩,⟨K,hK,hL⟩⟩ := hx.field_boundedLipschitz N hN
      have hE (t : ℝ) (ht : t∈fixedTimeInterval T) : variantRieszField (α N) (ρ N) χ (variantDatumProfile (w1ClampVariantDatum T x) N) t =
          variantRieszField (α N) (ρ N) χ (variantDatumProfile x N) t := by
        funext z; unfold variantRieszField spatialDensity; rw [he N t ht]
      exact ⟨⟨R,hR,fun t ht z=>hE t ht ▸ hb t ht z⟩,⟨K,hK,fun t ht z w=>hE t ht ▸ hL t ht z w⟩⟩
    · intro N hN
      obtain ⟨⟨R,hR,hb⟩,⟨K,hK,hL⟩⟩ := hx.score_boundedLipschitz N hN
      have hS (t : ℝ) (ht : t∈fixedTimeInterval T) :
        velocityScore (variantDatumProfile (w1ClampVariantDatum T x) N) t=velocityScore (variantDatumProfile x N) t := by
        funext z; unfold velocityScore; rw [he N t ht]
      exact ⟨⟨R,hR,fun t ht z=>hS t ht ▸ hb t ht z⟩,⟨K,hK,fun t ht z w=>hS t ht ▸ hL t ht z w⟩⟩
  refine ⟨hcore,hx.contDiff_initial,?_,?_⟩
  · intro N hN t ht; rw [he N t ht]; exact hx.contDiff_time N hN t ht
  · intro j hj k
    obtain ⟨C,hC,H⟩ := hx.rapid_decay j hj k
    exact ⟨C,hC,fun N hN t ht z=>he N t ht ▸ H N hN t ht z⟩

end RieszChaos.ProofsB
