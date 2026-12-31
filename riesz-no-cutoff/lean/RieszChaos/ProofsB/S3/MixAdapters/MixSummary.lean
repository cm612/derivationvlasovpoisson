module

public import RieszChaos.ProofsB.S3.MixAdapters.MixLawProps
public import RieszChaos.ProofsB.S3.MixAdapters.MixTaylor
public import RieszChaos.ProofsB.S3.MixAdapters.MixCentring

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- The complete uniform-in-`N` adapter package for the mixture law `F N`,
the transported component `h_t = G ∘ Φ_{0,t}`, its decay/moments, and the
transport of the law along the characteristic flow of `g`. -/
structure MixLawBounds (α T : ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (F : ℕ → ℝ → Phase → ℝ) (G : Phase → ℝ) : Prop where
  field_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (x : Pos),
    ‖flowClampedRieszField α T g t x‖ ≤ M
  field_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ (t : ℝ) (x y : Pos),
    ‖flowClampedRieszField α T g t x - flowClampedRieszField α T g t y‖ ≤ L * ‖x - y‖
  field_profile_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ profileTimeInterval T,
    ∀ x y : Pos, ‖rieszField α g t x - rieszField α g t y‖ ≤ L * ‖x - y‖
  flow_forward_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
    ‖Φ t 0 w‖ ≤ C * (1 + ‖w‖)
  flow_backward_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
    ‖Φ 0 t z‖ ≤ C * (1 + ‖z‖)
  G_decay : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
    (1 + ‖w‖) ^ k * |G w| ≤ C
  comp_continuous : ∀ t ∈ profileTimeInterval T,
    Continuous (fun z : Phase => mixComp G Φ t z)
  comp_decay : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
    (1 + ‖z‖) ^ k * |mixComp G Φ t z| ≤ C
  comp_probability : ∀ t : ℝ, IsProbabilityMeasure (vlasovMeasure (mixComp G Φ) t)
  F_continuous : ∀ N : ℕ, ∀ t ∈ profileTimeInterval T, Continuous (F N t)
  F_measurable : ∀ N : ℕ, ∀ t ∈ profileTimeInterval T, Measurable (F N t)
  F_nonneg : ∀ N : ℕ, ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ F N t z
  F_integrable : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    Integrable (F N t) (volume : Measure Phase)
  F_mass_one : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    (∫ z : Phase, F N t z) = 1
  F_probability : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    IsProbabilityMeasure (vlasovMeasure (F N) t)
  F_velocity_integrable : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    ∀ x : Pos, Integrable (fun v : Pos => F N t (x, v)) (volume : Measure Pos)
  F_sup : ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase, F N t z ≤ M
  F_decay : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (1 + ‖z‖) ^ k * |F N t z| ≤ C
  F_jb_decay : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * F N t z ≤ C
  F_gaussian_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      F N t (x, v) ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)
  F_velocity_decay : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      F N t (x, v) ≤ M0 * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)
  F_spatialDensity : ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ t ∈ profileTimeInterval T, ∀ x : Pos, |spatialDensity (F N) t x| ≤ M
  F_moment : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ t ∈ profileTimeInterval T,
      ∫ z : Phase, (1 + ‖z‖) ^ k * F N t z ∂(volume : Measure Phase) ≤ C
  flow_preserves_zero : ∀ N : ℕ, ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (fun z => Φ t 0 z) (vlasovMeasure (F N) 0)
      (vlasovMeasure (F N) t)
  flow_preserves : ∀ N : ℕ, ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (fun z => Φ t s z) (vlasovMeasure (F N) s)
      (vlasovMeasure (F N) t)

/-- Assembly of the full adapter package from a `FlatProfile` `g`, a mixture
density decomposition and the standard data on `G`. -/
theorem mixLawBounds_of_data {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G) (hGdec : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase,
      (1 + ‖w‖) ^ k * |G w| ≤ C)
    (hfgrow : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖Φ t 0 w‖ ≤ Cf * (1 + ‖w‖))
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hGpos : ∀ z : Phase, 0 ≤ G z) (hGint : Integrable G)
    (hGmass : (∫ z : Phase, G z) = 1)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z) :
    MixLawBounds α T g Φ F G where
  field_bounded := flat_clampedField_bounded hα hflat
  field_lipschitz := flat_clampedField_lipschitz hα hflat
  field_profile_lipschitz := flat_field_lipschitz_profile hα hflat
  flow_forward_growth := mix_flow_forward_growth hα hflat hclamped
  flow_backward_growth := mix_flow_backward_growth hα hflat hclamped
  G_decay := hGdec
  comp_continuous := fun t ht => mixComp_continuous hframe.characteristics hGcont ht
  comp_decay := mixComp_rapid_decay hflat.hT hframe.characteristics hGdec hfgrow
  comp_probability := fun t =>
    component_vlasovMeasure_prob hα hflat hclamped hGcont hGint hGpos hGmass t
  F_continuous := fun N t ht =>
    mixture_F_continuous hflat hframe.characteristics hGcont hF N ht
  F_measurable := fun N t ht =>
    mixture_F_measurable hflat hframe.characteristics hGcont hF N ht
  F_nonneg := fun N t ht z => mixture_F_nonneg hnonneg hGpos hF N ht z
  F_integrable := fun N hN t ht =>
    mixture_F_integrable hflat hframe.characteristics hGcont hGdec hfgrow hnonneg hGpos hF N hN ht
  F_mass_one := fun N hN t ht =>
    mixture_F_mass_one hα hflat hframe hclamped hGcont hGint hGpos hGmass hnonneg hF N hN ht
  F_probability := fun N hN t ht =>
    mixture_F_probability hα hflat hframe hclamped hGcont hGint hGpos hGmass hnonneg hF N hN ht
  F_velocity_integrable := fun N hN t ht x =>
    mixture_F_slice_integrable hflat hframe.characteristics hGcont hGdec hfgrow
      hnonneg hGpos hF N hN ht x
  F_sup := mixture_F_sup_bound hflat hframe.characteristics hGdec hfgrow hnonneg hGpos hF
  F_decay := mixture_F_decay hflat hframe.characteristics hGdec hfgrow hnonneg hGpos hF
  F_jb_decay := mixture_F_jb_decay hflat hframe.characteristics hGdec hfgrow hnonneg hGpos hF
  F_gaussian_decay := mixture_F_gaussian_decay hflat hframe.characteristics hGdec hfgrow hnonneg hGpos hF
  F_velocity_decay := mixture_F_velocity_decay hflat hframe.characteristics hGdec hfgrow hnonneg hGpos hF
  F_spatialDensity := mixture_F_spatialDensity_bound hflat hframe.characteristics hGdec hGcont hfgrow
    hnonneg hGpos hF
  F_moment := fun k => mixture_F_moment_bound hflat hframe.characteristics hGdec hGcont hfgrow
    hnonneg hGpos hF k
  flow_preserves_zero := fun N t ht =>
    mixture_measurePreserving_zero hα hflat hframe hclamped hGcont hF N ht
  flow_preserves := fun N s hs t ht =>
    mixture_measurePreserving hα hflat hframe hclamped hGcont hF N hs ht

/-- For every `CutTrial` in the mixture regime, the full adapter package holds
for the chosen density `G` of `CutMixture`. -/
theorem mixLawBounds_of_cutMixture (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {G : Phase → ℝ}
    (hGpos : ∀ z : Phase, 0 < G z)
    (hGcd : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGint : Integrable G) (hGmass : (∫ z : Phase, G z) = 1)
    (hGsch : ∀ n k : ℕ, ∃ C : ℝ, ∀ z : Phase,
      (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n G z‖ ≤ C)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval D.T →
      D.F N t z = (1 - mixWeight N) * D.g t z + mixWeight N * G (D.flow.Φ 0 t z)) :
    MixLawBounds D.α D.T D.g D.flow.Φ D.F G := by
  have hflat : FlatProfile D.α D.T D.g := flatProfile_of_cutMixture D.hT hm
  have hF' : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval D.T →
      D.F N t z = (1 - mixWeight N) * D.g t z +
        mixWeight N * mixComp G D.flow.Φ t z := by
    intro N t z ht
    simpa [mixComp] using hF N t z ht
  have hGdec := cutMixture_G_decay (T := D.T) hGsch
  have hfgrow := mix_flow_forward_growth D.hα hflat D.clamped
  exact mixLawBounds_of_data D.hα hflat D.frame D.clamped hGcd.continuous hGdec
    hfgrow hm.nonnegative (fun z => (hGpos z).le) hGint hGmass hF'

/-- Existential form: every `CutTrial` in the mixture regime admits a density
`G` satisfying `MixLawBounds`. -/
theorem exists_mixLawBounds_of_cutMixture (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ G : Phase → ℝ, MixLawBounds D.α D.T D.g D.flow.Φ D.F G := by
  rcases hm.mixture with ⟨G, hpos, hcd, hint, hmass, hsch, _hderiv, _, hFeq⟩
  refine ⟨G, mixLawBounds_of_cutMixture D hm hpos hcd hint hmass hsch ?_⟩
  intro N t z ht
  simpa [mixWeight] using hFeq N t z ht

end RieszChaos.ProofsB.MixAdapters
