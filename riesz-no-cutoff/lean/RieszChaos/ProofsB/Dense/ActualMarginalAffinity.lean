module

public import RieszChaos.ProofsB.Dense.MarginalEventAffinity
public import RieszChaos.Information.ShortDenseDefs
public import RieszChaos.Information.PosteriorMeasure

/-! # Event-to-affinity transfer for the exact observed fixed-datum laws -/

@[expose] public section
namespace RieszChaos
open MeasureTheory
open scoped ENNReal

noncomputable def denseActualMarginalAffinity (choice : FixedQChoice) (N k : ℕ)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  if hk : k ≤ N then rnAffinityReal (volume : Measure (Config k))
    (marginalLaw S (f 0) t k hk) (fixedReferenceMarginalLaw choice f N k t)
  else 0

theorem dense_marginal_ratio_le_actual_affinity {M N k : ℕ} {T t r : ℝ}
    {x : FixedDatumRaw} (hx : IsFiniteFixedDatum M T x)
    (hN : 1 ≤ N) (hk : k ≤ N) (ht : t ∈ fixedTimeInterval T) (hr : 0 < r)
    (choice : FixedQChoice) (b : ℝ) :
    denseMarginalRatioEventProbability choice N k (fixedDatumFlows x N) (fixedDatumProfile x) r t b
      ≤ Real.exp (b*r/2) *
        denseActualMarginalAffinity choice N k (fixedDatumFlows x N) (fixedDatumProfile x) t := by
  let f := fixedDatumProfile x
  let S := fixedDatumFlows x N
  let F := marginalLaw S (f 0) t k hk
  let Q := fixedReferenceMarginalLaw choice f N k t
  let lam : Measure (Config k) := volume
  haveI : SigmaFinite lam := sigmaFinite_volume_config k
  haveI : IsProbabilityMeasure (particleLaw S (f 0) t) := hx.particleLaw_isProbability_profile N t
  haveI : IsProbabilityMeasure F := isProbabilityMeasure_marginalLaw hk S (f 0) t
  haveI : IsProbabilityMeasure Q := hx.referenceMarginalLaw_isProbability choice N k ht
  have hf : Measurable (f 0) := by
    change Measurable (fixedDatumProfile x 0)
    rw [hx.initial_eq]
    exact hx.contDiff_initial.continuous.measurable
  have hf₀ : ∀ z, 0 ≤ f 0 z := fun z => (hx.positive 0 ⟨le_rfl, hx.hT.le⟩ z).le
  have hFull := posterior_particleLaw_eq_withDensity_jointDensity_of_flow (hx.flows N) hf hf₀ t
  have hd : Measurable (fun Z : Config N =>
      ENNReal.ofReal (jointDensity (collisionFreeFlowModification S) (f 0) t Z)) := by
    apply Measurable.ennreal_ofReal
    unfold jointDensity
    exact Finset.measurable_prod _ fun i _ => hf.comp ((measurable_pi_apply i).comp
      ((collisionFreeFlowModification_isRieszParticleFlow (hx.flows N)).measurable (-t)))
  have hFac : F ≪ lam := by
    unfold F marginalLaw
    rw [hFull, firstKMarginal_volume_withDensity hk hd]
    exact withDensity_absolutelyContinuous _ _
  have hft : Measurable (f t) := (hx.contDiff_time t ht).continuous.measurable
  have hq : Measurable (fixedQ choice f N t) := measurable_fixedQ choice hft
  have hQ : Q = lam.withDensity (fun Z : Config k =>
      ∏ i, ENNReal.ofReal (fixedQ choice f N t (Z i))) := by
    unfold Q fixedReferenceMarginalLaw fixedReferenceMeasure
    exact productMeasure_eq_withDensity hq
  have hpos (z : Phase) : 0 < fixedQ choice f N t z := by
    cases choice
    · exact hx.positive t ht z
    · rw [fixedQ_mixture]
      have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hp : (0 : ℝ) < N := by linarith
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hn)) (hx.positive t ht z).le)
        (mul_pos (inv_pos.mpr hp) (fixedW_pos z))
  have hqRN : ∀ᵐ Z ∂lam, Q.rnDeriv lam Z ≠ 0 := by
    rw [hQ]
    have hmeasD : Measurable (fun Z : Config k => ∏ i, ENNReal.ofReal (fixedQ choice f N t (Z i))) :=
      Finset.measurable_prod Finset.univ (fun i _ => (hq.comp (measurable_pi_apply i)).ennreal_ofReal)
    filter_upwards [Measure.rnDeriv_withDensity lam hmeasD] with Z hZ
    rw [hZ]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (hpos (Z i))).ne'
  have hQac : Q ≪ lam := hQ ▸ withDensity_absolutelyContinuous _ _
  rw [denseMarginalRatioEventProbability_eq_of_pos hr, denseMarginalEventProbability_of_le hk,
    denseActualMarginalAffinity, dite_eq_left hk]
  exact Proofs.marginal_event_le_exp_affinity lam F Q hFac hQac hqRN (b * r)

end RieszChaos
