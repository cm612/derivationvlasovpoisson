module

public import RieszChaos.ProofsB.VarConc.VarConcB
public import RieszChaos.ProofsB.S2.S2CondMCore
public import RieszChaos.Setting.LinearisedNodes

/-! # K1: mass one and probability laws for a strong profile -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal BoundedContinuousFunction

namespace RieszChaos.ProofsB

open RieszChaos

/-- Every time slice of a strong profile has mass one (TeX 85, 90). -/
lemma conc_mass_one {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ z : Phase, f t z ∂(volume : Measure Phase) = 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_vlasovFrame hf.toBaseProfile ⟨by norm_num, by norm_num⟩
  exact s2_f_mass_one hf.toBaseProfile hΦ ht

/-- The one-particle density measure of a time slice of a strong profile is a probability
measure. -/
lemma conc_one_isProb {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsProbabilityMeasure (oneParticleMeasure (f t)) := by
  have hint := hf.toBaseProfile.classical.integrable t ht
  have hnn' : 0 ≤ᵐ[(volume : Measure Phase)] f t :=
    Filter.Eventually.of_forall fun z => (hf.positive t ht z).le
  constructor
  rw [oneParticleMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn', conc_mass_one hf ht,
    ENNReal.ofReal_one]

/-- The initial product law of a time slice of a strong profile is a probability measure. -/
lemma conc_initial_isProb {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f t) N) :=
  conc_init_isProb (N := N) (hf.toBaseProfile.classical.integrable t ht)
    (fun z => (hf.positive t ht z).le) (conc_mass_one hf ht)

/-- The product law of a time slice of a strong profile is a probability measure. -/
lemma conc_productLaw_isProb {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (N : ℕ) :
    IsProbabilityMeasure (productLaw f t N) :=
  conc_initial_isProb hf ht N

/-- The particle law started from a time slice of a strong profile is a probability
measure, for every flow `S` in the class `IsRieszParticleFlow 2`. -/
lemma conc_particleLaw_isProb {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (τ : ℝ) :
    IsProbabilityMeasure (particleLaw S (f s) τ) := by
  have := conc_initial_isProb hf hs N
  unfold particleLaw pushforwardLaw
  infer_instance

end RieszChaos.ProofsB
