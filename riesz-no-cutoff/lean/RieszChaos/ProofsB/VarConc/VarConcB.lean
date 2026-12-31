module

public import RieszChaos.ProofsB.VarConc.VarConcA

/-! # Helpers B: flow transport of particle laws -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- Collision-set null sets give almost sure collision-freeness. -/
lemma conc_ae_free {N : ℕ} {μ : Measure (Config N)} (hμ : μ (collisionSet N) = 0) :
    ∀ᵐ Z ∂μ, IsCollisionFree Z := by
  filter_upwards [(measure_eq_zero_iff_ae_notMem.1 hμ)] with Z hZ
  unfold collisionSet at hZ
  simp only [Set.mem_setOf_eq, not_exists, not_and] at hZ
  intro i j hij heq
  exact hZ i j hij heq

/-- The initial product law of a density is null on the collision set. -/
lemma conc_init_null {N : ℕ} {fin : Phase → ℝ} (hm : Measurable fin) :
    initialProductLaw fin N (collisionSet N) = 0 := by
  have h := productLaw_eq_withDensity (N := N) (f := fun _ => fin) (t := 0) hm
  have e : initialProductLaw fin N = productLaw (fun _ => fin) 0 N := rfl
  rw [e, h]
  exact withDensity_absolutelyContinuous (volume : Measure (Config N)) _
    (volume_collisionSet_eq_zero N)

/-- Flow composition for particle laws: the law at time `a + b` is the image of the law at
time `b` under the time-`a` map, whenever the initial law is null on the collision set. -/
lemma conc_particle_split {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) (fin : Phase → ℝ)
    (hnull : initialProductLaw fin N (collisionSet N) = 0) (a b : ℝ) :
    particleLaw S fin (a + b) = (particleLaw S fin b).map (S a) := by
  unfold particleLaw pushforwardLaw
  rw [Measure.map_map (hS.measurable a) (hS.measurable b)]
  apply Measure.map_congr
  filter_upwards [conc_ae_free hnull] with Z hZ
  exact (hS.flow_add a b Z hZ).symm ▸ rfl

/-- The time-`t` particle law of `f s` is the image of the time-`(s' - s)` law under the
time-`(t - s')` map, for `s ≤ s' ≤ t`. -/
lemma conc_particle_step {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) (fin : Phase → ℝ)
    (hnull : initialProductLaw fin N (collisionSet N) = 0) (s s' t : ℝ) :
    particleLaw S fin (t - s) = (particleLaw S fin (s' - s)).map (S (t - s')) := by
  have h := conc_particle_split hS fin hnull (t - s') (s' - s)
  rw [show t - s' + (s' - s) = t - s by ring] at h
  exact h

/-- The initial product law of a probability density is a probability measure. -/
lemma conc_init_isProb {N : ℕ} {fin : Phase → ℝ} (hint : Integrable fin)
    (hnn : ∀ z, 0 ≤ fin z) (h1 : ∫ z, fin z = 1) :
    IsProbabilityMeasure (initialProductLaw fin N) := by
  have hone : IsProbabilityMeasure (oneParticleMeasure fin) := by
    constructor
    rw [oneParticleMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hnn' : 0 ≤ᵐ[(volume : Measure Phase)] fin :=
      Filter.Eventually.of_forall hnn
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn', h1, ENNReal.ofReal_one]
  unfold initialProductLaw productMeasure
  infer_instance

end RieszChaos.ProofsB
