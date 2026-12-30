module

public import RieszChaos.ProofsB.VarSup.BlockMarginal

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace RieszChaos.ProofsB

/-- Under the product law, the same event on disjoint blocks has a common
probability and pairwise independent occurrences. -/
theorem varSup_block_events (μ : Measure Phase) [IsProbabilityMeasure μ] {N k m : ℕ}
    (e : Fin m → (Fin k ↪ Fin N))
    (he : ∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j)))
    (B : Set (Config k)) (hB : MeasurableSet B) :
    let Q := productMeasure μ N
    let p := (productMeasure μ k).real B
    let A := fun i => (fun Z : Config N => Z ∘ e i) ⁻¹' B
    (∀ i, MeasurableSet (A i)) ∧ (∀ i, Q.real (A i) = p) ∧
      (∀ i j, i ≠ j → Q.real (A i ∩ A j) = p * p) := by
  intro Q p A
  have hproj (i : Fin m) :=
    varSup_block_project μ (e i)
  have hprob (i : Fin m) : Q.real (A i) = p := by
    have h := (hproj i).map_eq
    rw [← map_measureReal_apply_of_aemeasurable (hproj i).measurable.aemeasurable hB, h]
  refine ⟨fun i => (hproj i).measurable hB, hprob, ?_⟩
  intro i j hij
  have hind := varSup_block_indep μ (e i) (e j) (he i j hij)
  have h := hind.measure_inter_preimage_eq_mul B B hB hB
  change Q (A i ∩ A j) = Q (A i) * Q (A j) at h
  rw [measureReal_def, h, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hprob, hprob]

/-- Under the particle law, the probability of a block event equals its
probability for the first block. -/
theorem varSup_block_particle_events {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (ha : 1 < α) {N k m : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (t : ℝ)
    (hk : k ≤ N) (e : Fin m → (Fin k ↪ Fin N))
    (B : Set (Config k)) (hB : MeasurableSet B) :
    let A := fun i => (fun Z : Config N => Z ∘ e i) ⁻¹' B
    ∀ i, (particleLaw S (f 0) t).real (A i) = (marginalLaw S (f 0) t k hk).real B := by
  intro A i
  have hi : Measurable (fun Z : Config N => Z ∘ e i) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (e i j)
  rw [← map_measureReal_apply_of_aemeasurable hi.aemeasurable hB,
    varSup_block_marginal hf ha hN hS t hk (e i)]

end RieszChaos.ProofsB
