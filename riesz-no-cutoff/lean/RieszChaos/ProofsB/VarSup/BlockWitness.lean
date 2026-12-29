module

public import RieszChaos.ProofsB.VarSup.BlockEvents
public import RieszChaos.ProofsB.VarSup.BlockIndices
public import RieszChaos.ProofsB.VarSup.BlockAverage
public import RieszChaos.Infra.TV

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- The centered average of a total variation maximizing block event
recovers the marginal discrepancy and has small product second moment. -/
theorem varSup_block_witness {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (ha : 1 < α) {N k m : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (t : ℝ)
    (hprob : IsProbabilityMeasure (vlasovMeasure f t)) (hk : k ≤ N)
    (hm : 0 < m) (hle : m*k ≤ N) :
    ∃ g : Config N → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      (∫ x, (g x)^2 ∂productLaw f t N) ≤ (m:ℝ)⁻¹ ∧
      |∫ x, g x ∂particleLaw S (f 0) t| =
        tvDistPaper (marginalLaw S (f 0) t k hk) (productLaw f t k) := by
  letI : IsProbabilityMeasure (vlasovMeasure f t) := hprob
  letI : IsProbabilityMeasure (particleLaw S (f 0) t) :=
    isProbabilityMeasure_particleLaw
      (isProbabilityMeasure_initialProductLaw (isProbabilityMeasure_vlasovMeasure_zero hf)) S t
  letI : IsProbabilityMeasure (marginalLaw S (f 0) t k hk) :=
    isProbabilityMeasure_firstKMarginal k hk
  letI : IsProbabilityMeasure (productLaw f t k) := isProbabilityMeasure_productLaw hprob
  letI : IsProbabilityMeasure (productLaw f t N) := isProbabilityMeasure_productLaw hprob
  obtain ⟨B, hB, htv⟩ := exists_measurableSet_abs_measureReal_sub_eq_tvDistPaper
    (marginalLaw S (f 0) t k hk) (productLaw f t k)
  obtain ⟨e, he⟩ := varSup_block_embeddings (m := m) (k := k) (N := N) hle
  obtain ⟨hA, hq, hind⟩ := varSup_block_events (vlasovMeasure f t) e he B hB
  have hp := varSup_block_particle_events hf ha hN hS t hk e B hB
  obtain ⟨g, hg, hbound, hvar, hmean⟩ := varSup_block_average
    (particleLaw S (f 0) t) (productLaw f t N) hm
    (fun i => (fun Z : Config N => Z ∘ e i) ⁻¹' B) hA
    ((marginalLaw S (f 0) t k hk).real B) ((productLaw f t k).real B) hp hq hind
  exact ⟨g, hg, hbound, hvar, (congrArg abs hmean).trans htv⟩

end RieszChaos.ProofsB
