module

public import RieszChaos.ProofsB.VarSup.BlockWitness
public import RieszChaos.ProofsB.VarSup.BlockConclude
public import RieszChaos.Proofs.VlasovFrame

@[expose] public section

open MeasureTheory Filter Set
open scoped Asymptotics Topology

namespace RieszChaos.ProofsB

/-- Contiguity of the full particle laws with respect to the product laws
implies total variation convergence of every sublinear marginal. -/
theorem varSup_block_suffices {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (ha : IsRieszExponent α)
    (S : (n : ℕ) → ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (t : ℕ → ℝ) (ht : ∀ n, t n ∈ Icc 0 T) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n)
    (hcont : ∀ A : (n : ℕ) → Set (Config n), (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => (productLaw f (t n) n).real (A n)) atTop (𝓝 0) →
      Tendsto (fun n => (particleLaw (S n) (f 0) (t n)).real (A n)) atTop (𝓝 0))
    (ho : (fun n => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))) :
    Tendsto (fun n => tvDistPaper (marginalLaw (S n) (f 0) (t n) (k n) (hk n))
      (productLaw f (t n) (k n))) atTop (𝓝 0) := by
  obtain ⟨Φ, hΦ⟩ := Proofs.exists_vlasovFrame_proof hf.toC2 ha
  have hprob (n : ℕ) : IsProbabilityMeasure (vlasovMeasure f (t n)) :=
    hf.isProbabilityMeasure_vlasovMeasure hΦ ⟨(ht n).1, by linarith [(ht n).2]⟩
  letI : ∀ n, IsProbabilityMeasure (productLaw f (t n) n) :=
    fun n => isProbabilityMeasure_productLaw (hprob n)
  letI : ∀ n, IsProbabilityMeasure (particleLaw (S n) (f 0) (t n)) :=
    fun n => isProbabilityMeasure_particleLaw
      (isProbabilityMeasure_initialProductLaw (isProbabilityMeasure_vlasovMeasure_zero hf))
      (S n) (t n)
  obtain ⟨m, hm, hle⟩ := varSup_block_indices k ho
  refine varSup_block_conclude (fun n => particleLaw (S n) (f 0) (t n))
    (fun n => productLaw f (t n) n) hcont m hm _ ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ), hm.eventually (eventually_ge_atTop (1 : ℕ))]
    with n hn hmn
  exact varSup_block_witness hf ha.one_lt hn (hS n) (t n) (hprob n) (hk n) hmn (hle n)

end RieszChaos.ProofsB
