module

public import RieszChaos.ProofsB.VarSup.LaplaceLimit
public import RieszChaos.ProofsB.VarSup.LikelihoodParticle
public import RieszChaos.ProofsB.VarSup.LikelihoodConclude
public import RieszChaos.Main.FieldPath

/-! # Mutual contiguity from the empty-test likelihood process (TeX 154–156, 200–206) -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

/-- Only weak convergence of the likelihood paths and the specified
one-time Gaussian marginal laws are needed. -/
theorem varSup_likelihood_contiguity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (ha : IsRieszExponent α)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T, HasSpectralResolution (A_t D.Ufam t))
    (X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin 0 → ℝ) × ℝ))
    (Y : W.Ω → C(processTimeInterval T, (Fin 0 → ℝ) × ℝ))
    (hx : ∀ n z, IsCollisionFree z → ∀ t : processTimeInterval T,
      (X n z t).2 = pathLogRatio (S n) f (f 0) t z)
    (hy : letI := W.mΩ
      ∀ t : processTimeInterval T, ∀ᵐ z ∂W.μ,
      (Y z t).2 = 1/2 * secondChaos
        (res t (mem_profileTimeInterval_of_mem_processTimeInterval t.2)) W.W W.μ z +
        m (A_t D.Ufam t))
    (h : letI := W.mΩ
      letI := W.prob
      letI : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) :=
        fun n => isProbabilityMeasure_initialProductLaw_of_base hf n
      TendstoInDistribution X atTop Y (fun n => initialProductLaw (f 0) n) W.μ)
    (t : ℕ → ℝ) (ht : ∀ n, t n ∈ processTimeInterval T)
    (A : (n : ℕ) → Set (Config n)) (hA : ∀ n, MeasurableSet (A n)) :
    Tendsto (fun n => (particleLaw (S n) (f 0) (t n)).real (A n)) atTop (𝓝 0) ↔
    Tendsto (fun n => (productLaw f (t n) n).real (A n)) atTop (𝓝 0) := by
  let := W.mΩ
  let := W.prob
  let : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) :=
    fun n => isProbabilityMeasure_initialProductLaw_of_base hf n
  refine varSup_likelihood_conclude h (fun n => ⟨t n, ht n⟩) _ _
    (fun n => measureReal_nonneg) (fun n => measureReal_nonneg) ?_ ?_
  · intro n K hK
    have hz : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
    have hfin := (hf.schwartz.contDiff 0 hz).continuous.measurable
    have hfree : ∀ᵐ Z ∂initialProductLaw (f 0) n, IsCollisionFree Z := by
      rw [ae_iff]
      refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
      intro Z hZ
      by_contra hn
      exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hn)
    have he (g : ℝ → ℝ) :
        (∫ z, g ((X n z ⟨t n, ht n⟩).2) ∂initialProductLaw (f 0) n) =
        ∫ z, g (pathLogRatio (S n) f (f 0) (t n) z) ∂initialProductLaw (f 0) n := by
      exact integral_congr_ae (hfree.mono fun z hz => congrArg g (hx n z hz _))
    rw [he (fun x => min (Real.exp (-x)) K), he (fun x => min (K * Real.exp (-x)) 1)]
    exact varSup_likelihood_particle hf ha (hS n)
      (mem_profileTimeInterval_of_mem_processTimeInterval (ht n)) (hA n) hK
  · intro a ε hε
    obtain ⟨K,hK,hcut⟩ := (varSup_laplace_limit W.isonormal
      (res a (mem_profileTimeInterval_of_mem_processTimeInterval a.2))).2 ε hε
    refine ⟨K,hK,hcut.trans_eq (integral_congr_ae ?_)⟩
    filter_upwards [hy a] with z hz
    simp only [hz, neg_add, neg_mul, sub_eq_add_neg]

end RieszChaos.ProofsB
