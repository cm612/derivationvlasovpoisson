module

public import RieszChaos.ProofsB.ZeroSub.ZscPoint

/-! # The joint mixture CLT after the centered pair and covariance estimates -/

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- The two remaining estimates involve only kernel data. The likelihood
barrier and all field and Gaussian path arguments are discharged here. -/
theorem zsc_clt_of_pair_approximation {α T : ℝ} {f : ℝ → Phase → ℝ}
    {F : ℕ → ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (hcov : ZscCovarianceModulus D)
    (hpair : ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∀ P : ZsbArray D F χ, ZsbRegular P →
      ZsbKernelLimit D F →
      ∀ rs, ZscPairGridApproximation P rs) :
    ZsbCLT hf H S hS D W := by
  classical
  apply zsc_clt_of_particle_grid hα1 hαmax hf H S hS D W hcov
  intro hk hb ha he
  obtain ⟨χ,hχ⟩ := exists_smoothCutoff
  obtain ⟨P,hP⟩ := hb χ hχ
  let rs (t : ℝ) (ht : t ∈ profileTimeInterval T) : HasSpectralResolution (A_t D.Ufam t) :=
    Classical.choice (hk.1.1 t ht).2
  refine ⟨rs, zsc_particle_grid_of_point hα1 hαmax hf H S hS D rs he ?_⟩
  exact zsc_point_of_pair_grid hf H S hS D hχ hP rs ha hk (hpair χ hχ P hP hk rs)

#print axioms zsc_clt_of_pair_approximation

end RieszChaos.ProofsB
