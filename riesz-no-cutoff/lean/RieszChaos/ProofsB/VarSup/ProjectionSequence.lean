module

public import RieszChaos.ProofsB.VarSup.CylinderChoose
public import RieszChaos.ProofsB.VarSup.CylinderMovingLimit
public import RieszChaos.ProofsB.VarSup.CylinderOverlap
public import RieszChaos.ProofsB.VarSup.ProjectionComparison
public import RieszChaos.ProofsB.VarSup.ProjectionSup
public import RieszChaos.ProofsB.VarSup.ProjectionGaussianCut
public import RieszChaos.ProofsB.VarSup.ProjectionParticleCut
public import RieszChaos.ProofsB.VarSup.FractionCylinder

/-! # Moving endpoints and sampling fractions (TeX 146–162, 677–731) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter ProbabilityTheory
open scoped Topology InnerProduct

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- The error tends to zero along any convergent sequence of both
endpoints and fractions. In particular, no lower bound on the size of
either the retained or discarded sample is required. -/
theorem varSup_projection_sequence (P : VarSupExperiment hf) (h : P.Joint)
    {N k : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hk : ∀ n, k n ≤ N n)
    {p : ℝ} (hp : Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 p))
    (s t : ℕ → processTimeInterval T) (u v : processTimeInterval T)
    (hs : Tendsto s atTop (𝓝 u)) (ht : Tendsto t atTop (𝓝 v)) :
    letI := P.D.finiteMeasure
    ∀ (B : CountableCentredBasis (vlasovMeasure f 0))
      (A : ℕ → centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)),
    (∀ n (x : centredL2 (vlasovMeasure f 0)), (A n x : Lp ℝ 2 (vlasovMeasure f 0)) =
      (P.D.Ufam (t n) (s n) * (P.D.Ufam (t n) (s n))†) x) →
    ∀ (ρ : ℕ → Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)),
    (∀ n, GaussianCoordinateLaw B.b (1 + ((k n : ℝ) / (N n : ℝ)) • (A n - 1)) (ρ n)) →
    GaussianCoordinateLaw B.b 1 ν →
    Tendsto (fun n =>
      |tvDistPaper (marginalLaw (P.S (N n)) (f (s n)) (t n - s n) (k n) (hk n))
        (productLaw f (t n) (k n)) - tvDistPaper (ρ n) ν|) atTop (𝓝 0) := by
  let _ := P.W.mΩ
  let _ := P.D.finiteMeasure
  intro B A hA ρ ν hρ hν
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,a,H,hH,K,hK,he⟩ := varSup_cylinder_choose P h u v (half_pos hε)
  obtain ⟨hj,hg⟩ := varSup_fraction_cylinder hf a hN hp hk H
  have hl := varSup_fraction_gaussian_limit (varSupTestGram a) hp H
  have ha := varSup_cylinder_overlap P h a hN s t u v hs ht H hH hK
  have hb := varSup_cylinder_moving_limit P h a s t u v hs ht H hH hK
  have hcmp := varSup_projection_comparison hj hl hg ha hb
    (fun n => varSup_projection_particle_cut P a (s n) (t n) (N n) (k n) (hk n) H hH hK)
    (fun n => varSup_projection_gaussian_cut P h a (s n) (t n)
      (varSup_fraction_mem (hk n)) H hH hK B (A n) (hA n) (hρ n) hν) he
  simpa only [Real.dist_eq, sub_zero, abs_abs] using hcmp

end RieszChaos.ProofsB
