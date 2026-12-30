module

public import RieszChaos.ProofsB.VarSup.ProjectionSequence

/-! # Uniform Gaussian TV approximation from joint path convergence -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology InnerProduct

/-- Uniform comparison for any family of pairs of times and block sizes.
Use the time interval with starting time zero for the main theorem, or
the entire time triangle for the shifted formula. -/
theorem varSup_uniform_tv {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) (h : P.Joint) {X : ℕ → Type*}
    (s t : (n : ℕ) → X n → processTimeInterval T)
    (k : (n : ℕ) → X n → ℕ) (hk : ∀ n x, k n x ≤ n) :
    letI := P.D.finiteMeasure
    ∀ (B : CountableCentredBasis (vlasovMeasure f 0))
      (A : (n : ℕ) → X n → centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)),
    (∀ n x (y : centredL2 (vlasovMeasure f 0)), (A n x y : Lp ℝ 2 (vlasovMeasure f 0)) =
      (P.D.Ufam (t n x) (s n x) * (P.D.Ufam (t n x) (s n x))†) y) →
    ∀ (ρ : (n : ℕ) → X n → Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)),
    (∀ n x, GaussianCoordinateLaw B.b (1 + ((k n x : ℝ) / (n : ℝ)) • (A n x - 1)) (ρ n x)) →
    GaussianCoordinateLaw B.b 1 ν →
    Tendsto (fun n => sSup (Set.range (fun x =>
      |tvDistPaper (marginalLaw (P.S n) (f (s n x)) (t n x - s n x) (k n x) (hk n x))
        (productLaw f (t n x) (k n x)) - tvDistPaper (ρ n x) ν|))) atTop (𝓝 0) := by
  let _ := P.D.finiteMeasure
  intro B A hA ρ ν hρ hν
  refine varSup_projection_sup s t k hk _ ?_
  intro N x u v p hN hs ht hp
  exact varSup_projection_sequence P h hN (fun n => hk (N n) (x n)) hp
    (fun n => s (N n) (x n)) (fun n => t (N n) (x n)) u v hs ht B
    (fun n => A (N n) (x n)) (fun n => hA (N n) (x n))
    (fun n => ρ (N n) (x n)) ν (fun n => hρ (N n) (x n)) hν

end RieszChaos.ProofsB
