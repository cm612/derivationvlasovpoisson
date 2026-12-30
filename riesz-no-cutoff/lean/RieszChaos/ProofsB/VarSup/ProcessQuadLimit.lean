module

public import RieszChaos.ProofsB.VarSup.ProcessQuadratic
public import RieszChaos.ProofsB.VarSup.ProcessKernel

/-! # Fixed-time limits of the regularized quadratic coefficients -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

/-- Convergence of the scalar and the kernel at each fixed terminal time.
For the kernel one can choose a spectral threshold first, and then a
sufficiently small regularization radius. -/
def VarSupQuadLimit (P : VarSupExperiment hf)
    (Q : ℕ → VarSupQuadratic (vlasovMeasure f 0) T) : Prop :=
  ∀ t : processTimeInterval T,
    Tendsto (fun r => (Q r).c t) atTop (𝓝 (RieszChaos.m (A_t P.D.Ufam t))) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ᶠ r in atTop,
      (∫ p, ((Q r).K t p.1 p.2 - varSupProcKernel P t k p.1 p.2)^2
        ∂(vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ η

/-- A common regularization can be used for the approximation on the
prefix and the comparison to a given sufficiently large spectral cutoff. -/
theorem varSup_quad_choose (P : VarSupExperiment hf)
    {Q : ℕ → VarSupQuadratic (vlasovMeasure f 0) T}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (ha : VarSupQuadApprox f Q X) (hq : VarSupQuadLimit P Q)
    {M : ℝ} (hM : 0 < M) (t : processTimeInterval T)
    {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∃ r : ℕ,
      |(Q r).c t - RieszChaos.m (A_t P.D.Ufam t)| ≤ ε ∧
      (∫ p, ((Q r).K t p.1 p.2 - varSupProcKernel P t k p.1 p.2)^2
        ∂(vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ η ∧
      ∀ᶠ n in atTop, initialProductLaw (f 0) n
        {z | ∃ u, VarSupPrefix Prod.snd M (X n z) u ∧
          ε < |varSupQuadPath (Q r) z u - (X n z u).2|} ≤ δ := by
  filter_upwards [(hq t).2 η hη] with k hk
  obtain ⟨r,hr,hk',hr'⟩ :=
    ((Metric.tendsto_nhds.mp (hq t).1 ε he).and (hk.and (ha M hM ε he δ hd))).exists
  exact ⟨r,by simpa only [Real.dist_eq] using hr.le,hk',hr'⟩

end RieszChaos.ProofsB
