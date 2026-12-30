module

public import RieszChaos.ProofsB.ZeroSub.ZsbConclusion

/-! # The first-gate theorem with the four internal estimates supplied -/
@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem zsb_corollary_reduced (h1 : 1 < α) (hrange : α ≤ maxSubcriticalAlpha ∨ α = 2)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k, AdjointRepresentative D (φ k))
    (hP : ∀ (hm : α ≤ maxSubcriticalAlpha) (g : Phase → ℝ), ZlgEnvelope f g →
      ZsbPairs D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf g) S)
    (hc : ZsbCutCoulomb) (hu : ZsbCutSubcritical) :
    ((hmax : α ≤ maxSubcriticalAlpha) → ZeroSubcriticalConclusion hf S hS φ D B W L ψ) ∧
      (α = 2 → ZeroOverlapEstimate T f) := by
  exact zsb_corollary h1 hrange hf S hS φ D B W L ψ
    (fun hm _ hg => zsb_kernel_limit (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm)
      (lt_two_of_le_maxSubcriticalAlpha hm) hf hg D)
    (fun hm _ hg => zsb_backward (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf hg D)
    hP
    (fun hm _ hg => zsb_clt h1 hm hf hg S hS D W)
    (fun hm _ hg => zst_projection_mixture h1 hm hf hg D S hS B W)
    hc hu

#print axioms zsb_corollary_reduced

end RieszChaos.ProofsB

