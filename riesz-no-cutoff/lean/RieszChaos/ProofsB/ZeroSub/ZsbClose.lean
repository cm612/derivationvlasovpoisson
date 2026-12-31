module

public import RieszChaos.ProofsB.ZeroSub.ZspFinal
public import RieszChaos.ProofsB.ZeroSub.ZsbFinal

/-! # `cor:zero` from the two microscopic estimates for the mixtures -/

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The stopped pair approximation holds for the mixtures of every flat profile. -/
theorem zsb_pairs_closed (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f) (g : Phase → ℝ) (hg : ZlgEnvelope f g) :
    ZsbPairs D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf g) S :=
  fun _ hmicro => zsp_approx h1 hm hf
    (zsb_family (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf hg) S hS D hmicro

theorem zsb_close_tv (hu : ZsbCutSubcritical) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure) : ZeroTVFormula D B S :=
  zsb_corollary_zero_tv h1 hm hf S hS D B (zsb_pairs_closed h1 hm hf S hS D) hu

theorem zsb_close_contiguity (hu : ZsbCutSubcritical) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) : ZeroMutualContiguity T f S :=
  zsb_corollary_zero_contiguity h1 hm hf S hS (zsb_pairs_closed h1 hm hf S hS) hu

theorem zsb_close_process (hu : ZsbCutSubcritical) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ) (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    ZeroEmpiricalConclusion hf S hS φ D W L ψ :=
  zsb_corollary_zero_process h1 hm hf S hS φ D W L ψ (zsb_pairs_closed h1 hm hf S hS D) hu

end RieszChaos.ProofsB
