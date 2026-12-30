module

public import RieszChaos.ProofsB.ZeroSub.ZstFieldMixture
public import RieszChaos.ProofsB.ZeroSub.ZstProjection

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

theorem zst_projection_mixture {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) {g : Phase → ℝ} (hg : ZlgEnvelope f g)
    (D : LinearisedData α T f) (S : ∀ n : ℕ, ℝ → Config n → Config n)
    (hS : ∀ n, IsRieszParticleFlow α (S n))
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) :
    ZsbProjection hf (zsb_family (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf hg)
      S hS D B W :=
  ⟨zst_field_mixture h1 hm hf hg D S hS,
    zst_projected_mixture (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf hg S hS D B W⟩

#print axioms zst_projection_mixture

end RieszChaos.ProofsB
