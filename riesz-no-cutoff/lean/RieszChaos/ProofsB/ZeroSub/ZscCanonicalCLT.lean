module

public import RieszChaos.ProofsB.ZeroSub.ZscCanonicalPairs
public import RieszChaos.ProofsB.ZeroSub.ZscClose

/-! # Joint likelihood and empirical CLT for the canonical mixture -/

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- On the canonical mixture, the joint path conclusion follows from the
covariance modulus and the measurable square-integrable representatives
in the reference-kernel comparison. -/
theorem zsc_canonical_clt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) {g₀ : Phase → ℝ} (hg₀ : ZlgEnvelope f g₀)
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (hcov : ZscCovarianceModulus D)
    (hQ : let hα := isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
      ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∀ P : ZsbArray D (zsbF hα hf g₀) χ, ZsbRegular P →
        ZsbKernelLimit D (zsbF hα hf g₀) → Nonempty (ZscReferenceLimit P)) :
    ZsbCLT hf (zsb_family (isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax) hf hg₀) S hS D W := by
  let hα := isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  refine zsc_clt_of_pair_approximation hα1 hαmax hf (zsb_family hα hf hg₀) S hS D W hcov ?_
  intro χ hχ P hP hk rs
  obtain ⟨Q⟩ := hQ χ hχ P hP hk
  exact zsc_canonical_pair_approximation hα hf hg₀ hP Q rs

#print axioms zsc_canonical_clt

end RieszChaos.ProofsB
