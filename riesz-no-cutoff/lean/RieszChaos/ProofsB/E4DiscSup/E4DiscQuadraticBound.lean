module

public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupMain
public import RieszChaos.ProofsB.M3DiscardedAssembly

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- The closed discarded quadratic terminal-supremum estimate also discharges
its separate non-pairing predicate: `a / d` is dominated by the discarded
error factor with logarithmic exponent zero. -/
theorem exactCoulombDiscQuadraticBound_proved
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombDiscQuadraticBound D T := by
  obtain ⟨C, hC0, hbound⟩ := exactCoulombDiscardedQuadraticSupBound_proved D hTpos hT
  refine ⟨C, 0, hC0, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hbound] with N hN hboundN
  intro s hs
  have hfactor : C * exactTruncationScale N / softCutoffScale σ N ≤
      C * exactCoulombDiscardFactorLog σ N 0 := by
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left
      (pairingConst_le_discardFactorLog D.base.hσ0 hN 0) hC0
  calc
    (∫⁻ Z : Config N, exactCoulombDiscQuadraticInnerSup D T N s Z
        ∂(productLaw f s N)) =
        ∫⁻ Z : Config N, ecQuadDiscSup D T N s Z ∂(productLaw f s N) := by
          simp [exactCoulombDiscQuadraticInnerSup, ecQuadDiscSup,
            exactCoulombDiscQuadraticTerm]
    _ ≤ ENNReal.ofReal (C * exactTruncationScale N / softCutoffScale σ N) :=
      hboundN s hs
    _ ≤ ENNReal.ofReal (C * exactCoulombDiscardFactorLog σ N 0) :=
      ENNReal.ofReal_le_ofReal hfactor

end RieszChaos.ProofsB
