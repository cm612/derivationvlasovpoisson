module

public import RieszChaos.ProofsB.ECTelescoping
public import RieszChaos.ProofsB.ECAssembly

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The `L¹(G_s)` terminal-supremum bound for the truncated error follows
from the frozen `L²(G_s)` bound, provided the terminal supremum is
measurable. -/
lemma exactCoulomb_truncatedSupL1Bound_of_L2
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hL2 : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        exactCoulombBackwardErrorTruncatedL2 D T N s ≤
          ENNReal.ofReal (C * exactCoulombErrorFactorLog σ N k))
    (hmeas : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      AEMeasurable (exactCoulombBackwardErrorTruncatedInnerSup D T N s)
        (productLaw f s N)) :
    ExactCoulombTruncatedSupL1Bound D T := by
  obtain ⟨C, k, hC0, hL2⟩ := hL2
  refine ⟨C, k, hC0, ?_⟩
  filter_upwards [hL2, hmeas, eventually_ge_atTop 2] with N hL2N hmeasN hN2
  intro s hs
  have hN1 : 1 ≤ N := by omega
  haveI hprob : IsProbabilityMeasure (productLaw f s N) :=
    smb_SoftProfileCoulomb_isProbabilityMeasure_productLaw D.base.limiting D.base.hT0
      ⟨hs.1, hs.2.trans hT⟩ N
  have hp : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (productLaw f s N) hp
    (hmeasN s hs) aemeasurable_const
    (f := fun Z : Config N => exactCoulombBackwardErrorTruncatedInnerSup D T N s Z)
    (g := fun _ : Config N => (1 : ENNReal))
  have hCS' : (∫⁻ Z : Config N,
      exactCoulombBackwardErrorTruncatedInnerSup D T N s Z
      ∂(productLaw f s N)) ≤
      (∫⁻ Z : Config N,
        exactCoulombBackwardErrorTruncatedInnerSup D T N s Z ^ (2 : ℝ)
        ∂(productLaw f s N)) ^ (1 / 2 : ℝ) := by
    have h := hCS
    simp only [Pi.mul_apply, mul_one, lintegral_const, measure_univ,
      one_div, ENNReal.one_rpow, mul_one] at h
    simpa using h
  have hsq_eq : (∫⁻ Z : Config N,
      exactCoulombBackwardErrorTruncatedInnerSup D T N s Z ^ (2 : ℝ)
      ∂(productLaw f s N)) =
      exactCoulombBackwardErrorTruncatedSquaredL2 D T N s := by
    unfold exactCoulombBackwardErrorTruncatedSquaredL2
    congr 1
    funext Z
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [hsq_eq] at hCS'
  have hL2def : exactCoulombBackwardErrorTruncatedL2 D T N s =
      (exactCoulombBackwardErrorTruncatedSquaredL2 D T N s) ^ (1 / 2 : ℝ) := rfl
  calc (∫⁻ Z : Config N,
        exactCoulombBackwardErrorTruncatedInnerSup D T N s Z
        ∂(productLaw f s N))
      ≤ exactCoulombBackwardErrorTruncatedL2 D T N s := by
        simpa [hL2def] using hCS'
    _ ≤ ENNReal.ofReal (C * exactCoulombErrorFactorLog σ N k) := hL2N s hs

/-- The frozen discarded bound follows from the M3 non-pairing residual
estimate `ExactCoulombDiscNonPairingBound`. -/
lemma exactCoulomb_discardedSupL1Bound_of_nonPairing
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hRes : ExactCoulombDiscNonPairingBound D T) :
    ExactCoulombDiscardedSupL1Bound D T :=
  exactCoulomb_softerror_bound_discarded_of_nonpairing D hTpos hT hRes

/-- The rate exponent used for the exact-Coulomb identity. -/
noncomputable def ecGammaStar (σ : ℝ) : ℝ := (1 / 2) * min σ (1 / 6 - σ)

lemma ecGammaStar_pos {σ : ℝ} (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6) :
    0 < ecGammaStar σ := by
  unfold ecGammaStar
  exact mul_pos (by norm_num) (lt_min hσ0 (by linarith))

lemma ecGammaStar_lt {σ : ℝ} (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6) :
    ecGammaStar σ < min σ (1 / 6 - σ) := by
  unfold ecGammaStar
  have hδ0 : 0 < min σ (1 / 6 - σ) := lt_min hσ0 (by linarith)
  nlinarith

/-- Fixed-terminal stopped remainder with the explicit rate `ecGammaStar σ`. -/
theorem exactCoulomb_fixedTimeSmall_gammaStar
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T t : ℝ}
    (ht0 : 0 < t) (htT : t ≤ T) (hTT0 : T ≤ T0)
    (hσ0 : 0 < σ) (hσ6 : σ < 1 / 6)
    (hTel : ∀ᶠ N : ℕ in atTop, ExactCoulombBackwardTelescopes D t N)
    (hTruncT : ExactCoulombTruncatedSupL1Bound D t)
    (hDiscT : ExactCoulombDiscardedSupL1Bound D t)
    (hInts : ∀ᶠ N : ℕ in atTop, EcFixedPathIntegrable D t N)
    (hJointMeas : ∀ᶠ N : ℕ in atTop, Measurable (fun p : Config N × ℝ =>
      (if exactCoulombLambda (D.S N) f p.2 p.1 ≤
          ecGammaStar σ * Real.log (N : ℝ)
        then ecFixedEnvelope D t N p.2 (D.S N p.2 p.1) else 0)))
    (hEnvYMeas : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) t,
      Measurable (fun y : Config N => ecFixedEnvelope D t N s y))
    (hTermMeas : ∀ᶠ N : ℕ in atTop, EcFixedEnvelopeMeasurable D t N) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ =>
      initialProductLaw (f 0) N
        {Z0 : Config N |
          t ≤ softFirstPassage
              (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
              (ecGammaStar σ * Real.log (N : ℝ)) T ∧
            ε < |exactCoulombLambda (D.S N) f t Z0 - exactCoulombRHS D N t Z0|})
      atTop (𝓝 0) :=
  exactCoulomb_fixedTimeSmall_of_inputs D ht0 htT hTT0
    (ecGammaStar_pos hσ0 hσ6) (ecGammaStar_lt hσ0 hσ6)
    hTel hTruncT hDiscT hInts hJointMeas hEnvYMeas hTermMeas hσ0 hσ6

end RieszChaos.ProofsB
