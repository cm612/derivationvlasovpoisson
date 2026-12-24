module
public import RepulsiveChaos.Blocks.Endgame
public import CoulombCutoff.Infra.Probability.Entropy
public import RepulsiveChaos.Final.Proofs.Conclusion

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory InformationTheory Set Classical
open scoped ENNReal

/-- E1: stop removal on deterministic mesh then interpolation using F4.
I:out gives coefficient C before B; I:main/B9 provide strict gains.
Choose B>2 exp(CT), then N large. -/
theorem likelihood_stop_removed (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        MeasurableSet (likelihoodBad (N := N) δ σ T C f) ∧
        productLaw f 0 N (likelihoodBad δ σ T C f) ≤
          ENNReal.ofReal (C*Real.exp (-c*likelihoodScale δ N)) := by
  exact FinalProofs.likelihood_stop_removed_assembly δ σ T pad Cdata cdata hδ hδ' hσ hσ'

/-- E1: actual law version and entropy identity, including integrability of
log likelihood and finite ENNReal entropy (F3,F4). -/
theorem entropy_likelihood_identity {δ σ T pad Cdata cdata : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ Icc 0 T,
      Integrable (likelihood δ σ f t) (productLaw f 0 N) ∧
      klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) =
        ENNReal.ofReal (∫ Z, likelihood δ σ f t Z ∂productLaw f 0 N) := by
  exact FinalProofs.entropy_likelihood_identity_assembly hδ hδ' hσ hσ' hf hN

/-- E1: finite entropy and exchangeability, block superadditivity and half TV.
F3 supplies equivariance; Part A supplies KL and Pinsker wrappers. -/
theorem entropy_to_marginals {δ σ T pad Cdata cdata : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ Icc 0 T, ∀ m : ℕ, ∀ hm₁ : 1 ≤ m, ∀ hm : m ≤ N,
      klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) < ⊤ ∧
      klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m) < ⊤ ∧
      (ENNReal.ofReal ((N/m:ℕ):ℝ)) *
        klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m) ≤
          klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) ∧
      (tvDist (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m)/2)^2 ≤
        (klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m)).toReal := by
  exact FinalProofs.entropy_to_marginals_assembly hδ hδ' hσ hσ' hf hN

/-- T2: identical conclusion/hypotheses to repulsive_main_extended in
Setting/Law.lean. Proof assembly only from the nodes in this gate, not from
the existing OPEN headline. The chief can relocate the original declaration
when the proof is written to avoid a circular import. -/
theorem repulsive_main_from_plan (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N := by
  exact FinalProofs.repulsive_main_from_plan_assembly δ σ T pad Cdata cdata hδ hδ' hσ hσ' hT hpad hC hc

end RepulsiveChaos
