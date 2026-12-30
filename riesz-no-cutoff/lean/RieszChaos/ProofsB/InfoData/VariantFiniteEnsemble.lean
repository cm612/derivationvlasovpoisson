module
public import RieszChaos.ProofsB.InfoData.VariantFiniteLocalPolynomial
public import RieszChaos.ProofsB.InfoData.VariantFiniteEffective

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- Exact remaining analytic input of the finite variant.
The constants c,c₀ are independent of the freely chosen oscillation L.
Each realization has a single initial datum for all populations. The
profile and the affinity are those of the actual K_N systems. -/
def W1VariantEffectiveEnsemble (M : ℕ) (α ρ : ℕ→ℝ) (χ : ℝ→ℝ) : Prop :=
  ∃ c c₀ : ℝ,0<c ∧ 0<c₀ ∧ ∀ L : ℝ,1≤L→
    ∃ (T A : ℝ) (logm : ℕ→ℝ) (W : W1VariantFiniteLaw M T α ρ χ),
      0<T ∧ 0<A ∧
      (∀ᶠ N : ℕ in atTop,c₀*Real.log (N:ℝ)≤logm N) ∧
      (letI : MeasurableSpace W.Ω := W.mΩ
       ∀ N (i : FixedQChoice×ℝ),Measurable (fun ω=>variantDatumAffinity (W.datum ω) N i.1 i.2)) ∧
      ∀ᶠ N : ℕ in atTop, ∀ choice : FixedQChoice,∀ t∈fixedMidTimeInterval T,
        (∫⁻ ω,ENNReal.ofReal (variantDatumAffinity (W.datum ω) N choice t) ∂W.μ)≤
          ENNReal.ofReal (A*Real.exp (-c*L*variantMinExponent (logm N) (α N) (ρ N)))

/-- Exact frozen finite-variant conclusion from only the explicit
remaining ensemble estimate: regularity law, measurability and the
effective posterior gain. The required time modulus is already proved. -/
theorem w1_variant_finite_of_effective_ensemble
    (χ : ℝ → ℝ) (hχ : VariantTailCutoff χ)
    (α ρ : ℕ → ℝ)
    (hα_range : ∀ N : ℕ, 2 ≤ N → 1 < α N ∧ α N ≤ 2)
    (hρ_nonneg : ∀ N : ℕ, 2 ≤ N → 0 ≤ ρ N)
    (b B : ℝ) (hb : 0 < b) (hB : 0 < B)
    (hρ_bound : ∀ N : ℕ, 2 ≤ N → ρ N ≤ (N : ℝ) ^ (-b))
    (hα_bound : ∀ N : ℕ, 2 ≤ N → 2 - α N ≤ B / Real.log (N : ℝ))
    (M : ℕ) (hM : 6 ≤ M) (P : ℝ) (hP : 1 ≤ P)
    (hensemble : W1VariantEffectiveEnsemble M α ρ χ) :
    ∃ (T C : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),
      0 < C ∧ IsFiniteVariantDatum M T α ρ χ x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        variantDatumEventSupProbability x T N choice (P * Real.log (N : ℝ)) ≤
          C * (N : ℝ) ^ (-P) := by
  obtain ⟨c,c₀,hc,hc₀,hLaw⟩ := hensemble
  obtain ⟨L,hL,hExpo⟩ := w1_variant_effective_to_polynomial P b B c₀ c 1 hP hb hB hc₀ hc one_pos
  obtain ⟨T,A,logm,W,hT,hA,hm,hMeas,hMean⟩ := hLaw L hL
  refine w1_variant_finite_of_polynomial_mean_no_modulus M P hP hT W (by omega)
    hχ hα_range hρ_nonneg A hA hMeas ?_
  filter_upwards [hm,hMean,eventually_ge_atTop (2:ℕ)] with N hmN hMeanN hN
  intro choice t ht
  refine (hMeanN choice t ht).trans ?_
  have he := hExpo N hN (α N) (ρ N) (logm N) (hα_range N hN).2 (hρ_nonneg N hN)
    (hρ_bound N hN) (hα_bound N hN) hmN
  simp only [one_mul] at he
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he hA.le)

end RieszChaos.ProofsB
