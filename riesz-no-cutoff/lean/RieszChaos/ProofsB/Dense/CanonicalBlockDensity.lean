module

public import RieszChaos.ProofsB.Dense.LocalActiveBlock
public import RieszChaos.ProofsB.InfoGram.Mixture

/-! # The positive-block law uses the canonical densities at original N -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- The active coordinate law is evaluated at the same full
particle count as the frozen marginal event. -/
noncomputable def denseCanonicalBlockLaw {ell : ℕ→ℕ} (j : ℕ) (choice : FixedQChoice)
    (X : (∀ l,ParameterSpace (ell l))→FixedDatumRaw)
    (ω : (l : {l : ℕ // l≠j})→ParameterSpace (ell l.1)) : ParameterizedLaw (ell j) :=
  ⟨fun η=>fixedDatumProfile (X (infoGram_patch_block j (ω,η))) 0,
    fun N t η=>fixedQ choice (fixedDatumProfile (X (infoGram_patch_block j (ω,η)))) N t⟩

/-- Joint measurability and pure-score integrability are logically
separate from the positive, unit-mass canonical density requirement. -/
theorem dense_canonical_block_positive_density {ell : ℕ→ℕ} (j N : ℕ) (hN : 2 ≤ N)
    (choice : FixedQChoice) (X : (∀ l,ParameterSpace (ell l))→FixedDatumRaw)
    (ω : (l : {l : ℕ // l≠j})→ParameterSpace (ell l.1)) {T t a : ℝ} (ht : t∈fixedTimeInterval T)
    (hData : ∀ η∈doubledParameterBox a (ell j),IsSmoothFixedDatum T (X (infoGram_patch_block j (ω,η)))) :
    let P := denseCanonicalBlockLaw j choice X ω
    (∀ η∈doubledParameterBox a (ell j),IsPositiveProbabilityDensity (P.f0 η)) ∧
    (∀ η∈doubledParameterBox a (ell j),IsPositiveProbabilityDensity (P.qt N t η)) := by
  intro P
  constructor
  · intro η hη
    have H := hData η hη
    have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,H.hT.le⟩
    exact ⟨H.positive 0 h0,H.classical.integrable 0 h0,H.mass_one 0 h0⟩
  · intro η hη
    have H := hData η hη
    let f := fixedDatumProfile (X (infoGram_patch_block j (ω,η)))
    have hP : IsPositiveProbabilityDensity (f t) := ⟨H.positive t ht,H.classical.integrable t ht,H.mass_one t ht⟩
    change IsPositiveProbabilityDensity (fixedQ choice f N t)
    cases choice
    · exact hP
    · have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
      have hNp : (0:ℝ) < N := by linarith
      have hα : 0 < 1-(N:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
      change IsPositiveProbabilityDensity (fun z=>(1-(N:ℝ)⁻¹)*f t z+(N:ℝ)⁻¹*fixedW z)
      constructor
      · intro z
        exact add_pos_of_pos_of_nonneg (mul_pos hα (hP.positive z))
          (mul_nonneg (inv_nonneg.mpr hNp.le) (fixedW_pos z).le)
      · exact (hP.integrable.const_mul _).add (fixedW_integrable.const_mul _)
      · rw [integral_add (hP.integrable.const_mul _) (fixedW_integrable.const_mul _),
            integral_const_mul,integral_const_mul,hP.integral_eq_one,fixedW_integral_one]
        ring

end RieszChaos.ProofsB
