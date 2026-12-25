module

public import RieszChaos.ProofsB.InfoGram.ActiveFisherIntegrable

/-! # Quantitative continuity of actual Fisher entries -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

theorem variant_fisher_entry_stability {ell : ℕ} {a M ε : ℝ}
    (hM : 0≤M) (hε : 0≤ε)
    (f g : ParameterSpace ell→Phase→ℝ) {η : ParameterSpace ell}
    (hη : η∈doubledParameterBox a ell)
    (hf : IsPositiveProbabilityDensity (f η)) (hg : IsPositiveProbabilityDensity (g η))
    (hIf : fisherEntryIntegrable f a) (hIg : fisherEntryIntegrable g a)
    (hSf : ∀ i z,|fisherScore f a η z i|≤M)
    (hSg : ∀ i z,|fisherScore g a η z i|≤M)
    (hΔ : ∀ i z,|fisherScore f a η z i-fisherScore g a η z i|≤ε)
    (i j : Fin ell) :
    |fisherMatrix f a η i j-fisherMatrix g a η i j| ≤
      M^2*(∫ z,‖f η z-g η z‖)+2*M*ε := by
  let F (z : Phase) := fisherScore f a η z i*fisherScore f a η z j*f η z
  let G (z : Phase) := fisherScore g a η z i*fisherScore g a η z j*g η z
  have hI : Integrable (fun z=>M^2*‖f η z-g η z‖+2*M*ε*g η z) :=
    ((hf.integrable.sub hg.integrable).norm.const_mul _).add (hg.integrable.const_mul _)
  have hProd (z : Phase) : |fisherScore f a η z i*fisherScore f a η z j-
      fisherScore g a η z i*fisherScore g a η z j|≤2*M*ε := by
    generalize hf₁ : fisherScore f a η z i=A
    generalize hf₂ : fisherScore f a η z j=B
    generalize hg₁ : fisherScore g a η z i=C
    generalize hg₂ : fisherScore g a η z j=D
    rw [show A*B-C*D=A*(B-D)+(A-C)*D by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul (hf₁ ▸ hSf i z) (hf₂ ▸ hg₂ ▸ hΔ j z) (abs_nonneg _) hM
    have h₂ := mul_le_mul (hf₁ ▸ hg₁ ▸ hΔ i z) (hg₂ ▸ hSg j z) (abs_nonneg _) hε
    linarith
  have hPt (z : Phase) : ‖F z-G z‖≤M^2*‖f η z-g η z‖+2*M*ε*g η z := by
    let A := fisherScore f a η z i*fisherScore f a η z j
    let B := fisherScore g a η z i*fisherScore g a η z j
    change ‖A*f η z-B*g η z‖≤_
    rw [show A*f η z-B*g η z=A*(f η z-g η z)+(A-B)*g η z by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,Real.norm_eq_abs A]
      exact mul_le_mul_of_nonneg_right (by
        dsimp [A]
        rw [abs_mul,pow_two]
        exact mul_le_mul (hSf i z) (hSf j z) (abs_nonneg _) hM) (norm_nonneg _)
    · rw [norm_mul,Real.norm_eq_abs (A-B),Real.norm_eq_abs (g η z),abs_of_nonneg (hg.positive z).le]
      exact mul_le_mul_of_nonneg_right (hProd z) (hg.positive z).le
  change |(∫ z,F z)-(∫ z,G z)|≤_
  rw [←integral_sub (hIf η hη i j) (hIg η hη i j),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _=>norm_nonneg _) hI (Filter.Eventually.of_forall hPt)).trans_eq ?_)
  have hI₁ : Integrable (fun z=>M^2*‖f η z-g η z‖) :=
    (show Integrable (fun z=>f η z-g η z) from hf.integrable.sub hg.integrable).norm.const_mul _
  rw [integral_add hI₁ (hg.integrable.const_mul (2*M*ε)),
    integral_const_mul,integral_const_mul,hg.integral_eq_one,mul_one]

end RieszChaos.ProofsB
