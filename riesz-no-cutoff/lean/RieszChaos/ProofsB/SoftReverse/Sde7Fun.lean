module

public import RieszChaos.ProofsB.SoftReverse.Sde7Terms
public import RieszChaos.ProofsB.SoftReverse.Sde7Alg
public import RieszChaos.ProofsB.SoftReverse.Sde7M5
public import RieszChaos.ProofsB.SoftReverse.Sde6Sym

/-! # M6g: B-term bound and measurability/boundedness of the transported terms (prefix `sde7_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.E4Inc

/-- Pointwise bound on the centred inner product `⟪γ x y, L x w⟫ - ∫ ⟪γ x' y, L x' w⟫`. -/
lemma sde7_inner_bdd {ν : Measure Phase} [IsProbabilityMeasure ν] {γ L : Phase → Phase → Pos}
    {Mg b : ℝ} (hMg : 0 ≤ Mg) (hγb : ∀ x y, ‖γ x y‖ ≤ Mg) (hLb : ∀ x y, ‖L x y‖ ≤ b)
    (x y w : Phase) :
    |⟪γ x y, L x w⟫_ℝ - ∫ x', ⟪γ x' y, L x' w⟫_ℝ ∂ν| ≤ 2 * (Mg * b) := by
  have hpt : ∀ x' : Phase, |⟪γ x' y, L x' w⟫_ℝ| ≤ Mg * b := fun x' =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hγb _ _) (hLb _ _) (norm_nonneg _) hMg)
  have hI : |∫ x', ⟪γ x' y, L x' w⟫_ℝ ∂ν| ≤ Mg * b := sde7_abs_int_gen hpt
  have h1 := hpt x
  have h2 := abs_sub (⟪γ x y, L x w⟫_ℝ) (∫ x', ⟪γ x' y, L x' w⟫_ℝ ∂ν)
  linarith

/-- The B-term bound: the pair average of a symmetric centred kernel, via `sde6_sym`. -/
lemma sde7_termB {μ : Measure Phase} [IsProbabilityMeasure μ] (R : Phase → Phase → ℝ)
    (hRm : Measurable (fun p : Phase × Phase => R p.1 p.2)) {CT : ℝ}
    (hRb : ∀ a b, |R a b| ≤ CT) (hsym : ∀ a b, R a b = R b a)
    (hmean : ∀ a, ∫ b, R a b ∂μ = 0) {K₁ Q2 : ℝ} (hK₁ : 0 ≤ K₁) (hQ2 : 0 ≤ Q2)
    (hsq : ∫ z, ∫ z', (R z z') ^ 2 ∂μ ∂μ ≤ K₁ * Q2) {N : ℕ} (hN : 2 ≤ N) :
    ∫ ξ : Fin N → Phase, ((2 / (N : ℝ)) * pairKernelAverage R ξ) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (2 / (N : ℝ)) ^ 2 * (40 * (K₁ * Q2)) := by
  have hβ : Real.sqrt (K₁ * Q2) ^ 2 = K₁ * Q2 := Real.sq_sqrt (mul_nonneg hK₁ hQ2)
  have hI : Integrable (fun p : Phase × Phase => R p.1 p.2 ^ 2) (μ.prod μ) :=
    sde7_sq_int (ν := μ.prod μ) hRm (M := CT) (fun p => hRb p.1 p.2)
  have hP : ∫ p : Phase × Phase, (R p.1 p.2) ^ 2 ∂(μ.prod μ) = ∫ z, ∫ z', (R z z') ^ 2 ∂μ ∂μ :=
    integral_prod (fun p : Phase × Phase => (R p.1 p.2) ^ 2) hI
  have hs6 := sde6_sym hN μ R hRm hRb (Real.sqrt_nonneg _)
    hsym hmean (by rw [hβ, hP]; exact hsq)
  have hsq6 : ∫ z : Fin N → Phase, (sde6PKA N R z) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 40 * (K₁ * Q2) := by
    rw [← hβ]; exact hs6
  have hfun : ∀ ξ : Fin N → Phase, ((2 / (N : ℝ)) * pairKernelAverage R ξ) ^ 2
      = (2 / (N : ℝ)) ^ 2 * (sde6PKA N R ξ) ^ 2 := fun ξ => by
    unfold pairKernelAverage sde6PKA
    ring
  rw [integral_congr_ae (ae_of_all _ hfun), integral_const_mul]
  exact mul_le_mul_of_nonneg_left hsq6 (sq_nonneg _)

end RieszChaos.ProofsB
