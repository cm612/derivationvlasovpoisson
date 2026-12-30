module

public import RieszChaos.ProofsB.SoftReverse.RvsGauEig

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Coordinates of a quadratic form in an orthonormal eigenbasis. -/
lemma rvs_coord_quad {m : ℕ} (S : RvsV m →ₗ[ℝ] RvsV m) (b : OrthonormalBasis (Fin m) ℝ (RvsV m))
    (mu : Fin m → ℝ) (hS : ∀ i, S (b i) = mu i • b i) (w : RvsV m) :
    ⟪w, S w⟫ = ∑ i, mu i * ⟪w, b i⟫ ^ 2 := by
  have h := rvs_eig_quad b S mu hS (fun i => ⟪b i, w⟫)
  have hw : ∑ i, ⟪b i, w⟫ • b i = w := b.sum_repr' w
  simp only [hw] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]

/-- Scalar identity behind `rvs_gauss_cond`, one eigenvalue at a time. -/
lemma rvs_cond_scalar (p lam s a : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : -1 < lam)
    (hs : s ^ 2 = p * (1 - p)) :
    (1 + lam) ^ (1 / 2 : ℝ) * (rexp (-(p / 2) * (lam * a ^ 2))
        * ((1 + (1 - p) * lam) ^ (-(1 / 2) : ℝ)
          * rexp ((-s * (lam * a)) ^ 2 / (2 * (1 + (1 - p) * lam)))))
      = (1 + p * lam / (1 + (1 - p) * lam)) ^ (1 / 2 : ℝ)
          * rexp (-(1 / 2) * ((p * lam / (1 + (1 - p) * lam)) * a ^ 2)) := by
  have hD : 0 < 1 + (1 - p) * lam := by
    nlinarith [mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ 1 + lam),
      mul_nonneg (sub_nonneg.2 hp1) (by linarith : (0 : ℝ) ≤ 1 + lam)]
  have hL : (0 : ℝ) < 1 + lam := by linarith
  have hD0 : 1 + (1 - p) * lam ≠ 0 := hD.ne'
  have hmu : 1 + p * lam / (1 + (1 - p) * lam) = (1 + lam) / (1 + (1 - p) * lam) := by
    rw [eq_div_iff hD0, add_mul, div_mul_cancel₀ _ hD0]
    ring
  rw [hmu, Real.div_rpow hL.le hD.le]
  have hneg : (1 + (1 - p) * lam) ^ (-(1 / 2) : ℝ) = ((1 + (1 - p) * lam) ^ (1 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg hD.le _
  rw [hneg]
  have hexp : rexp (-(p / 2) * (lam * a ^ 2))
        * rexp ((-s * (lam * a)) ^ 2 / (2 * (1 + (1 - p) * lam)))
      = rexp (-(1 / 2) * ((p * lam / (1 + (1 - p) * lam)) * a ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    have hs' : (-s * (lam * a)) ^ 2 = s ^ 2 * (lam * a) ^ 2 := by ring
    rw [hs', hs]
    have hu : (1 + (1 - p) * lam) * (1 + (1 - p) * lam)⁻¹ = 1 := mul_inv_cancel₀ hD0
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (p * lam * a ^ 2 / 2) * hu
  rw [← hexp]
  ring

end RieszChaos.ProofsB
