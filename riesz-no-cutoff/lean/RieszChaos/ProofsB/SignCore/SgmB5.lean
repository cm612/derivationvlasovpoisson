module

public import RieszChaos.ProofsB.SignCore.SgmB4

/-! A4 part 3: components of the cut kernel and the algebra of the product. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos.ProofsB

lemma sgmb_inner3 (u v : Pos) : ⟪u, v⟫_ℝ = ∑ k : Fin 3, u k * v k := by
  simp [PiLp.inner_apply, mul_comm]

lemma sgmb_force_neg (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (Y : Pos) :
    predictionForce α χ row N (-Y) = -predictionForce α χ row N Y := by
  unfold predictionForce rieszKernel
  by_cases hY : Y = 0
  · simp [hY]
  · simp [hY, norm_neg, smul_neg]

lemma sgmb_inner_neg (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (A B P Q : Pos) :
    ⟪A - B, predictionForce α χ row N (P - Q)⟫_ℝ =
      ∑ k : Fin 3, (-(predictionForce α χ row N (Q - P) k)) * (A k - B k) := by
  rw [← neg_sub Q P, sgmb_force_neg, sgmb_inner3]
  apply Finset.sum_congr rfl
  intro k _
  simp only [PiLp.sub_apply, PiLp.neg_apply]
  ring

lemma sgmb_alg {r : ℕ} (b : ℝ) (hb : b ≠ 0) (F V c : Fin r → ℝ) :
    (∏ e, (-(F e) * V e)) * ∏ e, c e =
      (b⁻¹) ^ r * ((∏ e, (-(b * F e) * c e)) * ∏ e, V e) := by
  have h1 : ∏ e, (-(b * F e) * c e) = b ^ r * ∏ e, (-(F e) * c e) := by
    have hh : ∀ e, (-(b * F e) * c e) = b * (-(F e) * c e) := fun e => by ring
    simp only [hh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have h2 : (∏ e, (-(F e) * V e)) * ∏ e, c e = (∏ e, (-(F e) * c e)) * ∏ e, V e := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun e _ => by ring)
  rw [h1, h2]
  have hbr : (b⁻¹) ^ r * b ^ r = 1 := by rw [← mul_pow, inv_mul_cancel₀ hb, one_pow]
  linear_combination (-((∏ e, (-(F e) * c e)) * ∏ e, V e)) * hbr

end RieszChaos.ProofsB
