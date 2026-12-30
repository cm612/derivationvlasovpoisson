module

public import RieszChaos.ProofsB.VarSup.GridReserve
public import RieszChaos.ProofsB.VarSup.GridSquare
public import RieszChaos.ProofsB.VarSup.GridFrame
public import RieszChaos.ProofsB.VarSup.LocalGap

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Metric Set
open scoped InnerProduct InnerProductSpace

private theorem grid_gram_quad {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ell : ℕ} (w : Fin ell → E) (v : ParameterSpace ell) :
    matrixQuad (varSupGram w) v = ‖∑ i, v i • w i‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold matrixQuad varSupGram
  rw [sum_inner]
  simp only [inner_smul_left, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    change v i * (⟪w i, w j⟫_ℝ * v j) = v j * (v i * ⟪w i, w j⟫_ℝ)
    ring)

private theorem grid_gram_evolved {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ell : ℕ} (w : Fin ell → E) (U : E →L[ℝ] E) {c C : ℝ}
    (hU : ‖U - 1‖ ≤ 1 / 2)
    (h : matrixSpectralBounds c C (varSupGram w)) :
    matrixSpectralBounds (c / 4) (9 * C / 4) (varSupGram (fun i => U (w i))) := by
  have hstep (x : E) : ‖x‖ / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ (3 / 2)*‖x‖ := by
    have he : ‖U x-x‖ ≤ (1 / 2)*‖x‖ := by
      have H := (U-1).le_opNorm x
      change ‖U x-x‖ ≤ ‖U-1‖*‖x‖ at H
      exact H.trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
    have h₁ := norm_sub_le (U x) (U x-x)
    rw [sub_sub_cancel] at h₁
    have h₂ := norm_add_le (U x-x) x
    rw [sub_add_cancel] at h₂
    exact ⟨by linarith, by linarith⟩
  have hcomp (v : ParameterSpace ell) :
      (c / 4)*(∑ i, (v i)^2) ≤ ‖∑ i, v i • U (w i)‖^2 ∧
      ‖∑ i, v i • U (w i)‖^2 ≤ (9 * C / 4)*(∑ i, (v i)^2) := by
    have hlo := h.1 v
    have hup := h.2 v
    rw [matrixQuad_smul_one, grid_gram_quad w] at hlo hup
    let x := ∑ i, v i • w i
    have hx : (∑ i, v i • U (w i)) = U x := by simp only [x, map_sum, map_smul]
    rw [hx]
    obtain ⟨hs,hs'⟩ := hstep x
    have H₁ := pow_le_pow_left₀ (by positivity : 0 ≤ ‖x‖ / 2) hs 2
    have H₂ := pow_le_pow_left₀ (norm_nonneg _) hs' 2
    change c*(∑ i, (v i)^2) ≤ ‖x‖^2 at hlo
    change ‖x‖^2 ≤ C*(∑ i, (v i)^2) at hup
    constructor <;> nlinarith only [hlo, hup, H₁, H₂]
  constructor
  · intro v
    rw [matrixQuad_smul_one, grid_gram_quad]
    exact (hcomp v).1
  · intro v
    rw [matrixQuad_smul_one, grid_gram_quad]
    exact (hcomp v).2

set_option maxHeartbeats 100000 in
/-- The centred grid Gram bounds persist under a short evolution in operator norm. -/
theorem varSup_grid_spectral {f : ℝ → Phase → ℝ} [IsProbabilityMeasure (vlasovMeasure f 0)]
    {m : ℕ} (hm : 1 ≤ m) {c F : ℝ} (hc : 0 < c) (hF : 0 < F)
    (hlow : ∀ z ∈ closedBall (0 : Phase) (2 * 10 + 7), c ≤ f 0 z) (hu : ∀ z, f 0 z ≤ F)
    (U : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) (hU : ‖U - 1‖ ≤ 1 / 2) :
    let v := varSupGridLp (vlasovMeasure f 0) m
    let a := c * ((1 / 2 : ℝ) ^ 3 * varSupW) ^ 2 * (c * varSupW ^ 2 / 4096)
    let b := F * varSupW ^ 2
    matrixSpectralBounds a b (varSupGram v) ∧
      matrixSpectralBounds (a / 4) (9 * b / 4) (varSupGram (fun i => U (v i))) := by
  dsimp only
  have hlow' : ∀ z ∈ closedBall (0 : Phase) (2 * 10 + 5), c ≤ f 0 z :=
    fun z hz => hlow z (closedBall_subset_closedBall (by norm_num) hz)
  have hsq := varSup_grid_square hm hc hF hlow' hu
  have hsq_pos : 0 < c * varSupW ^ 2 / 4096 := by
    have := varSupW_pos
    positivity
  have hreserve := varSup_grid_reserve hm hc hlow (fun i => hsq_pos.trans_le (hsq i).1)
  have hr : 1 - c * ((1 / 2 : ℝ) ^ 3 * varSupW) ^ 2 ≤ 1 :=
    sub_le_self _ (mul_nonneg hc.le (sq_nonneg _))
  have hframe := varSup_grid_frame hm _ _ _ hsq_pos hr
    (fun i => (hsq i).1) (fun i => (hsq i).2) hreserve
  rw [sub_sub_cancel] at hframe
  exact ⟨hframe, grid_gram_evolved _ U hU hframe⟩

end RieszChaos.ProofsB
