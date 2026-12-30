module

public import RieszChaos.Information.PosteriorDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Uniform frame bounds persist under a short linearised evolution -/

@[expose] public section
namespace RieszChaos
open scoped InnerProduct InnerProductSpace

private theorem infoGram_hilbert_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ell : ℕ} (w : Fin ell → E) (v : ParameterSpace ell) :
    matrixQuad (fun i j => ⟪w i,w j⟫_ℝ) v = ‖∑ i, v i • w i‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold matrixQuad
  rw [sum_inner]
  simp only [inner_smul_left, star_trivial, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by
    change v i * (⟪w i,w j⟫_ℝ * v j) = v j * (v i * ⟪w i,w j⟫_ℝ)
    ring)

theorem infoGram_common_frame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ell : ℕ} (w : Fin ell → E) (U : E →L[ℝ] E) {c C : ℝ}
    (hU : ‖U - 1‖ ≤ 1/2)
    (h : matrixSpectralBounds c C (fun i j => ⟪w i,w j⟫_ℝ)) :
    matrixSpectralBounds (c/4) (9*C/4) (fun i j => ⟪U (w i),U (w j)⟫_ℝ) := by
  have hstep (x : E) : ‖x‖/2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ (3/2)*‖x‖ := by
    have he : ‖U x-x‖ ≤ (1/2)*‖x‖ := by
      have H := (U-1).le_opNorm x
      change ‖U x-x‖ ≤ ‖U-1‖*‖x‖ at H
      exact H.trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
    have h₁ := norm_sub_le (U x) (U x-x)
    rw [sub_sub_cancel] at h₁
    have h₂ := norm_add_le (U x-x) x
    rw [sub_add_cancel] at h₂
    exact ⟨by linarith,by linarith⟩
  have hcomp (v : ParameterSpace ell) :
      (c/4)*(∑ i, (v i)^2) ≤ ‖∑ i, v i • U (w i)‖^2 ∧
      ‖∑ i, v i • U (w i)‖^2 ≤ (9*C/4)*(∑ i, (v i)^2) := by
    have hlo := h.1 v
    have hup := h.2 v
    rw [matrixQuad_smul_one, infoGram_hilbert_quad w] at hlo hup
    let x := ∑ i, v i • w i
    have hx : (∑ i, v i • U (w i)) = U x := by simp only [x, map_sum, map_smul]
    rw [hx]
    obtain ⟨hs,hs'⟩ := hstep x
    have H₁ := pow_le_pow_left₀ (by positivity : 0 ≤ ‖x‖/2) hs 2
    have H₂ := pow_le_pow_left₀ (norm_nonneg _) hs' 2
    change c*(∑ i, (v i)^2) ≤ ‖x‖^2 at hlo
    change ‖x‖^2 ≤ C*(∑ i, (v i)^2) at hup
    constructor <;> nlinarith only [hlo,hup,H₁,H₂]
  constructor
  · intro v
    rw [matrixQuad_smul_one,infoGram_hilbert_quad]
    exact (hcomp v).1
  · intro v
    rw [matrixQuad_smul_one,infoGram_hilbert_quad]
    exact (hcomp v).2

end RieszChaos
