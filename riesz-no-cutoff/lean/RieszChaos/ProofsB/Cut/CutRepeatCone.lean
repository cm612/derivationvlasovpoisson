module

public import RieszChaos.ProofsB.Cut.CutRepeatDuration

@[expose] public section

namespace RieszChaos.ProofsB

open Set
open scoped InnerProductSpace

/-- A relative velocity that stays within half the reference speed of a
fixed vector has a uniform positive direction of motion. The directional
stability is the input to be supplied by the prediction estimates. -/
theorem cut_repeat_cone_progress {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X V : ℝ → E} {h : ℝ} {v₀ : E} (hv₀ : v₀ ≠ 0)
    (hX : ∀ u ∈ Icc 0 h, HasDerivAt X (V u) u)
    (hV : ∀ u ∈ Icc 0 h, ‖V u - v₀‖ ≤ ‖v₀‖ / 2) :
    ∃ e : E, ‖e‖ ≤ 1 ∧
      ∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h, u ≤ v →
        (‖v₀‖ / 2) * (v - u) ≤ ⟪X v, e⟫_ℝ - ⟪X u, e⟫_ℝ := by
  let A := ‖v₀‖
  have hA : 0 < A := norm_pos_iff.mpr hv₀
  let e := A⁻¹ • v₀
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
    exact inv_mul_cancel₀ hA.ne'
  have hinner : ⟪v₀, e⟫_ℝ = A := by
    dsimp [e]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    change A⁻¹ * A ^ 2 = A
    field_simp
  refine ⟨e, he.le, cut_repeat_progress e hX ?_⟩
  intro u hu
  have hb : |⟪V u - v₀, e⟫_ℝ| ≤ A / 2 := calc
    _ ≤ ‖V u - v₀‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := by rw [he, mul_one]; exact hV u hu
  rw [inner_sub_left, hinner] at hb
  exact by linarith [(abs_le.mp hb).1]

end RieszChaos.ProofsB
