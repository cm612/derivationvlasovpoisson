module
public import RieszChaos.ProofsB.SoftUniform.T5bMain
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Clean field comparison: the regularised Riesz field of `fd N` and the
exact Riesz field of `f` differ by `O(d_N)` uniformly in `N ≥ 1`, `t ∈ [0,T0]`
and `x`, with the weighted-C¹ bound `sun_T5b_weightedC1_profile` discharged. -/
theorem sun_field_diff_clean (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds)
    (hσ0 : 0 < σ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ},
        SoftSetup σ T0 χ B f fd → ∀ N : ℕ, 1 ≤ N →
          ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
            ‖kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) t x -
              kernelRieszField (rieszKernel 2) f t x‖ ≤
              C * softCutoffScale σ N := by
  obtain ⟨Cw, hCw0, hW⟩ := sun_T5b_weightedC1_profile σ T0 χ B hσ0 hT0 hχ
  obtain ⟨Cf, hCf0, hF⟩ := sun_field_diff_bounds σ T0 χ B
  refine ⟨Cf * (1 + Cw), mul_nonneg hCf0 (by positivity), ?_⟩
  intro f fd h N hN t ht x
  let d : ℝ := softCutoffScale σ N
  have hd0 : 0 ≤ d := softCutoffScale_nonneg σ N
  have hM0 : 0 ≤ Cw * d := mul_nonneg hCw0 hd0
  have h0 : ∀ z : Phase, japaneseBracket z ^ 12 * |fd N t z - f t z| ≤ Cw * d := by
    intro z
    have hz := hW h N hN t ht z
    have hWz0 : 0 ≤ japaneseBracket z ^ 12 := by positivity
    calc japaneseBracket z ^ 12 * |fd N t z - f t z|
        ≤ japaneseBracket z ^ 12 *
            (|fd N t z - f t z| + ‖fderiv ℝ (fd N t) z - fderiv ℝ (f t) z‖) := by
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hWz0
      _ ≤ Cw * d := hz
  have h1 : ∀ z : Phase,
      japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N t) z - fderiv ℝ (f t) z‖ ≤ Cw * d := by
    intro z
    have hz := hW h N hN t ht z
    have hWz0 : 0 ≤ japaneseBracket z ^ 12 := by positivity
    calc japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N t) z - fderiv ℝ (f t) z‖
        ≤ japaneseBracket z ^ 12 *
            (|fd N t z - f t z| + ‖fderiv ℝ (fd N t) z - fderiv ℝ (f t) z‖) := by
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hWz0
      _ ≤ Cw * d := hz
  have hx := (hF h N hN ht hM0 hM0 h0 h1).1 x
  calc ‖kernelRieszField (regularisedKernel 2 χ d) (fd N) t x -
        kernelRieszField (rieszKernel 2) f t x‖
      ≤ Cf * (d + Cw * d) := hx
    _ = Cf * (1 + Cw) * d := by ring

/-- The exact limiting field is Lipschitz in position with constant
`B.field_lipschitz`, with the phase distance reduced to the position distance. -/
lemma sun_exact_field_lip_pos {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (x y : Pos) :
    ‖kernelRieszField (rieszKernel 2) f t x - kernelRieszField (rieszKernel 2) f t y‖ ≤
      B.field_lipschitz * ‖x - y‖ := by
  have h1 := h.limiting.field_lipschitz t ht ((x, (0 : Pos)) : Phase) ((y, (0 : Pos)) : Phase)
  simpa [svb_phaseDist_same_vel, position] using h1

end RieszChaos.ProofsB.SoftUniform
