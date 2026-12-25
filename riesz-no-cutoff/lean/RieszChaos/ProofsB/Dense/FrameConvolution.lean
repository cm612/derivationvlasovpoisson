module

public import RieszChaos.ProofsB.Dense.KineticMapConvolution
public import RieszChaos.ProofsB.Dense.RelativePosition

/-! # The actual Vlasov relative-position convolution on a short interval -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped NNReal ENNReal

private theorem dense_frame_convolution_of_error {τ : ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hτ₁ : τ ≤ 1) (herr : ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ x y v w : Pos,
      ‖(Φ t s (x,v)).1 - (Φ t s (y,w)).1 - ((x-y)+(t-s) • (v-w))‖ ≤
        |t-s| * max ‖x-y‖ ‖v-w‖ / 8) :
    ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ (y v w : Pos) (d : ℝ), 0 < d →
      (∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ t s (y+z,v)).1-(Φ t s (y,w)).1‖)^2)⁻¹)) ≤
        ENNReal.ofReal (648*Real.pi/(d+|t-s| *‖v-w‖)) := by
  intro s hs t ht y v w d hd
  have hspan : |t-s| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
  let D (z : Pos) := (Φ t s (y+z,v)).1-(Φ t s (y,w)).1-z
  let V := (t-s) • (v-w)
  have hD (z : Pos) : ‖D z-V‖ ≤ (‖z‖+‖V‖)/4 := by
    have h := herr s hs t ht (y+z) y v w
    rw [show y+z-y=z by abel] at h
    have he : D z - V = (Φ t s (y+z,v)).1 - (Φ t s (y,w)).1 - (z+(t-s) • (v-w)) := by
      dsimp [D,V]
      abel
    rw [he]
    refine h.trans ?_
    dsimp [V]
    rw [norm_smul, Real.norm_eq_abs]
    have hineq : |t-s| * max ‖z‖ ‖v-w‖ ≤ ‖z‖ + |t-s| * ‖v-w‖ := by
      rw [mul_max_of_nonneg _ _ (abs_nonneg _)]
      refine max_le ?_ ?_
      · linarith [mul_le_of_le_one_left (norm_nonneg z) hspan,
          mul_nonneg (abs_nonneg (t-s)) (norm_nonneg (v-w))]
      · linarith [norm_nonneg z]
    linarith [norm_nonneg z, mul_nonneg (abs_nonneg (t-s)) (norm_nonneg (v-w))]
  have hLip : LipschitzWith (1/2 : ℝ≥0) D := by
    apply LipschitzWith.of_dist_le_mul
    intro z z'
    rw [dist_eq_norm,dist_eq_norm]
    have he : D z-D z' = (Φ t s (y+z,v)).1-(Φ t s (y+z',v)).1-(z-z') := by
      dsimp [D]
      abel
    rw [he]
    have h := herr s hs t ht (y+z) (y+z') v v
    rw [show y+z-(y+z') = z-z' by abel, sub_self v, smul_zero, add_zero,
      norm_zero, max_eq_left (norm_nonneg _)] at h
    norm_num
    have hh : |t-s| * ‖z-z'‖ ≤ ‖z-z'‖ := mul_le_of_le_one_left (norm_nonneg _) hspan
    have hz : 0 ≤ ‖z-z'‖ := norm_nonneg _
    exact h.trans (by linarith)
  have H := RieszChaos.Proofs.dense_kinetic_map_convolution D V hLip d hd hD
  have he (z : Pos) : z+D z = (Φ t s (y+z,v)).1-(Φ t s (y,w)).1 := by
    dsimp [D]
    abel
  simp only [he, V, norm_smul, Real.norm_eq_abs] at H
  exact H


/-- The double Coulomb convolution on the explicit common interval
determined by the common Lipschitz bound of the fields. -/
theorem dense_frame_two_time_convolution_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T) (hΦ : IsVlasovFrame α T f Φ)
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖rieszField α f t z.1-rieszField α f t z'.1‖ ≤ L*phaseDist z z') :
    let τ := denseFrameHorizon T L
    ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ (y v w : Pos) (d : ℝ), 0 < d →
      (∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ t s (y+z,v)).1-(Φ t s (y,w)).1‖)^2)⁻¹)) ≤
        ENNReal.ofReal (648*Real.pi/(d+|t-s| *‖v-w‖)) := by
  obtain ⟨_,_,hτ₁,herr⟩ := dense_frame_relative_position_error_uniform hT hΦ L hL hlip
  exact dense_frame_convolution_of_error hτ₁ herr

/-- The same-velocity two-time convolution for an actual Vlasov frame.
No inverse-map or Jacobian assumption is needed beyond the base-profile
Lipschitz field: it yields bounded compression in the initial position. -/
theorem dense_frame_two_time_convolution {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧
      ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ (y v w : Pos) (d : ℝ), 0 < d →
      (∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ t s (y+z,v)).1-(Φ t s (y,w)).1‖)^2)⁻¹)) ≤
        ENNReal.ofReal (648*Real.pi/(d+|t-s| *‖v-w‖)) := by
  obtain ⟨τ,hτ,hτT,hτ₁,herr⟩ := dense_frame_relative_position_error hf hΦ
  exact ⟨τ,hτ,hτT,dense_frame_convolution_of_error hτ₁ herr⟩

end RieszChaos.ProofsB
