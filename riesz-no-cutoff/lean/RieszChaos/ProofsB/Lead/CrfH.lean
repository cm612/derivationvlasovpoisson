module

public import RieszChaos.ProofsB.Lead.CrfG
public import RieszChaos.ProofsB.Lead.TnsFinal

@[expose] public section
open MeasureTheory Set Filter Topology RieszChaos
open scoped ENNReal InnerProduct InnerProductSpace RealInnerProductSpace
namespace RieszChaos.ProofsB

lemma crf_inner_proj (w x : Pos) :
    ⟪softPerpProjection w x, x⟫_ℝ = ‖softPerpProjection w x‖ ^ 2 := by
  have hx : x = softPerpProjection w x + ((‖w‖ ^ 2)⁻¹ * ⟪w, x⟫_ℝ) • w := by
    rw [softPerpProjection_apply]; abel
  calc ⟪softPerpProjection w x, x⟫_ℝ
      = ⟪softPerpProjection w x, softPerpProjection w x + ((‖w‖ ^ 2)⁻¹ * ⟪w, x⟫_ℝ) • w⟫_ℝ := by
        rw [← hx]
    _ = ‖softPerpProjection w x‖ ^ 2 := by
        rw [inner_add_right, real_inner_smul_right, inner_softPerpProjection_right, mul_zero,
          add_zero, real_inner_self_eq_norm_sq]

lemma crf_tensor_landau (q a : Pos) (hq : q ≠ 0) (c : ℝ) :
    ∫ y : Pos, c * (⟪a, rieszKernel 2 y⟫_ℝ * ⟪a, rieszKernel 2 (y + q)⟫_ℝ)
      = 2 * Real.pi * (c * (‖softPerpProjection q a‖ ^ 2 / ‖q‖)) := by
  rw [integral_const_mul, (lead_tensor_integral q a a hq).2, crf_inner_proj]
  ring

lemma crf_slice_value {f : ℝ → Phase → ℝ} (r : ℝ) (x v w : Pos) (hvw : v ≠ w) :
    ∫ y : Pos, crsFree f r ((x, v), (w, y))
      = 2 * Real.pi * landauIntegrand f r x v w := by
  have hq : v - w ≠ 0 := sub_ne_zero.2 hvw
  have key := crf_tensor_landau (v - w)
    (velocityScore f r (x, v) - velocityScore f r (x, w)) hq (f r (x, v) * f r (x, w))
  have hfun : (∫ y : Pos, crsFree f r ((x, v), (w, y))) =
      ∫ y : Pos, f r (x, v) * f r (x, w) *
        (⟪velocityScore f r (x, v) - velocityScore f r (x, w), rieszKernel 2 y⟫_ℝ *
          ⟪velocityScore f r (x, v) - velocityScore f r (x, w), rieszKernel 2 (y + (v - w))⟫_ℝ) :=
    rfl
  rw [hfun, key]
  unfold landauIntegrand
  ring

lemma crf_slice_w {f : ℝ → Phase → ℝ} (r : ℝ) (x v : Pos) :
    ∫ w : Pos, ∫ y : Pos, crsFree f r ((x, v), (w, y))
      = 2 * Real.pi * ∫ w : Pos, landauIntegrand f r x v w := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ w ∂(volume : Measure Pos), w ≠ v := by
    rw [ae_iff]
    simpa using measure_singleton v
  filter_upwards [hae] with w hw
  exact crf_slice_value r x v w (Ne.symm hw)

/-- Fubini on `CrsVar` with the inner `y`-integral replaced by its value. -/
lemma crf_fubini_gen {G : CrsVar → ℝ} (hG : Integrable G) (L : Pos → Pos → Pos → ℝ)
    (hslice : ∀ x v : Pos, ∫ w : Pos, ∫ y : Pos, G ((x, v), (w, y))
      = 2 * Real.pi * ∫ w : Pos, L x v w) :
    ∫ p, G p = 2 * Real.pi * ∫ x : Pos, ∫ v : Pos, ∫ w : Pos, L x v w := by
  have hG' : Integrable G (volume.prod volume) := hG
  have h1 : ∫ p, G p = ∫ u : Phase, ∫ q : Phase, G (u, q) := integral_prod G hG'
  have hGu : Integrable (fun u : Phase => ∫ q : Phase, G (u, q)) := hG'.integral_prod_left
  have h2 : (fun u : Phase => ∫ q : Phase, G (u, q)) =ᵐ[volume]
      (fun u : Phase => 2 * Real.pi * ∫ w : Pos, L u.1 u.2 w) := by
    filter_upwards [hG'.prod_right_ae] with u hu
    have e := integral_prod (fun q : Phase => G (u, q)) hu
    exact e.trans (hslice u.1 u.2)
  have h3 : ∫ u : Phase, ∫ q : Phase, G (u, q)
      = ∫ u : Phase, 2 * Real.pi * ∫ w : Pos, L u.1 u.2 w := integral_congr_ae h2
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hK : Integrable (fun u : Phase => ∫ w : Pos, L u.1 u.2 w) := by
    refine (hGu.const_mul (2 * Real.pi)⁻¹).congr ?_
    filter_upwards [h2] with u hu
    show (2 * Real.pi)⁻¹ * (∫ q : Phase, G (u, q)) = ∫ w : Pos, L u.1 u.2 w
    rw [hu, inv_mul_cancel_left₀ hpi]
  have h4 : ∫ u : Phase, (∫ w : Pos, L u.1 u.2 w) = ∫ x : Pos, ∫ v : Pos, ∫ w : Pos, L x v w :=
    integral_prod (fun u : Phase => ∫ w : Pos, L u.1 u.2 w) hK
  calc ∫ p, G p = ∫ u : Phase, ∫ q : Phase, G (u, q) := h1
    _ = ∫ u : Phase, 2 * Real.pi * ∫ w : Pos, L u.1 u.2 w := h3
    _ = 2 * Real.pi * ∫ u : Phase, ∫ w : Pos, L u.1 u.2 w := integral_const_mul _ _
    _ = 2 * Real.pi * ∫ x : Pos, ∫ v : Pos, ∫ w : Pos, L x v w := by rw [h4]

theorem crf_free_value {f : ℝ → Phase → ℝ} {r : ℝ} (hG : Integrable (crsFree f r)) :
    ∫ p, crsFree f r p = 2 * Real.pi * landauCoefficient f r :=
  crf_fubini_gen hG (landauIntegrand f r) (fun x v => crf_slice_w r x v)

end RieszChaos.ProofsB
