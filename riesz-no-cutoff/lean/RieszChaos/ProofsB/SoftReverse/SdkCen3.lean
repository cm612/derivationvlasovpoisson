module

public import RieszChaos.ProofsB.SoftReverse.SdkCen2

/-! # Centring of `sdyW` (prefix `sdk_`): fixed time, transport along the flow, and the final statement -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- The regularised linearised kernel is separately centred under the density at a fixed time. -/
lemma sdk_lin_centred {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure g t) (regularisedLinearisedKernel 2 χ d g t) := by
  have hd := hD.d_pos
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hKm := pr_regKernel_measurable (α := 2) hD.cutoff hd
  have hKb : ∀ y, ‖regularisedKernel 2 χ d y‖ ≤ C * (1 / d ^ 2) := fun y =>
    (hD.ker y).trans (mul_le_mul_of_nonneg_left (sdk_E_le hd y) hC0)
  have hM0 : 0 ≤ C * (1 / d ^ 2) := by positivity
  have hint : ∀ t ∈ softTimeInterval T, Integrable (g t) (volume : Measure Phase) :=
    fun t ht => hD.classical.integrable t ht
  have hnn : ∀ z : Phase, 0 ≤ g t z := fun z => (hD.pos t ht z).le
  have hEc : ∀ x : Pos, ContinuousAt (regularisedRieszField 2 χ d g t) x := fun x =>
    (sun_field_hasFDerivAt hD.regularity hD.cutoff hd ht (hint t ht) hnn x).differentiableAt.continuousAt
  have hEm : Measurable (regularisedRieszField 2 χ d g t) :=
    (continuous_iff_continuousAt.2 hEc).measurable
  have hEb : ∀ x, ‖regularisedRieszField 2 χ d g t x‖ ≤ C := fun x => hD.field t ht x
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · show ∫ z' : Phase, ⟪velocityScore g t z,
        regularisedKernel 2 χ d (z.1 - z'.1) -
          ∫ y : Pos, spatialDensity g t y • regularisedKernel 2 χ d (z.1 - y)⟫_ℝ
        ∂(vlasovMeasure g t) = 0
    rw [integral_inner (sdk_mean_integrable hD ht hKm hKb z.1),
      sdk_mean_second_bounded hD ht hKm hKb z.1, inner_zero_right]
  · show ∫ z : Phase, ⟪velocityScore g t z,
        regularisedKernel 2 χ d (z.1 - z'.1) - regularisedRieszField 2 χ d g t z.1⟫_ℝ
        ∂(vlasovMeasure g t) = 0
    have hGm : Measurable (fun x : Pos =>
        regularisedKernel 2 χ d (x - z'.1) - regularisedRieszField 2 χ d g t x) :=
      (hKm.comp (measurable_id.sub_const _)).sub hEm
    have hGb : ∀ x : Pos, ‖regularisedKernel 2 χ d (x - z'.1) -
        regularisedRieszField 2 χ d g t x‖ ≤ C * (1 / d ^ 2) + C := fun x =>
      (norm_sub_le _ _).trans (add_le_add (hKb _) (hEb x))
    exact sdk_velocity_centring hD ht hGm (pr_bounded_weight_integrable hGm hGb)

/-- Transport of a separately centred kernel along the characteristics. -/
lemma sdk_transport {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : sun_KernelSoftVlasovFrameOn K T0 g Φ) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0)
    (L : Phase → Phase → ℝ) (hL : IsSeparatelyCentredKernel (vlasovMeasure g t) L) :
    IsSeparatelyCentredKernel (vlasovMeasure g 0) (fun z z' => L (Φ t 0 z) (Φ t 0 z')) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hid := hΦ.identity
  have hcomp := hΦ.composition
  have hleft : ∀ z, Φ 0 t (Φ t 0 z) = z := fun z => by
    rw [hcomp 0 h0 t ht 0 h0 z, hid 0 h0 z]
  have hright : ∀ w, Φ t 0 (Φ 0 t w) = w := fun w => by
    rw [hcomp t ht 0 h0 t ht w, hid t ht w]
  have hrange : Set.range (Φ t 0) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨Φ 0 t w, hright w⟩
  have emb : MeasurableEmbedding (Φ t 0) :=
    MeasurableEmbedding.of_measurable_inverse (hΦ.pushes_measure t ht).measurable
      (by rw [hrange]; exact MeasurableSet.univ)
      (hΦ.pushes_measure_backward t ht).measurable hleft
  have hpm := hΦ.pushes_measure t ht
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · show ∫ z', L (Φ t 0 z) (Φ t 0 z') ∂(vlasovMeasure g 0) = 0
    have e : ∫ x, L (Φ t 0 z) (Φ t 0 x) ∂(vlasovMeasure g 0) =
        ∫ y, L (Φ t 0 z) y ∂(vlasovMeasure g t) :=
      hpm.integral_comp emb (fun w => L (Φ t 0 z) w)
    rw [e]
    exact hL.1 (Φ t 0 z)
  · show ∫ z, L (Φ t 0 z) (Φ t 0 z') ∂(vlasovMeasure g 0) = 0
    have e : ∫ x, L (Φ t 0 x) (Φ t 0 z') ∂(vlasovMeasure g 0) =
        ∫ y, L y (Φ t 0 z') ∂(vlasovMeasure g t) :=
      hpm.integral_comp emb (fun w => L w (Φ t 0 z'))
    rw [e]
    exact hL.2 (Φ t 0 z')

/-- Centring of `sdyW` in both marks, for every `s ∈ [0,T]`. -/
theorem sdk_centred (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      SdyData C d T χ g Φ → ∀ s ∈ softTimeInterval T,
        IsSeparatelyCentredKernel (vlasovMeasure g 0) (sdyW χ d g Φ s) := by
  refine ⟨0, le_rfl, fun d T χ g Φ hD s hs => ?_⟩
  exact sdk_transport hD.frame hD.T_pos hs (regularisedLinearisedKernel 2 χ d g s)
    (sdk_lin_centred hD hs)

end RieszChaos.ProofsB
