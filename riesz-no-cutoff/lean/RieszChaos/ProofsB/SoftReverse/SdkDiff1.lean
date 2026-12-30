module

public import RieszChaos.ProofsB.SoftReverse.SdkBound
public import RieszChaos.Proofs.RegKernelVelocity

/-! # Differentiability and phase derivative bounds of `sdyW` (prefix `sdk_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- Derivative of a real inner product: norm bound. -/
lemma sdk_inner_fderiv_le {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : X → E} {f' g' : X →L[ℝ] E} {x : X}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    ‖fderiv ℝ (fun t => ⟪f t, g t⟫_ℝ) x‖ ≤ ‖g x‖ * ‖f'‖ + ‖f x‖ * ‖g'‖ := by
  rw [(HasFDerivAt.inner ℝ hf hg).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
  have h1 : ‖⟪f x, g' v⟫_ℝ‖ ≤ ‖f x‖ * (‖g'‖ * ‖v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (g'.le_opNorm v) (norm_nonneg _))
  have h2 : ‖⟪f' v, g x⟫_ℝ‖ ≤ (‖f'‖ * ‖v‖) * ‖g x‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (f'.le_opNorm v) (norm_nonneg _))
  calc ‖⟪f x, g' v⟫_ℝ + ⟪f' v, g x⟫_ℝ‖ ≤ ‖⟪f x, g' v⟫_ℝ‖ + ‖⟪f' v, g x⟫_ℝ‖ := norm_add_le _ _
    _ ≤ (‖g x‖ * ‖f'‖ + ‖f x‖ * ‖g'‖) * ‖v‖ := by nlinarith

/-- A Lipschitz map has phase derivative norm at most its constant. -/
lemma sdk_fderiv_le_of_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x y : E, dist (f x) (f y) ≤ K * dist x y) (x : E) :
    ‖fderiv ℝ f x‖ ≤ K := by
  have hL : LipschitzWith K.toNNReal f := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ hK]
    exact h x y
  have := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hL
  rwa [Real.coe_toNNReal _ hK] at this

/-- Distance in the product is at least the distance of the first components. -/
lemma sdk_dist_fst_le (q q' : Phase × Phase) : dist q.1 q'.1 ≤ dist q q' :=
  by rw [Prod.dist_eq]; exact le_max_left _ _

/-- `E₂ ≤ E₃ + 1`. -/
lemma sdk_E2_le_E3 {d : ℝ} (hd : 0 < d) (x : Pos) : sdyE 2 d x ≤ sdyE 3 d x + 1 := by
  unfold sdyE
  have hm : d ≤ max ‖x‖ d := le_max_right _ _
  have hp : 0 < max ‖x‖ d := lt_of_lt_of_le hd hm
  rcases le_total (max ‖x‖ d) 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hp h (show (-3 : ℝ) ≤ -2 by norm_num)
    have := Real.rpow_nonneg hp.le (-3 : ℝ)
    linarith
  · have := Real.rpow_le_one_of_one_le_of_nonpos h (show (-2 : ℝ) ≤ 0 by norm_num)
    have := Real.rpow_nonneg hp.le (-3 : ℝ)
    linarith

/-- The flow at time `s` (to time `0`) is `C¹` in the marks. -/
lemma sdk_flow_contDiff {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    ContDiff ℝ 1 (fun z : Phase => Φ s 0 z) := by
  have hmap : ContDiff ℝ 1 (fun z : Phase => (s, z)) := contDiff_const.prodMk contDiff_id
  have hc : ContDiffOn ℝ 1 (fun z : Phase => Φ s 0 z) univ :=
    hD.frame.contDiffOn.comp hmap.contDiffOn (fun z _ => ⟨hs, mem_univ _⟩)
  exact contDiffOn_univ.mp hc

/-- The flow at time `s` is `C`-Lipschitz. -/
lemma sdk_flow_lip {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z z' : Phase) :
    dist (Φ s 0 z) (Φ s 0 z') ≤ C * dist z z' :=
  hD.flow_lip s hs 0 ⟨le_rfl, hD.T_pos.le⟩ z z'

/-- The velocity score is `C¹` in the marks, for a positive smooth profile. -/
lemma sdk_score_contDiff {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    ContDiff ℝ 1 (velocityScore g s) := by
  have hC2 : ContDiff ℝ 2 (g s) := (hD.regularity.slice_contDiff s hs).of_le (WithTop.coe_le_coe.mpr le_top)
  have hC1 : ContDiff ℝ 1 (g s) := hC2.of_le (by norm_num)
  have hpos : ∀ w, 0 < g s w := fun w => hD.pos s hs w
  have hfd : ContDiff ℝ 1 (fderiv ℝ (g s)) := hC2.fderiv_right (m := 1) (by norm_num)
  have hfun : velocityScore g s = fun w => rkTheta ((g s w)⁻¹ • rkVelRestr (fderiv ℝ (g s) w)) :=
    funext fun w => rk_velocityScore_eq hC1 hpos w
  rw [hfun]
  exact rkTheta.contDiff.comp
    ((hC1.inv (fun w => (hpos w).ne')).smul (rkVelRestr.contDiff.comp hfd))

/-- The regularised field is `C¹` in the spatial variable. -/
lemma sdk_field_contDiff {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    ContDiff ℝ 1 (regularisedRieszField 2 χ d g s) := by
  have hint : ∀ t ∈ softTimeInterval T, Integrable (g t) (volume : Measure Phase) :=
    fun t ht => hD.classical.integrable t ht
  have hnn : ∀ z : Phase, 0 ≤ g s z := fun z => (hD.pos s hs z).le
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (sun_field_hasFDerivAt hD.regularity hD.cutoff hD.d_pos hs (hint s hs) hnn x).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (regularisedRieszField 2 χ d g s) = fun x => rkFieldDeriv 2 χ d g s x :=
    funext fun x => (sun_field_hasFDerivAt hD.regularity hD.cutoff hD.d_pos hs (hint s hs) hnn x).fderiv
  rw [hfd]
  have hc := sun_rkFieldDeriv_continuousOn hD.regularity hD.cutoff hD.d_pos hint
  have hcomp : ContinuousOn (fun x : Pos => rkFieldDeriv 2 χ d g s x) univ :=
    hc.comp (f := fun x : Pos => (s, x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨hs, mem_univ _⟩)
  exact continuousOn_univ.mp hcomp

end RieszChaos.ProofsB
