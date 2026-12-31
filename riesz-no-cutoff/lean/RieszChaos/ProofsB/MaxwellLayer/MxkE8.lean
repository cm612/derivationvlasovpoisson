module

public import RieszChaos.ProofsB.MaxwellLayer.MxkE7
public import RieszChaos.ProofsB.MaxwellLayer.MxkK2
public import RieszChaos.ProofsB.MaxwellLayer.MxeB

/-! # Step V: the velocity bound `StepVelocity` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

lemma mxk_P1_row_int {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    Integrable (fun w => mxkP1 χ τ r z w) (vlasovMeasure f t) := by
  refine ⟨((mxkP1_measurable χ τ r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hfin : ∫⁻ w, ENNReal.ofReal |mxkP1 χ τ r z w| ∂(vlasovMeasure f t) < ⊤ := by
    refine lt_of_le_of_lt (mxk_P1_row h hA hpt hχ hCL0 hCL hr h2r ht z) ?_
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (mxkWv_ne_top z))
        (lt_top_iff_ne_top.mpr mxk_GS_ne_top), lt_top_iff_ne_top.mpr mxk_GS_ne_top⟩)
  refine lt_of_eq_of_lt (lintegral_congr fun w => ?_) hfin
  rw [Real.norm_eq_abs]

/-- Row integrability of the long velocity pair kernel. -/
lemma mxk_P2_row_lin {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f t)] (z : Phase) :
    Integrable (fun w => mxkP2 χ τ r z w) (vlasovMeasure f t) := by
  have hsq := mxk_P2_row_int h hA hpt hχ hCL0 hCL hr h2r ht z
  refine Integrable.mono' ((hsq.add (integrable_const (1 : ℝ))).div_const 2)
    ((mxkP2_measurable χ τ r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact mxk_abs_le_sq _

/-- The velocity bound `StepVelocity`: the short part is `N r`, the long part is `τ^{-1/2}`. -/
theorem mxk_velocity : StepVelocity := by
  unfold StepVelocity
  intro T f h χ hχ
  obtain ⟨A, hA, hpt⟩ := mxk_vel_majorant h 1
  obtain ⟨CL, hCL0, hCL⟩ := mxk_L_bound hχ
  refine ⟨4 * (mxkK1 A CL).toReal + ((mxkK2 A CL).toReal + 1), by positivity, ?_⟩
  intro N hN s hs τ r hr h2r _hτT
  dsimp only
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, h.hT]⟩
  obtain ⟨Φ, hΦ⟩ := mxe_frame h
  have : IsProbabilityMeasure (vlasovMeasure f s) := mxe_prob h hΦ hsT
  have hτ : 0 < τ := by linarith
  have hPm1 := mxkP1_measurable χ τ r
  have hPm2 := mxkP2_measurable χ τ r
  have hPs2 : IsPointwiseSymmetricKernel (mxkP2 χ τ r) := fun a b => mxkP2_symm hχ hτ hr h2r b a
  have r1 : ∀ z, Integrable (fun w => mxkP1 χ τ r z w) (vlasovMeasure f s) :=
    fun z => mxk_P1_row_int h hA hpt hχ hCL0 hCL hr h2r hsT z
  have c1 : ∀ z', Integrable (fun w => mxkP1 χ τ r w z') (vlasovMeasure f s) :=
    fun z' => (r1 z').congr (ae_of_all _ fun w => (mxkP1_symm hχ hτ hr h2r z' w).symm)
  have r2 : ∀ z, Integrable (fun w => mxkP2 χ τ r z w) (vlasovMeasure f s) :=
    fun z => mxk_P2_row_lin h hA hpt hχ hCL0 hCL hr h2r hsT z
  have c2 : ∀ z', Integrable (fun w => mxkP2 χ τ r w z') (vlasovMeasure f s) :=
    fun z' => (r2 z').congr (ae_of_all _ fun w => (mxkP2_symm hχ hτ hr h2r z' w).symm)
  have hsec2 : ∀ z, Integrable (fun w => mxkP2 χ τ r z w ^ 2) (vlasovMeasure f s) :=
    fun z => mxk_P2_row_int h hA hpt hχ hCL0 hCL hr h2r hsT z
  obtain ⟨hI1, hL1⟩ := mxk_P1_summary h hA hpt hχ hCL0 hCL hr h2r hsT
  obtain ⟨hI2sq, hL2sq⟩ := mxk_P2_summary h hA hpt hχ hCL0 hCL hr h2r hsT
  have hP2 : Integrable (Function.uncurry (mxkP2 χ τ r)) ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    mxk_L1_of_L2 hPm2 hI2sq
  have hF1 := mxk_first (μ := vlasovMeasure f s) hN hPm1 hI1 r1 c1
  have hF2 := mxk_first (μ := vlasovMeasure f s) hN hPm2 hP2 r2 c2
  have hB2sq := mxk_second_integrable (μ := vlasovMeasure f s) hN hPm2 hsec2 hPs2 hI2sq
  have hS2 := mxk_second (μ := vlasovMeasure f s) hN hPm2 hPs2 hsec2 hI2sq
  have hsep : separatelyCentredKernel (vlasovMeasure f s)
      (fun a b => mxkP1 χ τ r a b + mxkP2 χ τ r a b) =
      fun z z' => separatelyCentredKernel (vlasovMeasure f s) (mxkP1 χ τ r) z z' +
        separatelyCentredKernel (vlasovMeasure f s) (mxkP2 χ τ r) z z' :=
    funext fun z => funext fun z' => mxk_sep_add hI1 hP2 r1 r2 c1 c2 z z'
  have hk : ker velocity (fun y => rieszKernel 2 y + gradient (Y χ τ r) y) =
      fun a b => mxkP1 χ τ r a b + mxkP2 χ τ r a b :=
    funext fun a => funext fun b => mxk_ker_velocity_split χ τ r a b
  have hsplit : B (N := N) f s velocity (fun y => rieszKernel 2 y + gradient (Y χ τ r) y) =
      fun Z => pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (mxkP1 χ τ r)) Z +
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (mxkP2 χ τ r)) Z := by
    funext Z
    unfold B
    rw [hk, hsep]
    exact mxk_pairAvg_add _ _ Z
  rw [hsplit]
  have hprod : productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) := rfl
  rw [hprod]
  set c1v := (mxkK1 A CL).toReal with hc1v
  set c2v := (mxkK2 A CL).toReal with hc2v
  have hc1nn : 0 ≤ c1v := ENNReal.toReal_nonneg
  have hc2nn : 0 ≤ c2v := ENNReal.toReal_nonneg
  set s0 := τ ^ (-(1 / 2 : ℝ)) with hs0
  have hs0nn : 0 ≤ s0 := Real.rpow_nonneg hτ.le _
  have hs0sq : s0 ^ 2 = τ⁻¹ := by
    rw [hs0, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num [Real.rpow_neg_one]
  constructor
  · exact hF1.1.add hF2.1
  · have hint : ∫ Z : Config N, |pairKernelAverage
        (separatelyCentredKernel (vlasovMeasure f s) (mxkP1 χ τ r)) Z +
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (mxkP2 χ τ r)) Z|
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤
        ∫ Z : Config N, |pairKernelAverage
          (separatelyCentredKernel (vlasovMeasure f s) (mxkP1 χ τ r)) Z|
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) +
        ∫ Z : Config N, |pairKernelAverage
          (separatelyCentredKernel (vlasovMeasure f s) (mxkP2 χ τ r)) Z|
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) := by
      rw [← integral_add hF1.1.abs hF2.1.abs]
      exact integral_mono (hF1.1.add hF2.1).abs ((hF1.1.abs).add (hF2.1.abs))
        (fun Z => abs_add_le _ _)
    have hx2nn : 0 ≤ ∫ Z : Config N, |pairKernelAverage
        (separatelyCentredKernel (vlasovMeasure f s) (mxkP2 χ τ r)) Z|
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) := integral_nonneg fun Z => abs_nonneg _
    have hcs := mxk_cs hF2.1 hB2sq
    have hsq : (∫ Z : Config N, |pairKernelAverage
        (separatelyCentredKernel (vlasovMeasure f s) (mxkP2 χ τ r)) Z|
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)) ^ 2 ≤ c2v * τ⁻¹ :=
      hcs.trans (hS2.trans hL2sq)
    rw [← hs0sq] at hsq
    have hK : 0 ≤ (c2v + 1) * s0 := by positivity
    have hx2 : ∫ Z : Config N, |pairKernelAverage
        (separatelyCentredKernel (vlasovMeasure f s) (mxkP2 χ τ r)) Z|
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤ (c2v + 1) * s0 := by
      nlinarith [sq_nonneg s0, mul_nonneg hc2nn (sq_nonneg s0), mul_nonneg hc2nn hs0nn]
    have hx1 : ∫ Z : Config N, |pairKernelAverage
        (separatelyCentredKernel (vlasovMeasure f s) (mxkP1 χ τ r)) Z|
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤ 4 * (N : ℝ) * (c1v * r) :=
      hF1.2.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))
    have hNr : 0 ≤ (N : ℝ) * r := by positivity
    have hfin : 4 * (N : ℝ) * (c1v * r) + (c2v + 1) * s0 ≤
        (4 * c1v + (c2v + 1)) * ((N : ℝ) * r + s0) := by
      nlinarith [mul_nonneg hc1nn hs0nn, mul_nonneg (by linarith : (0:ℝ) ≤ c2v + 1) hNr]
    linarith

end RieszChaos.ProofsB.Mxw
