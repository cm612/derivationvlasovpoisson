module

public import RieszChaos.ProofsB.SignCore.SgmDefs

/-! Radial smoothness of the sign prediction potential (A3, part 1). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

lemma sgmb_factor {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) :
    ContDiffOn ℝ (⊤ : ℕ∞) (signRadialFactor α χ row N) (Ioi 0) := by
  have hR : 0 < signRstar row N := signRstar_pos row hN
  have hA : 0 < signA row N := signA_pos row hN
  have hmapR : MapsTo (fun s : ℝ => s / signRstar row N) (Ioi 0) (Ici 0) :=
    fun s hs => div_nonneg (mem_Ioi.1 hs).le hR.le
  have hmapA : MapsTo (fun s : ℝ => s / signA row N) (Ioi 0) (Ici 0) :=
    fun s hs => div_nonneg (mem_Ioi.1 hs).le hA.le
  have hχR : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => χ (s / signRstar row N)) (Ioi 0) :=
    hχ.contDiffOn.comp (contDiff_id.div_const _).contDiffOn hmapR
  have hχA : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => χ (s / signA row N)) (Ioi 0) :=
    hχ.contDiffOn.comp (contDiff_id.div_const _).contDiffOn hmapA
  have hpow : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => s ^ (-α)) (Ioi 0) :=
    fun s hs => (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.1 hs).ne').contDiffWithinAt
  unfold signRadialFactor
  exact (hχR.sub hχA).mul hpow

lemma sgmb_integral {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow}
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : ℝ => ∫ s in u..(3 * signRstar row N), signRadialFactor α χ row N s)
      (Ioi 0) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  constructor
  · intro u hu
    exact (hasDerivAt_signRadialIntegral hχ hrow hN (mem_Ioi.1 hu)).differentiableAt.differentiableWithinAt
  · have hd : EqOn
        (deriv fun u : ℝ => ∫ s in u..(3 * signRstar row N), signRadialFactor α χ row N s)
        (fun u => -signRadialFactor α χ row N u) (Ioi 0) :=
      fun u hu => (hasDerivAt_signRadialIntegral hχ hrow hN (mem_Ioi.1 hu)).deriv
    exact ((sgmb_factor hχ hN).neg).congr hd

lemma sgmb_pot {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (predictionPotential α χ row N) := by
  rw [contDiff_iff_contDiffAt]
  intro Y
  rcases lt_or_ge ‖Y‖ (signA row N) with hlt | hge
  · have hev : predictionPotential α χ row N =ᶠ[𝓝 Y]
        fun _ => predictionPotential α χ row N 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with z hz
      by_cases hz0 : z = 0
      · rw [hz0]
      · exact predictionPotential_eq_of_norm_lt_signA hα hχ hrow hN hz0 hz
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hYne : Y ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hge
      linarith [signA_pos row hN]
    have hV := (sgmb_integral (α := α) hχ hrow hN).contDiffAt
      (isOpen_Ioi.mem_nhds (norm_pos_iff.2 hYne))
    exact ContDiffAt.comp Y hV (contDiffAt_norm ℝ hYne)

end RieszChaos
