module
public import ChaosF.Section6.Proofs.CoarseRowsKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- A common logarithmic row expectation bound for the kernel passed to
the symmetric omission test. The fourth moment is deliberately retained
at its sharper scale also for the triple-weight mean. -/
theorem coarse_row_moment_bounds {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    let B₀ := 32*K*coarseMassK Cf cf+1
    let C₀ := 64*K*coarseMassK Cf cf+32768*K*Cf*RepulsiveChaos.spatialBallConstant^2
    let D₀ := 17^5*(4096*K*(32*Cf*RepulsiveChaos.spatialBallConstant^2+coarseMassK Cf cf)+1)
    (∫⁻ z', ENNReal.ofReal (coarseB F N s z z') ∂μ ≤ ENNReal.ofReal (B₀*charge N*scTau N^2*logScale N)) ∧
    (∫⁻ z', ENNReal.ofReal (coarseC F N s z z') ∂μ ≤ ENNReal.ofReal (C₀*charge N*scTau N^2*(scYf N+scYv N*scUv N^3))) ∧
    (∫⁻ z', ENNReal.ofReal (coarseCrow F N s z z') ∂μ ≤ ENNReal.ofReal
      (D₀*logScale N*gz 16 N*charge N*scTau N^2*gg N^3)) := by
  dsimp only
  obtain ⟨hR,hR1,hτ,hτ1,hY,hYv,hq,hbsc,hcsc,hcvsc,h4sc,hlog1,hlogR⟩ := coarse_scale_bounds N h.two
  let R := scRf N
  let τ := scTau N
  let q := charge N
  let L := logScale N
  let B₀ := 32*K*coarseMassK Cf cf+1
  let C₀ := 64*K*coarseMassK Cf cf+32768*K*Cf*RepulsiveChaos.spatialBallConstant^2
  let D₀ := 17^5*(4096*K*(32*Cf*RepulsiveChaos.spatialBallConstant^2+coarseMassK Cf cf)+1)
  have hCf := h.env.data.C_pos.le
  have hmass := coarseMassK_nonneg Cf cf hCf
  have hL : 0 ≤ L := zero_le_one.trans hlog1
  have hB0 : 0 ≤ B₀ := by unfold B₀; positivity
  have hC0 : 0 ≤ C₀ := by unfold C₀; positivity
  have hD0 : 0 ≤ D₀ := by unfold D₀; positivity
  have hY0 : 0 ≤ scYf N := by unfold scYf powScale; positivity
  have hYv0 : 0 ≤ scYv N := by unfold scYv powScale; positivity
  have hUv0 : 0 ≤ scUv N := by unfold scUv powScale; positivity
  have hq0 : 0 ≤ q := by unfold q charge; positivity
  have hgz (k : ℝ) : 0 ≤ gz k N := by unfold gz; positivity
  have hgg : 0 ≤ gg N := by unfold gg charge scTau scRf powScale; positivity
  have hlog : Real.logb 2 (1/R)+2 ≤ 4*L := by change _ ≤ 4*logScale N; linarith
  have hb : ∫⁻ z', ENNReal.ofReal (coarseB F N s z z') ∂μ ≤ ENNReal.ofReal (B₀*q*τ^2*L) := by
    refine (coarseB_mean s P Bs T pad Cf cf h hpad μ K hK hμ z).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change q*τ^2*(8*K*coarseMassK Cf cf*(Real.logb 2 (1/R)+2)+1) ≤ _
    have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 8*K*coarseMassK Cf cf by positivity)
    have hh' : 8*K*coarseMassK Cf cf*(Real.logb 2 (1/R)+2)+1 ≤ B₀*L := by
      unfold B₀
      linarith
    exact (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ q*τ^2)).trans_eq (by ring)
  have hc : ∫⁻ z', ENNReal.ofReal (coarseC F N s z z') ∂μ ≤ ENNReal.ofReal (C₀*q*τ^2*(scYf N+scYv N*scUv N^3)) := by
    refine (coarseC_mean s P Bs T pad Cf cf h hpad hsmall hY hYv hscale μ K hK hμ z).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change q*τ^2*(64*K*coarseMassK Cf cf*scYf N+64*K*Cf*RepulsiveChaos.spatialBallConstant^2*(8*scUv N)^3*scYv N) ≤ _
    have h1 : 64*K*coarseMassK Cf cf ≤ C₀ := le_add_of_nonneg_right (by positivity)
    have h2 : 32768*K*Cf*RepulsiveChaos.spatialBallConstant^2 ≤ C₀ := le_add_of_nonneg_left (by positivity)
    have h3 := add_le_add (mul_le_mul_of_nonneg_right h1 hY0) (mul_le_mul_of_nonneg_right h2 (show 0 ≤ scYv N*scUv N^3 by positivity))
    refine (mul_le_mul_of_nonneg_left (show 64*K*coarseMassK Cf cf*scYf N+64*K*Cf*RepulsiveChaos.spatialBallConstant^2*(8*scUv N)^3*scYv N ≤ C₀*(scYf N+scYv N*scUv N^3) by nlinarith) (by positivity : 0 ≤ q*τ^2)).trans_eq (by ring)
  have h4bound : ∫⁻ z', ENNReal.ofReal ((coarseB F N s z z')^4+(coarseC F N s z z'/R)^4) ∂μ ≤
      ENNReal.ofReal (D₀*L*q*τ^2*gg N^3) := by
    -- The right side here is q times too large if q is not placed inside gg³; exact identity is q⁴ τ⁵/R⁶.
    refine (coarse_fourth_row_bounds s P Bs T pad Cf cf h hpad hsmall μ K hK hμ z).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hinner : 8*Cf*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/R)+2)+coarseMassK Cf cf ≤
        (32*Cf*RepulsiveChaos.spatialBallConstant^2+coarseMassK Cf cf)*L := by
      have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 8*Cf*RepulsiveChaos.spatialBallConstant^2 by positivity)
      have hh' := mul_le_mul_of_nonneg_left hlog1 hmass
      nlinarith
    have hτ4 : τ^4 ≤ τ := by
      have hh : τ^3 ≤ 1 := (pow_le_pow_left₀ hτ.le hτ1 3).trans_eq (one_pow _)
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hh hτ.le).trans_eq (one_mul _)
    have hl : τ^4 ≤ τ*L := hτ4.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog1 hτ.le)
    have hi : 4096*K*τ*(8*Cf*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/R)+2)+coarseMassK Cf cf)+τ^4 ≤
      (4096*K*(32*Cf*RepulsiveChaos.spatialBallConstant^2+coarseMassK Cf cf)+1)*τ*L := by
      have hh := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 4096*K*τ by positivity)
      nlinarith
    change 17*(q*τ/R)^4*((4096*K*τ*(8*Cf*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/R)+2)+coarseMassK Cf cf)+τ^4)*17^4/R^2) ≤ _
    calc
      _ ≤ 17*(q*τ/R)^4*((4096*K*(32*Cf*RepulsiveChaos.spatialBallConstant^2+coarseMassK Cf cf)+1)*τ*L*17^4/R^2) := by gcongr
      _ = _ := by unfold D₀ gg q τ R; ring
  have hcr : ∫⁻ z', ENNReal.ofReal (coarseCrow F N s z z') ∂μ ≤ ENNReal.ofReal (D₀*L*gz 16 N*q*τ^2*gg N^3) := by
    calc
      _ ≤ ∫⁻ z', ENNReal.ofReal (gz 16 N*((coarseB F N s z z')^4+(coarseC F N s z z'/R)^4)) ∂μ := by
        apply lintegral_mono
        intro z'
        apply ENNReal.ofReal_le_ofReal
        exact min_le_right _ _
      _ = ENNReal.ofReal (gz 16 N)*∫⁻ z', ENNReal.ofReal ((coarseB F N s z z')^4+(coarseC F N s z z'/R)^4) ∂μ := by
        simp_rw [ENNReal.ofReal_mul (hgz 16)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (gz 16 N)*ENNReal.ofReal (D₀*L*q*τ^2*gg N^3) := mul_le_mul_right h4bound _
      _ = _ := by rw [←ENNReal.ofReal_mul (hgz 16)]; congr 1; ring
  exact ⟨hb,hc,hcr⟩

end ChaosF.Proofs
