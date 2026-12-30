module

public import RieszChaos.ProofsB.SoftReverse.SdpgLog
public import RieszChaos.ProofsB.SoftReverse.SdpfInterp

/-! # S2 of `sdpg_comparison`: the score difference is `O(√d_N)` (prefix `sdpg_`)

The function `u(w) = log fd N s (x,w) - log f s (x,w)` has gradient
`velocityScore (fd N) s (x,w) - velocityScore f s (x,w)`, which is `2 B.score_lipschitz`-Lipschitz
(phase distance of points with the same position is the velocity distance), and `|u| ≤ A_N` with
`A_N = (T0 C_f B.score_bound + 1) d_N` by S1. The interpolation lemma `sdpf_interp` then gives
`‖∇u‖ ≤ 4 √(A_N L)`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdpg_phaseDist_same (x w w' : Pos) : phaseDist (x, w) (x, w') = ‖w - w'‖ := by
  unfold phaseDist phaseNorm phaseNormSq
  simp only [Prod.fst_sub, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Prod.snd_sub]
  exact Real.sqrt_sq (norm_nonneg _)

/-- The velocity gradient of the logarithm of a positive `C¹` profile is its velocity score. -/
lemma sdpg_hasGrad_log {g : ℝ → Phase → ℝ} {s : ℝ} {x : Pos}
    (hc : ContDiff ℝ (⊤ : ℕ∞) (g s)) (hpos : ∀ w : Pos, 0 < g s (x, w)) (w : Pos) :
    HasGradientAt (fun w' : Pos => Real.log (g s (x, w'))) (velocityScore g s (x, w)) w := by
  have hd : DifferentiableAt ℝ (fun w' : Pos => g s (x, w')) w :=
    ((hc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) w
  have hlog : DifferentiableAt ℝ (fun w' : Pos => Real.log (g s (x, w'))) w :=
    hd.log (hpos w).ne'
  rw [velocityScore_of_ne_zero g s (x, w) (hpos w).ne']
  exact hlog.hasGradientAt

/-- **S2.** The score difference of the regularised and the limiting profile is `O(√d_N)`,
uniformly in `s ∈ [0,T0]`, `z`, and `N ≥ 1`. -/
theorem sdpg_score {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase)
    (hΦ : ∀ N : ℕ, 1 ≤ N → sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) (Φ N)) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore (fd N) s z - velocityScore f s z‖ ≤
        K * Real.sqrt (softCutoffScale σ N) := by
  obtain ⟨Cf, hCf0, hS1⟩ := sdpg_log h Φ hΦ
  have hfl : SoftProfileCoulomb T0 f := h.limitingLegacy
  have hB0 := B.score_bound_nonneg
  have hT0 := h.hT0
  have hK1 : 0 < T0 * Cf * B.score_bound + 1 := by
    have := mul_nonneg (mul_nonneg hT0.le hCf0) hB0
    linarith
  have hK0 : 0 ≤ (T0 * Cf * B.score_bound + 1) * (2 * B.score_lipschitz + 1) := by
    have := B.score_lipschitz_nonneg
    exact mul_nonneg hK1.le (by linarith)
  refine ⟨4 * Real.sqrt ((T0 * Cf * B.score_bound + 1) * (2 * B.score_lipschitz + 1)),
    fun N hN s hs z => ?_⟩
  have hd0 : 0 < softCutoffScale σ N := sdpg_softCutoffScale_pos σ hN
  have hA : 0 < (T0 * Cf * B.score_bound + 1) * softCutoffScale σ N := mul_pos hK1 hd0
  have hL : 0 < 2 * B.score_lipschitz + 1 := by linarith [B.score_lipschitz_nonneg]
  have hsT0 : s ∈ softTimeInterval T0 := hs
  have hcN : ContDiff ℝ (⊤ : ℕ∞) (fd N s) :=
    h.regularised.toSoftRegularisedFamily.regularity.slice_contDiff N s hs
  have hcf : ContDiff ℝ (⊤ : ℕ∞) (f s) := hfl.regularity.slice_contDiff s hs
  let u : Pos → ℝ := fun w => Real.log (fd N s (z.1, w)) - Real.log (f s (z.1, w))
  let G : Pos → Pos := fun w => velocityScore (fd N) s (z.1, w) - velocityScore f s (z.1, w)
  have hu : ∀ w, HasGradientAt u (G w) w := by
    intro w
    have h1 := hasGradientAt_iff_hasFDerivAt.1 (sdpg_hasGrad_log hcN (fun w' =>
      SoftRegularisedFamilyBounded.positive_at h.cutoff h.regularised N hsT0 (z.1, w')) w)
    have h2 := hasGradientAt_iff_hasFDerivAt.1
      (sdpg_hasGrad_log hcf (fun w' => SoftProfileCoulomb.positive_at hfl hsT0 (z.1, w')) w)
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact h1.sub h2
  have hbd : ∀ w, |u w| ≤ (T0 * Cf * B.score_bound + 1) * softCutoffScale σ N := by
    intro w
    have h1 := hS1 N hN s hs (z.1, w)
    have h2 : T0 * Cf * softCutoffScale σ N * B.score_bound =
        (T0 * Cf * B.score_bound) * softCutoffScale σ N := by ring
    have h3 : (T0 * Cf * B.score_bound) * softCutoffScale σ N ≤
        (T0 * Cf * B.score_bound + 1) * softCutoffScale σ N :=
      mul_le_mul_of_nonneg_right (by linarith) hd0.le
    show |Real.log (fd N s (z.1, w)) - Real.log (f s (z.1, w))| ≤ _
    rw [h2] at h1
    exact h1.trans h3
  have hGL : ∀ w w' : Pos, ‖G w - G w'‖ ≤ (2 * B.score_lipschitz + 1) * ‖w - w'‖ := by
    intro w w'
    have hN1 := h.regularised.score_lipschitz N s hs (z.1, w) (z.1, w')
    have hf1 := h.limiting.score_lipschitz s hsT0 (z.1, w) (z.1, w')
    rw [sdpg_phaseDist_same] at hN1 hf1
    have e : G w - G w' = (velocityScore (fd N) s (z.1, w) - velocityScore (fd N) s (z.1, w')) -
        (velocityScore f s (z.1, w) - velocityScore f s (z.1, w')) := by
      simp only [G]
      abel
    rw [e]
    have hn := norm_sub_le (velocityScore (fd N) s (z.1, w) - velocityScore (fd N) s (z.1, w'))
      (velocityScore f s (z.1, w) - velocityScore f s (z.1, w'))
    have hnn : 0 ≤ ‖w - w'‖ := norm_nonneg _
    nlinarith
  have key := sdpf_interp hu hA hL hbd hGL z.2
  have hsq : Real.sqrt ((T0 * Cf * B.score_bound + 1) * softCutoffScale σ N *
      (2 * B.score_lipschitz + 1)) =
      Real.sqrt ((T0 * Cf * B.score_bound + 1) * (2 * B.score_lipschitz + 1)) *
        Real.sqrt (softCutoffScale σ N) := by
    rw [← Real.sqrt_mul hK0]
    congr 1
    ring
  have hGz : G z.2 = velocityScore (fd N) s z - velocityScore f s z := by
    simp only [G]
  rw [hGz, hsq] at key
  calc ‖velocityScore (fd N) s z - velocityScore f s z‖
      ≤ 4 * (Real.sqrt ((T0 * Cf * B.score_bound + 1) * (2 * B.score_lipschitz + 1)) *
          Real.sqrt (softCutoffScale σ N)) := key
    _ = 4 * Real.sqrt ((T0 * Cf * B.score_bound + 1) * (2 * B.score_lipschitz + 1)) *
          Real.sqrt (softCutoffScale σ N) := by ring

end RieszChaos.ProofsB
