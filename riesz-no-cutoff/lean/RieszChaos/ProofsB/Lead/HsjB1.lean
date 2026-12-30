module

public import RieszChaos.ProofsB.E3.RowBound
public import RieszChaos.ProofsB.ECM1KernelBounds
public import RieszChaos.ProofsB.SoftShellBound
public import RieszChaos.ProofsB.SoftBetaContinuity
public import RieszChaos.Soft.Coefficient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.SoftGrad RieszChaos.ProofsB.M6

namespace RieszChaos.ProofsB.HsjB

lemma hsj_B_finite {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) :
    IsFiniteMeasure (vlasovMeasure f 0) := by
  have hint : Integrable (f 0) (volume : Measure Phase) := by
    by_contra hn
    have h0 := integral_undef hn
    rw [hb.initial_mass_one] at h0
    norm_num at h0
  unfold vlasovMeasure
  exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral

lemma hsj_B_kernel_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T0, ∀ p : Phase × Phase,
      |bSourceKernel χ d f Φ t p.1 p.2| ≤ M := by
  obtain ⟨C₁, hC₁, hK⟩ := m4_Kx_bound hb hΦ hT0 hχ
  refine ⟨2 * (C₁ / d ^ 2), by positivity, fun t ht p => ?_⟩
  have h1 := hK d hd hd1.le t ht p.1 p.2
  have h2 := hK d hd hd1.le t ht p.2 p.1
  unfold bSourceKernel
  calc |regularisedPulledBackKernel 2 χ d f Φ t p.1 p.2 + regularisedPulledBackKernel 2 χ d f Φ t p.2 p.1|
      ≤ |regularisedPulledBackKernel 2 χ d f Φ t p.1 p.2| + |regularisedPulledBackKernel 2 χ d f Φ t p.2 p.1| :=
        abs_add_le _ _
    _ ≤ C₁ / d ^ 2 + C₁ / d ^ 2 := add_le_add h1 h2
    _ = 2 * (C₁ / d ^ 2) := by ring

set_option maxHeartbeats 800000 in
lemma hsj_B_kernel_r_cont {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (p : Phase × Phase) :
    ContinuousOn (fun r => bSourceKernel χ d f Φ r p.1 p.2) (softTimeInterval T0) := by
  have hK := regPulled_continuousOn_joint hb hΦ hT0 hχ hd
  have hc1 : ContinuousOn (fun r : ℝ => ((r, (p.1, p.2)) : ℝ × (Phase × Phase)))
      (softTimeInterval T0) := continuousOn_id.prodMk continuousOn_const
  have hc2 : ContinuousOn (fun r : ℝ => ((r, (p.2, p.1)) : ℝ × (Phase × Phase)))
      (softTimeInterval T0) := continuousOn_id.prodMk continuousOn_const
  have hA := hK.comp hc1 (fun r hr => ⟨hr, mem_univ _⟩)
  have hB := hK.comp hc2 (fun r hr => ⟨hr, mem_univ _⟩)
  exact hA.add hB

set_option maxHeartbeats 800000 in
lemma hsj_B_kernel_p_cont {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) {r : ℝ} (hr : r ∈ softTimeInterval T0) :
    Continuous (fun p : Phase × Phase => bSourceKernel χ d f Φ r p.1 p.2) := by
  have hK := regPulled_continuousOn_joint hb hΦ hT0 hχ hd
  have hc1 : ContinuousOn (fun p : Phase × Phase => ((r, (p.1, p.2)) : ℝ × (Phase × Phase)))
      univ := continuousOn_const.prodMk continuousOn_id
  have hc2 : ContinuousOn (fun p : Phase × Phase => ((r, (p.2, p.1)) : ℝ × (Phase × Phase)))
      univ := continuousOn_const.prodMk (continuousOn_snd.prodMk continuousOn_fst)
  have hA := hK.comp hc1 (fun p _ => ⟨hr, mem_univ _⟩)
  have hB := hK.comp hc2 (fun p _ => ⟨hr, mem_univ _⟩)
  exact continuousOn_univ.mp (hA.add hB)

set_option maxHeartbeats 800000 in
lemma hsj_B_g_cont {T0 T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (hTT0 : T ≤ T0) :
    ContinuousOn (fun x : ℝ × ℝ => ∫ p : Phase × Phase,
        bSourceKernel χ d f Φ x.1 p.1 p.2 * bSourceKernel χ d f Φ x.2 p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      (Icc 0 T ×ˢ Icc 0 T) := by
  haveI := hsj_B_finite hb
  obtain ⟨M, hM0, hM⟩ := hsj_B_kernel_bound hb hΦ hT0 hχ hd hd1
  have hmem : ∀ r ∈ Icc 0 T, r ∈ softTimeInterval T0 := fun r hr => ⟨hr.1, hr.2.trans hTT0⟩
  refine continuousOn_of_dominated (bound := fun _ => M * M) ?_ ?_ (integrable_const _) ?_
  · intro x hx
    exact ((hsj_B_kernel_p_cont hb hΦ hT0 hχ hd (hmem x.1 hx.1)).mul
      (hsj_B_kernel_p_cont hb hΦ hT0 hχ hd (hmem x.2 hx.2))).aestronglyMeasurable
  · intro x hx
    refine Filter.Eventually.of_forall (fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM _ (hmem x.1 hx.1) p) (hM _ (hmem x.2 hx.2) p) (abs_nonneg _) hM0
  · refine Filter.Eventually.of_forall (fun p => ?_)
    have hc1 : ContinuousOn (fun x : ℝ × ℝ => bSourceKernel χ d f Φ x.1 p.1 p.2)
        (Icc 0 T ×ˢ Icc 0 T) :=
      (hsj_B_kernel_r_cont hb hΦ hT0 hχ hd p).comp continuousOn_fst
        (fun x hx => hmem x.1 hx.1)
    have hc2 : ContinuousOn (fun x : ℝ × ℝ => bSourceKernel χ d f Φ x.2 p.1 p.2)
        (Icc 0 T ×ˢ Icc 0 T) :=
      (hsj_B_kernel_r_cont hb hΦ hT0 hχ hd p).comp continuousOn_snd
        (fun x hx => hmem x.2 hx.2)
    exact hc1.mul hc2

end RieszChaos.ProofsB.HsjB
