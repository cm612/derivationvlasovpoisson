module

public import RieszChaos.ProofsB.VarSup.ScoreLine
public import RieszChaos.ProofsB.VarSup.ScoreDensity
public import RieszChaos.Proofs.PulledBackContinuity2
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology RieszChaos.Proofs

set_option maxHeartbeats 200000 in
/-- Differentiate the unregularized Riesz field along a parameter line by
dominating the density derivative against the singular kernel. -/
theorem varSup_force_deriv {α κ H S Q r : ℝ} {g u : ℝ → ℝ → Phase → ℝ}
    (h : VarSupScoreLine α κ H S Q r g u) {a s : ℝ} (ha : a ∈ Ioo (-r) r)
    (hs : s ∈ profileTimeInterval κ) (x : Pos)
    (hI : Integrable (fun z : Phase => japaneseBracket z ^ (-(8 : ℝ)) *
      ‖rieszKernel α (x - z.1)‖)) :
    let V := fun z : Phase => (g a s z * u a s z) • rieszKernel α (x - z.1)
    Integrable V ∧ HasDerivAt (fun b => rieszField α (g b) s x) (∫ z, V z) a ∧
      ‖∫ z, V z‖ ≤ Q * H * ∫ z : Phase, japaneseBracket z ^ (-(8 : ℝ)) *
        ‖rieszKernel α (x - z.1)‖ := by
  let K (z : Phase) := rieszKernel α (x - z.1)
  let W (z : Phase) := japaneseBracket z ^ (-(8 : ℝ)) * ‖K z‖
  let F (b : ℝ) (z : Phase) := g b s z • K z
  let V (b : ℝ) (z : Phase) := (g b s z * u b s z) • K z
  change Integrable (V a) ∧ HasDerivAt (fun b => rieszField α (g b) s x) (∫ z, V a z) a ∧
    ‖∫ z, V a z‖ ≤ Q * H * ∫ z, W z
  have hKm : Measurable K :=
    (pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)
  have hFm (b : ℝ) (hb : b ∈ Ioo (-r) r) : AEStronglyMeasurable (F b) volume :=
    ((h.meas hb hs).1.smul hKm).aestronglyMeasurable
  have hVm : AEStronglyMeasurable (V a) volume :=
    (((h.meas ha hs).1.mul (h.meas ha hs).2).smul hKm).aestronglyMeasurable
  have hFi (b : ℝ) (hb : b ∈ Ioo (-r) r) : Integrable (F b) := by
    refine (hI.const_mul H).mono' (hFm b hb) (ae_of_all _ fun z => ?_)
    change ‖g b s z • K z‖ ≤ H * W z
    rw [norm_smul, show H * W z = (H * japaneseBracket z ^ (-(8 : ℝ))) * ‖K z‖ by
      dsimp only [W]; ring]
    exact mul_le_mul_of_nonneg_right (varSup_density_dom h hb hs z).1 (norm_nonneg _)
  have hVb (z : Phase) (b : ℝ) (hb : b ∈ Ioo (-r) r) : ‖V b z‖ ≤ (Q * H) * W z := by
    change ‖(g b s z * u b s z) • K z‖ ≤ (Q * H) * W z
    rw [norm_smul, Real.norm_eq_abs, show (Q * H) * W z =
      (Q * H * japaneseBracket z ^ (-(8 : ℝ))) * ‖K z‖ by dsimp only [W]; ring]
    exact mul_le_mul_of_nonneg_right (varSup_density_dom h hb hs z).2 (norm_nonneg _)
  have hU : ∀ᶠ b in 𝓝 a, b ∈ Ioo (-r) r := isOpen_Ioo.mem_nhds ha
  have hFe : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (F b) volume := hU.mono hFm
  have hD : ∀ᵐ z : Phase ∂volume, ∀ b ∈ Ioo (-r) r,
      HasDerivAt (fun b' => F b' z) (V b z) b :=
    ae_of_all _ fun z _ hb => (h.density_deriv hb hs z).smul_const (K z)
  have hW : Integrable (fun z => (Q * H) * W z) := hI.const_mul _
  obtain ⟨hVi, hDiff⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hU hFe (hFi a ha) hVm (ae_of_all _ hVb) hW hD
  refine ⟨hVi, hDiff.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hU] with b hb
    change rieszField α (g b) s x = ∫ z, F b z
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hFi b hb)]
    unfold rieszField
    congr 1
    funext y
    change spatialDensity (g b) s y • rieszKernel α (x - y) =
      ∫ v : Pos, g b s (y, v) • rieszKernel α (x - y)
    rw [spatialDensity, integral_smul_const]
  · calc
      ‖∫ z, V a z‖ ≤ ∫ z, (Q * H) * W z :=
        norm_integral_le_of_norm_le hW (ae_of_all _ fun z => hVb z a ha)
      _ = (Q * H) * ∫ z, W z := integral_const_mul _ _

end RieszChaos.ProofsB
