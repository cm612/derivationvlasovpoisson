module

public import RieszChaos.ProofsB.Lead.CrzFinal
public import RieszChaos.ProofsB.Lead.HsjB6
public import RieszChaos.ProofsB.FinalProjection
public import RieszChaos.Soft.ExactCoulombDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.LimJ

/-- The time horizon `T* := min T0 (1/(max L 0 + 1))` with `L` the field Lipschitz constant. -/
noncomputable def limT (T0 : ℝ) (B : SoftBounds) : ℝ :=
  min T0 (1 / (max B.field_lipschitz 0 + 1))

lemma limT_pos {T0 : ℝ} (B : SoftBounds) (hT0 : 0 < T0) : 0 < limT T0 B := by
  unfold limT
  refine lt_min hT0 (div_pos one_pos ?_)
  linarith [le_max_right B.field_lipschitz 0]

lemma limT_le_T0 (T0 : ℝ) (B : SoftBounds) : limT T0 B ≤ T0 := min_le_left _ _

lemma limT_le_inv (T0 : ℝ) (B : SoftBounds) {t : ℝ} (ht : t ≤ limT T0 B) :
    t ≤ 1 / (max B.field_lipschitz 0 + 1) :=
  ht.trans (min_le_right _ _)

lemma lim_lip {T0 : ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    (hb : SoftProfileCoulombBounded T0 B f) :
    ∀ t ∈ softTimeInterval T0, ∀ x x' : Pos,
      ‖rieszField 2 f t x - rieszField 2 f t x'‖ ≤ max B.field_lipschitz 0 * ‖x - x'‖ := by
  intro t ht x x'
  have h := hb.field_lipschitz t ht (x, 0) (x', 0)
  have hd : phaseDist (x, 0) (x', 0) = ‖x - x'‖ := by
    unfold phaseDist phaseNorm phaseNormSq
    simp [Real.sqrt_sq (norm_nonneg _)]
  rw [hd] at h
  have h2 : ‖rieszField 2 f t x - rieszField 2 f t x'‖
      = ‖kernelRieszField (rieszKernel 2) f t (position (x, 0))
          - kernelRieszField (rieszKernel 2) f t (position (x', 0))‖ := rfl
  rw [h2]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

set_option maxHeartbeats 800000 in
theorem lim_J {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N → ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ limT T0 B →
      |∫ p : Phase × Phase, (∫ r in (0:ℝ)..t, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2)
          * (∫ r in (0:ℝ)..u, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r p.1 p.2)
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        - 4 * softLogScale σ N * softBeta f t|
        ≤ K * t * (1 + |Real.log t|) := by
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have hb : SoftProfileCoulomb T0 f := h.limiting.toSoftProfileCoulomb
  have hTT0 := limT_le_T0 T0 B
  have hTpos := limT_pos B h.hT0
  obtain ⟨C, hC0, hcr⟩ := crs_final hb h.hT0 hΦ h.cutoff (le_max_right B.field_lipschitz 0)
    (lim_lip h.limiting)
  have hcross : ∃ C : ℝ, 0 ≤ C ∧ ∀ d r h' : ℝ, 0 < d → d < 1 → 0 < h' → 0 ≤ r →
      r + h' ≤ limT T0 B →
      |h' * (∫ p : Phase × Phase, SoftGrad.bSourceKernel χ d f D.Φ r p.1 p.2 *
          SoftGrad.bSourceKernel χ d f D.Φ (r + h') p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) - 2 * Real.pi * landauCoefficient f r|
        ≤ C * (h' ^ (1 / 12 : ℝ) + d / h') ∧
      |∫ p : Phase × Phase, SoftGrad.bSourceKernel χ d f D.Φ r p.1 p.2 *
          SoftGrad.bSourceKernel χ d f D.Φ (r + h') p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))| ≤ C / h' ∧
      ∫ p : Phase × Phase, (SoftGrad.bSourceKernel χ d f D.Φ r p.1 p.2) ^ 2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ C / d := by
    refine ⟨C, hC0, fun d r h' hd hd1 hh hr hrh => ?_⟩
    have hT := limT_le_inv T0 B hrh
    have hh1 : h' ≤ 1 / (max B.field_lipschitz 0 + 1) := by
      have : h' ≤ r + h' := by linarith
      linarith
    have hrS : r ∈ softTimeInterval T0 := ⟨hr, by linarith [limT_le_T0 T0 B]⟩
    have hrhS : r + h' ∈ softTimeInterval T0 := ⟨by linarith, by linarith [limT_le_T0 T0 B]⟩
    exact hcr d r h' hd hd1 hh hh1 hrS hrhS
  obtain ⟨K, hK0, hKb⟩ := HsjB.soft_HS_J hb h.hT0 hΦ h.cutoff hTpos hTT0 hcross
  refine ⟨K, hK0, fun N hN t u ht htu hu => ?_⟩
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hd1 : softCutoffScale σ N < 1 := by
    unfold softCutoffScale
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast (show 1 < N by omega)
    · linarith [h.hσ0]
  have key := hKb (softCutoffScale σ N) hd0 hd1 t u ht htu hu
  unfold softLogScale
  exact key

end RieszChaos.LimJ
