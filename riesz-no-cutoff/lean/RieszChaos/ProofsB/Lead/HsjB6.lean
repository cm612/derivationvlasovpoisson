module

public import RieszChaos.ProofsB.Lead.HsjB5
public import RieszChaos.ProofsB.Lead.HsjFinal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.SoftGrad

namespace RieszChaos.ProofsB.HsjB

lemma hsj_diag_cont {F : ℝ → ℝ → ℝ} {T : ℝ}
    (h : ContinuousOn (fun x : ℝ × ℝ => F x.1 x.2) (Icc 0 T ×ˢ Icc 0 T)) :
    ContinuousOn (fun r : ℝ => F r r) (Icc 0 T) := by
  have hpair : ContinuousOn (fun r : ℝ => ((r, r) : ℝ × ℝ)) (Icc 0 T) :=
    continuousOn_id.prodMk continuousOn_id
  exact h.comp hpair (fun r hr => ⟨hr, hr⟩)

set_option maxHeartbeats 800000 in
theorem soft_HS_J {T0 T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hχ : SmoothCutoff χ) (hTpos : 0 < T) (hTT0 : T ≤ T0)
    (hcross : ∃ C : ℝ, 0 ≤ C ∧ ∀ d r h : ℝ, 0 < d → d < 1 → 0 < h → 0 ≤ r → r + h ≤ T →
      |h * (∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2
          * bSourceKernel χ d f Φ (r + h) p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) - 2 * Real.pi * landauCoefficient f r|
        ≤ C * (h ^ (1/12 : ℝ) + d / h) ∧
      |∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2
          * bSourceKernel χ d f Φ (r + h) p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))| ≤ C / h ∧
      ∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2 ^ 2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ C / d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℝ, 0 < d → d < 1 → ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ T →
      |∫ p : Phase × Phase, (∫ r in (0:ℝ)..t, bSourceKernel χ d f Φ r p.1 p.2)
          * (∫ r in (0:ℝ)..u, bSourceKernel χ d f Φ r p.1 p.2)
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        - 4 * Real.log (1 / d) * RieszChaos.softBeta f t|
        ≤ K * t * (1 + |Real.log t|) := by
  obtain ⟨C, hC0, hcr⟩ := hcross
  have hIc : ContinuousOn (landauCoefficient f) (Icc 0 T) := by
    have h := continuousOn_landauCoefficientAux hb hT0
    exact h.mono (fun r hr => ⟨hr.1, hr.2.trans hTT0⟩)
  obtain ⟨CI0, hCI0⟩ := isCompact_Icc.exists_bound_of_continuousOn hIc
  obtain ⟨CI, hCIpos, hCI⟩ : ∃ CI : ℝ, 0 ≤ CI ∧ ∀ r ∈ Icc (0:ℝ) T, |landauCoefficient f r| ≤ CI :=
    ⟨max CI0 0, le_max_right _ _, fun r hr => by
      rw [← Real.norm_eq_abs]
      exact (hCI0 r hr).trans (le_max_left _ _)⟩
  obtain ⟨K, hK0, hKb⟩ := hsj_log_integral (I := landauCoefficient f) (CI := CI) (C := C)
    hTpos hCIpos hC0 hIc hCI
  refine ⟨K, hK0, fun d hd hd1 t u ht htu huT => ?_⟩
  have hmem : ∀ r ∈ Icc (0:ℝ) T, r ∈ softTimeInterval T0 := fun r hr => ⟨hr.1, hr.2.trans hTT0⟩
  have hgc := hsj_B_g_cont hb hΦ hT0 hχ hd hd1 hTT0
  have hcont_diag := hsj_diag_cont (F := fun r r' : ℝ => ∫ p : Phase × Phase,
      bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r' p.1 p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) hgc
  have hdiag : ∀ r ∈ Ico (0:ℝ) T, (∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2
      * bSourceKernel χ d f Φ r p.1 p.2 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) ≤ C / d := by
    intro r hr
    have h := (hcr d r (T - r) hd hd1 (sub_pos.mpr hr.2) hr.1 (le_of_eq (by ring))).2.2
    have e : (∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2 ^ 2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
        = ∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun p => pow_two _))
    rw [← e]
    exact h
  have hDall := hsj_diag_all (g := fun r : ℝ => ∫ p : Phase × Phase,
      bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r p.1 p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) hTpos hcont_diag hdiag
  have hGd : ∀ r ∈ Icc (0:ℝ) T, ∀ r' ∈ Icc (0:ℝ) T,
      |∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r' p.1 p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))| ≤ C / d :=
    fun r hr r' hr' => hsj_gbound hb hΦ hT0 hχ hd hd1 (hmem r hr) (hmem r' hr')
      (hDall r hr) (hDall r' hr')
  have hsymm : ∀ r r' : ℝ, (∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2
      * bSourceKernel χ d f Φ r' p.1 p.2 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      = ∫ p : Phase × Phase, bSourceKernel χ d f Φ r' p.1 p.2
        * bSourceKernel χ d f Φ r p.1 p.2 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    fun r r' => integral_congr_ae (Filter.Eventually.of_forall (fun p => mul_comm _ _))
  have hGh : ∀ r h : ℝ, 0 ≤ r → 0 < h → r + h ≤ T →
      |∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2
        * bSourceKernel χ d f Φ (r + h) p.1 p.2 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))|
        ≤ C / h :=
    fun r h hr0 hh hrh => (hcr d r h hd hd1 hh hr0 hrh).2.1
  have hGe : ∀ r h : ℝ, 0 ≤ r → 0 < h → r + h ≤ T →
      |h * (∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2
          * bSourceKernel χ d f Φ (r + h) p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) - 2 * Real.pi * landauCoefficient f r|
        ≤ C * (h ^ (1/12 : ℝ) + d / h) :=
    fun r h hr0 hh hrh => (hcr d r h hd hd1 hh hr0 hrh).1
  have hK := hKb d hd hd1 (fun r r' : ℝ => ∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2
      * bSourceKernel χ d f Φ r' p.1 p.2 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
    hgc hsymm hGd hGh hGe t u ht htu huT
  rw [hsj_lhs_eq hb hΦ hT0 hχ hd hd1 hTT0 ht.le htu huT]
  unfold RieszChaos.softBeta
  exact hK

end RieszChaos.ProofsB.HsjB
