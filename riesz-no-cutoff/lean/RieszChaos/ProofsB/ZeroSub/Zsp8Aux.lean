module

public import RieszChaos.Setting.Prelude
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Generic chain-rule bound for `zsp_8_mism` (L8) -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

/-- Directional derivative of `q ↦ K (Φ q.1) (Φ q.2)` on the phase pair space, bounded by the
gradient of `K` at the image pair times the velocity-independent Lipschitz constant of `Φ`. -/
theorem zsp8_dir {K : Phase → Phase → ℝ} {Φ : Phase → Phase}
    (hK : ContDiff ℝ 1 (Function.uncurry K)) (hΦ : ContDiff ℝ 1 Φ) {MΦ : ℝ}
    (hMΦ : ∀ z, ‖fderiv ℝ Φ z‖ ≤ MΦ) (p d : Phase × Phase) :
    ‖fderiv ℝ (fun q : Phase × Phase => K (Φ q.1) (Φ q.2)) p d‖ ≤
      ‖fderiv ℝ (Function.uncurry K) (Φ p.1, Φ p.2)‖ * (MΦ * ‖d‖) := by
  have h1 : HasFDerivAt (fun q : Phase × Phase => Φ q.1)
      ((fderiv ℝ Φ p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) p :=
    (hΦ.differentiable one_ne_zero p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : Phase × Phase => Φ q.2)
      ((fderiv ℝ Φ p.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)) p :=
    (hΦ.differentiable one_ne_zero p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have hΨ := h1.prodMk h2
  have hG := ((hK.differentiable one_ne_zero (Φ p.1, Φ p.2)).hasFDerivAt).comp p hΨ
  have hfd : fderiv ℝ (fun q : Phase × Phase => K (Φ q.1) (Φ q.2)) p =
      (fderiv ℝ (Function.uncurry K) (Φ p.1, Φ p.2)).comp
        (((fderiv ℝ Φ p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)).prod
          ((fderiv ℝ Φ p.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))) := hG.fderiv
  rw [hfd, ContinuousLinearMap.comp_apply]
  have hL : ‖((fderiv ℝ Φ p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)).prod
      ((fderiv ℝ Φ p.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)) d‖ ≤ MΦ * ‖d‖ := by
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    have a1 : ‖(fderiv ℝ Φ p.1) ((ContinuousLinearMap.fst ℝ Phase Phase) d)‖ ≤ MΦ * ‖d‖ :=
      calc ‖(fderiv ℝ Φ p.1) ((ContinuousLinearMap.fst ℝ Phase Phase) d)‖
          ≤ ‖fderiv ℝ Φ p.1‖ * ‖(ContinuousLinearMap.fst ℝ Phase Phase) d‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ MΦ * ‖d‖ := by
            refine mul_le_mul (hMΦ p.1) ?_ (norm_nonneg _) ?_
            · exact norm_fst_le d
            · exact le_trans (norm_nonneg _) (hMΦ p.1)
    have a2 : ‖(fderiv ℝ Φ p.2) ((ContinuousLinearMap.snd ℝ Phase Phase) d)‖ ≤ MΦ * ‖d‖ :=
      calc ‖(fderiv ℝ Φ p.2) ((ContinuousLinearMap.snd ℝ Phase Phase) d)‖
          ≤ ‖fderiv ℝ Φ p.2‖ * ‖(ContinuousLinearMap.snd ℝ Phase Phase) d‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ MΦ * ‖d‖ := by
            refine mul_le_mul (hMΦ p.2) ?_ (norm_nonneg _) ?_
            · exact norm_snd_le d
            · exact le_trans (norm_nonneg _) (hMΦ p.2)
    exact max_le a1 a2
  calc ‖(fderiv ℝ (Function.uncurry K) (Φ p.1, Φ p.2))
        ((((fderiv ℝ Φ p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)).prod
          ((fderiv ℝ Φ p.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))) d)‖
      ≤ ‖fderiv ℝ (Function.uncurry K) (Φ p.1, Φ p.2)‖ * ‖(((fderiv ℝ Φ p.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase)).prod
          ((fderiv ℝ Φ p.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))) d‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (norm_nonneg _)

end RieszChaos.ProofsB
