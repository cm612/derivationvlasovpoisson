module
public import ChaosF.Section6.Proofs.CoarseKernels

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarseJ_nonneg (F : Pred) (N : ℕ) (s A : ℝ) (z z' : Phase) : 0 ≤ coarseJ F N s A z z' := by
  unfold coarseJ
  apply mul_nonneg (by unfold charge scRho scRf powScale; positivity)
  exact integral_nonneg fun t => by split_ifs <;> positivity

theorem coarseB_nonneg (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) : 0 ≤ coarseB F N s z z' := by
  unfold coarseB
  apply mul_nonneg (by unfold charge scTau powScale; positivity)
  exact integral_nonneg fun t => by unfold scRf powScale; positivity

theorem coarseC_nonneg (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) : 0 ≤ coarseC F N s z z' := by
  unfold coarseC
  apply mul_nonneg (by unfold charge scTau powScale; positivity)
  apply integral_nonneg
  intro t
  apply div_nonneg _ (sq_nonneg _)
  unfold Pred.Xi
  split_ifs <;> norm_num

theorem coarseJ_symm (F : Pred) (N : ℕ) (s A : ℝ) (z z' : Phase) : coarseJ F N s A z z' = coarseJ F N s A z' z := by
  simp only [coarseJ,norm_sub_rev (F.E.φ _ s z).1 (F.E.φ _ s z').1,norm_sub_rev (F.E.φ _ s z).2 (F.E.φ _ s z').2]

theorem coarseB_symm (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) : coarseB F N s z z' = coarseB F N s z' z := by
  simp only [coarseB,norm_sub_rev (F.E.φ _ s z).1 (F.E.φ _ s z').1]

theorem coarseC_symm (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) : coarseC F N s z z' = coarseC F N s z' z := by
  simp only [coarseC,Pred.Xi,norm_sub_rev (F.E.φ _ s z).1 (F.E.φ _ s z').1,norm_sub_rev (F.E.φ _ s z).2 (F.E.φ _ s z').2]

theorem coarseJ_mean {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (hA : 0 < A)
    (μ : Measure Phase) [SigmaFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (coarseJ F N s A z z') ∂μ ≤
      ENNReal.ofReal (K*coarseMassK Cf cf*A^3*charge N*scTau N*scRho N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have hwin (t : ℝ) (ht : t ∈ F.hor N) : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,ht.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.ok.order,ht.2]⟩
  let R := scRf N
  let I := F.hor N
  let V := fun z' : Phase => {t ∈ I | ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ A*R}
  let D := charge N*scRho N/R^3
  have hD : 0 ≤ D := by unfold D R charge scRho scRf powScale; positivity
  have hv := coarse_ref_occupation h.env.data h.env.flow hs hτ.le hwin μ K hK hμ z (A*R) (mul_pos hA hR)
  have hpt (z' : Phase) : ENNReal.ofReal (coarseJ F N s A z z') ≤ ENNReal.ofReal D * volume (V z') := by
    have hc (w : Phase) : ContinuousOn (fun t => F.E.φ t s w) I := by
      intro t ht
      exact (h.env.flow.deriv s hs t (hwin t ht) w).continuousAt.continuousWithinAt
    have hNorm : ContinuousOn (fun t => ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖) I :=
      (continuous_fst.comp_continuousOn (hc z)).sub (continuous_fst.comp_continuousOn (hc z')) |>.norm
    have hV : MeasurableSet (V z') :=
      (hNorm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet
    have hfin : volume (V z') ≠ ∞ := ne_of_lt ((measure_mono (show V z' ⊆ I from fun _ ht => ht.1)).trans_lt measure_Icc_lt_top)
    let w := ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖
    have he : (∫ t in I, if ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ A*R then min 1 w else 0) =
        ∫ t in I, (V z').indicator (fun _ => min 1 w) t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      change (if ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ A*R then min 1 w else 0) = _
      by_cases hl : ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ A*R
      · rw [if_pos hl,indicator_of_mem (show t ∈ V z' from ⟨ht,hl⟩)]
      · rw [if_neg hl,indicator_of_notMem (show t ∉ V z' from fun ht' => hl ht'.2)]
    have hb : (∫ t in I, if ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ A*R then min 1 w else 0) ≤ (volume (V z')).toReal := by
      rw [he,integral_indicator hV,Measure.restrict_restrict hV,inter_eq_left.mpr (show V z' ⊆ I from fun _ ht => ht.1),setIntegral_const,smul_eq_mul]
      change (volume (V z')).toReal * min 1 w ≤ _
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ENNReal.toReal_nonneg).trans_eq (mul_one _)
    unfold coarseJ
    calc
      _ ≤ ENNReal.ofReal (D*(volume (V z')).toReal) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb hD)
      _ = _ := by rw [ENNReal.ofReal_mul hD,ENNReal.ofReal_toReal hfin]
  calc
    _ ≤ ∫⁻ z', ENNReal.ofReal D * volume (V z') ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal D * ∫⁻ z', volume (V z') ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal (K*coarseMassK Cf cf*scTau N*(A*R)^3) := by gcongr; exact hv
    _ = _ := by rw [←ENNReal.ofReal_mul hD]; congr 1; unfold D; field_simp [show R ≠ 0 from hR.ne']
end ChaosF.Proofs
