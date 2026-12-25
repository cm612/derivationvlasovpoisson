module
public import ChaosF.Section6.Proofs.CoarseKernelBounds
public import ChaosF.Section6.Proofs.CurrentSignedVisitTime
public import ChaosF.Section6.Proofs.CoarseKernels

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 ChaosF.S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Current occupation weight over just the physical inner step. -/
noncomputable def currentJ (F : Pred) {N : ℕ} (L : Restart N) (A : ℝ) (z z' : Phase) : ℝ :=
  charge N*scRho N/scRf N^3 * ∫ t in Icc L.I.a L.I.b,
    if ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖≤A*scRf N then
      min 1 ‖(F.E.φ F.α L.I.a z).2-(F.E.φ F.α L.I.a z').2‖ else 0

theorem currentJ_eq {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ) (Z : Config N) (i j : Fin N) :
    F.Jw L.I.a Z A (Icc L.I.a L.I.b) i j=currentJ F L A (Z i) (Z j) := rfl

theorem currentJ_nonneg (F : Pred) {N : ℕ} (L : Restart N) (A : ℝ) (z z' : Phase) : 0≤currentJ F L A z z' := by
  unfold currentJ
  exact mul_nonneg (by unfold charge scRho scRf powScale; positivity) (integral_nonneg fun _=>by split_ifs <;> positivity)

theorem currentJ_symm (F : Pred) {N : ℕ} (L : Restart N) (A : ℝ) (z z' : Phase) :
    currentJ F L A z z'=currentJ F L A z' z := by
  simp only [currentJ,norm_sub_rev (F.E.φ _ L.I.a z).1 (F.E.φ _ L.I.a z').1,
    norm_sub_rev (F.E.φ _ L.I.a z).2 (F.E.φ _ L.I.a z').2]

theorem currentJ_meas {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (Λ : ℝ) (hL : L.Ok F Λ) :
    Measurable (Function.uncurry (currentJ F L A)) := by
  obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas L.I.a P Bs T pad Cf cf h hpad
  have hα : F.α ∈ F.hor N := ⟨le_rfl,by
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
    have hh : 0 < scTau N := Real.rpow_pos_of_pos hn _
    linarith⟩
  have hJ : Icc L.I.a L.I.b⊆F.hor N := fun t ht=>⟨hL.start.trans ht.1,
    by linarith [ht.2,hL.suffix,hL.stop,h.ok.length]⟩
  let a := fun p : Phase × Phase => min 1 ‖(F.E.φ F.α L.I.a p.1).2-(F.E.φ F.α L.I.a p.2).2‖
  have ha : Measurable a := by
    have hv : Continuous (fun z : Phase => F.E.φ F.α L.I.a z) := by
      have h' := hc.comp (continuous_id.prodMk (continuous_const (y := F.α)))
      simpa only [Function.comp_def,id_eq,hke F.α hα] using h'
    exact measurable_const.min (((hv.measurable.comp measurable_fst).snd.sub (hv.measurable.comp measurable_snd).snd).norm)
  let g := fun p : (Phase × Phase) × ℝ =>
    if ‖(F.E.φ (k p.2) L.I.a p.1.1).1-(F.E.φ (k p.2) L.I.a p.1.2).1‖ ≤ A*scRf N then a p.1 else 0
  have hg : Measurable g := by
    apply Measurable.ite _ (ha.comp measurable_fst) measurable_const
    exact measurableSet_le ((hc.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).fst.sub
      (hc.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).fst).norm measurable_const
  have hi : Measurable (fun p : Phase × Phase => ∫ t in Icc L.I.a L.I.b, g (p,t)) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc L.I.a L.I.b))).measurable
  have he : Function.uncurry (currentJ F L A) = fun p => charge N*scRho N/scRf N^3 * ∫ t in Icc L.I.a L.I.b, g (p,t) := by
    funext p
    unfold Function.uncurry currentJ
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only [g,a]
    rw [hke t (hJ ht)]
  rw [he]
  exact measurable_const.mul hi


theorem currentJ_mean {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (Λ : ℝ) (hL : L.Ok F Λ) (hA : 0 < A)
    (μ : Measure Phase) [SigmaFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (currentJ F L A z z') ∂μ ≤
      ENNReal.ofReal (K*coarseMassK Cf cf*A^3*charge N*L.I.h*scRho N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  let l := L.I.b-L.I.a
  have hl : 0≤l := sub_nonneg.mpr hL.order
  have hs : L.I.a ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have hwin (t : ℝ) (ht : t ∈ Icc L.I.a L.I.b) : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,hL.start,ht.1],by linarith [h.env.data.pad_pos,h.ok.stop,hL.stop,hL.suffix,ht.2]⟩
  let R := scRf N
  let I := Icc L.I.a L.I.b
  let V := fun z' : Phase => {t ∈ I | ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖ ≤ A*R}
  let D := charge N*scRho N/R^3
  have hD : 0 ≤ D := by unfold D R charge scRho scRf powScale; positivity
  have hx : L.I.a + l = L.I.b := by unfold l; ring
  have hw : Icc L.I.a (L.I.a+l)⊆paddedWindow F.E.T pad := by rw [hx]; exact hwin
  have hv := coarse_ref_occupation h.env.data h.env.flow hs hl hw μ K hK hμ z (A*R) (mul_pos hA hR)
  rw [hx] at hv
  have hpt (z' : Phase) : ENNReal.ofReal (currentJ F L A z z') ≤ ENNReal.ofReal D * volume (V z') := by
    have hc (w : Phase) : ContinuousOn (fun t => F.E.φ t L.I.a w) I := by
      intro t ht
      exact (h.env.flow.deriv L.I.a hs t (hwin t ht) w).continuousAt.continuousWithinAt
    have hNorm : ContinuousOn (fun t => ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖) I :=
      (continuous_fst.comp_continuousOn (hc z)).sub (continuous_fst.comp_continuousOn (hc z')) |>.norm
    have hV : MeasurableSet (V z') :=
      (hNorm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet
    have hfin : volume (V z') ≠ ∞ := ne_of_lt ((measure_mono (show V z' ⊆ I from fun _ ht => ht.1)).trans_lt measure_Icc_lt_top)
    let w := ‖(F.E.φ F.α L.I.a z).2-(F.E.φ F.α L.I.a z').2‖
    have he : (∫ t in I, if ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖ ≤ A*R then min 1 w else 0) =
        ∫ t in I, (V z').indicator (fun _ => min 1 w) t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      change (if ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖ ≤ A*R then min 1 w else 0) = _
      by_cases hl : ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖ ≤ A*R
      · rw [if_pos hl,indicator_of_mem (show t ∈ V z' from ⟨ht,hl⟩)]
      · rw [if_neg hl,indicator_of_notMem (show t ∉ V z' from fun ht' => hl ht'.2)]
    have hb : (∫ t in I, if ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖ ≤ A*R then min 1 w else 0) ≤ (volume (V z')).toReal := by
      rw [he,integral_indicator hV,Measure.restrict_restrict hV,inter_eq_left.mpr (show V z' ⊆ I from fun _ ht => ht.1),setIntegral_const,smul_eq_mul]
      change (volume (V z')).toReal * min 1 w ≤ _
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ENNReal.toReal_nonneg).trans_eq (mul_one _)
    unfold currentJ
    calc
      _ ≤ ENNReal.ofReal (D*(volume (V z')).toReal) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb hD)
      _ = _ := by rw [ENNReal.ofReal_mul hD,ENNReal.ofReal_toReal hfin]
  calc
    _ ≤ ∫⁻ z', ENNReal.ofReal D * volume (V z') ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal D * ∫⁻ z', volume (V z') ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal (K*coarseMassK Cf cf*l*(A*R)^3) := by gcongr
    _ ≤ _ := by
      rw [←ENNReal.ofReal_mul hD]
      apply ENNReal.ofReal_le_ofReal
      have h' := mul_le_mul_of_nonneg_left hL.len (show 0≤K*coarseMassK Cf cf*A^3*charge N*scRho N by
        have := coarseMassK_nonneg Cf cf h.env.data.C_pos.le
        unfold charge scRho powScale
        positivity)
      calc
        _ = (K*coarseMassK Cf cf*A^3*charge N*scRho N)*l := by
          unfold D
          field_simp [show R≠0 from hR.ne']
        _ ≤ (K*coarseMassK Cf cf*A^3*charge N*scRho N)*L.I.h := h'
        _ = _ := by ring
end ChaosF.Proofs
