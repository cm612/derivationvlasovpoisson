module
public import ChaosF.Section6.Proofs.CoarseDispKernel
public import ChaosF.Section6.Proofs.CoarseScales
public import ChaosF.Section6.Proofs.CoarseFastIntegral

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarseDisp_cap {F : Pred} {N : ℕ} (s t : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (ht : t ∈ F.hor N) (z z' : Phase) :
    ‖coarseDispPrimitive F N s t z z'‖ ≤
      charge N*scTau N*max 0 (Bs 0)*(scTau N/scYv N^2+4*(scTau N+64/(scUv N*scYf N))) := by
  let R := scRf N
  let τ := scTau N
  let Y := scYf N
  let Yv := scYv N
  let U := scUv N
  let B := max 0 (Bs 0)
  let I := F.hor N
  let V := Icc F.α t
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hp1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N from le_trans (by decide : 1≤2) h.two)
  obtain ⟨hR,_,hτ,hτ1,_⟩ := coarse_scale_bounds N h.two
  have hY : 0 < Y := Real.rpow_pos_of_pos hp _
  have hY1 : Y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num [eta])
  have hYv : 0 < Yv := Real.rpow_pos_of_pos hp _
  have hU : 0 < U := Real.rpow_pos_of_pos hp _
  have hB : 0 ≤ B := le_max_left _ _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hsub : V ⊆ I := fun u hu => ⟨hu.1,hu.2.trans ht.2⟩
  have hTI : volume I = ENNReal.ofReal τ := by unfold I Pred.hor τ; rw [Real.volume_Icc]; congr 1; ring
  let w := ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖
  let g := coarseDispForce F N s z z'
  have hmain : ENNReal.ofReal ‖∫ u in V, g u‖ ≤ ENNReal.ofReal (B*(τ/Yv^2+4*(τ+64/(U*Y)))) := by
    rw [ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm g).trans ?_
    simp_rw [←ofReal_norm]
    refine (lintegral_mono_set hsub).trans ?_
    by_cases hw : w ≤ U
    · have hpt (u : ℝ) : ‖g u‖ ≤ B/Yv^2 := by
        by_cases hx : ‖(F.E.φ u s z).1-(F.E.φ u s z').1‖ ≤ Yv
        · have hz := coarseDispForce_zero_slow s P Bs T pad Cf cf h hP z z' u hx hw
          change ‖coarseDispForce F N s z z' u‖ ≤ _
          rw [hz,norm_zero]; positivity
        · refine (coarseDispForce_bound s P Bs T pad Cf cf h hP z z' u).trans ?_
          apply div_le_div_of_nonneg_left hB (by positivity)
          exact pow_le_pow_left₀ hYv.le (by linarith [lt_of_not_ge hx]) _
      calc
        _ ≤ ∫⁻ u in I, ENNReal.ofReal (B/Yv^2) := lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hpt u)
        _ = ENNReal.ofReal (B/Yv^2*τ) := by rw [lintegral_const,Measure.restrict_apply_univ,hTI,←ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc
            _ = B*(τ/Yv^2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hB
    · have hw' : U < w := lt_of_not_ge hw
      obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
      let d := fun u => ‖(F.E.φ (k u) s z).1-(F.E.φ (k u) s z').1‖
      have dC : Continuous d := ((hc.comp (continuous_const.prodMk continuous_id)).fst.sub
        (hc.comp (continuous_const.prodMk continuous_id)).fst).norm
      have hOcc (r : ℝ) (hr : Y ≤ r) : volume {u ∈ I | d u ≤ r} ≤ ENNReal.ofReal ((8/U)*r) := by
        have hr0 : 0 < r := hY.trans_le hr
        let i : Fin N := ⟨0,by have := h.two; omega⟩
        let j : Fin N := ⟨1,by have := h.two; omega⟩
        have hij : j ≠ i := by intro hh; have := congrArg Fin.val hh; contradiction
        let Z : Config N := fun l => if l=i then z else z'
        have hi : Z i=z := if_pos rfl
        have hj : Z j=z' := if_neg hij
        have hh := coarse_ref_visit s Z P Bs T pad Cf cf h hpad hsmall i j r hr0
        change ENNReal.ofReal ‖(F.E.φ F.α s (Z i)).2-(F.E.φ F.α s (Z j)).2‖*
          volume {u ∈ I | ‖(F.E.φ u s (Z i)).1-(F.E.φ u s (Z j)).1‖ ≤ r} ≤ _ at hh
        rw [hi,hj] at hh
        have he : {u ∈ I | ‖(F.E.φ u s z).1-(F.E.φ u s z').1‖ ≤ r} = {u ∈ I | d u ≤ r} := by
          ext u
          refine ⟨fun hu => ⟨hu.1,?_⟩,fun hu => ⟨hu.1,?_⟩⟩
          · simpa only [d,hke u hu.1] using hu.2
          · simpa only [d,hke u hu.1] using hu.2
        rw [he] at hh
        have hmul : volume {u ∈ I | d u ≤ r}*ENNReal.ofReal U ≤ ENNReal.ofReal (8*r) := by
          refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hw'.le) (volume {u ∈ I | d u ≤ r})).trans ?_
          rw [mul_comm]
          exact hh
        have hdiv : volume {u ∈ I | d u ≤ r} ≤ ENNReal.ofReal (8*r)/ENNReal.ofReal U :=
          (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hU))) (Or.inl ENNReal.ofReal_ne_top)).mpr hmul
        rw [←ENNReal.ofReal_div_of_pos hU] at hdiv
        exact hdiv.trans_eq (by congr 1; ring)
      have hf := coarse_fast_integral I measurableSet_Icc d dC.measurable (fun _ => norm_nonneg _) Y (8/U) τ hY hY1 (by positivity) hτ.le hTI.le hOcc
      have hpoint (u : ℝ) (hu : u∈I) :
          ‖g u‖ ≤ (4*B)*((Y+d u)^2)⁻¹ := by
        have he : d u = ‖(F.E.φ u s z).1-(F.E.φ u s z').1‖ := by unfold d; rw [hke u hu]
        by_cases hx : ‖(F.E.φ u s z).1-(F.E.φ u s z').1‖ ≤ Y
        · have hz := coarseDispForce_zero_small s P Bs T pad Cf cf h hP z z' u hx
          change ‖coarseDispForce F N s z z' u‖ ≤ _
          rw [hz,norm_zero]; positivity
        · refine (coarseDispForce_bound s P Bs T pad Cf cf h hP z z' u).trans ?_
          rw [he,←div_eq_mul_inv]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          have hcomp : Y+‖(F.E.φ u s z).1-(F.E.φ u s z').1‖ ≤ 2*(R+‖(F.E.φ u s z).1-(F.E.φ u s z').1‖) := by
            linarith [lt_of_not_ge hx,hR]
          have hs := pow_le_pow_left₀ (by positivity : 0 ≤ Y+‖(F.E.φ u s z).1-(F.E.φ u s z').1‖) hcomp 2
          nlinarith [mul_le_mul_of_nonneg_left hs hB]
      calc
        _ ≤ ∫⁻ u in I, ENNReal.ofReal ((4*B)*((Y+d u)^2)⁻¹) := lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => ENNReal.ofReal_le_ofReal (hpoint u hu))
        _ = ENNReal.ofReal (4*B)*∫⁻ u in I, ENNReal.ofReal (((Y+d u)^2)⁻¹) := by
          simp_rw [ENNReal.ofReal_mul (show 0 ≤ 4*B by positivity)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (4*B)*ENNReal.ofReal (τ+8*(8/U)/Y) := mul_le_mul_right hf _
        _ ≤ _ := by
          rw [←ENNReal.ofReal_mul (show 0 ≤ 4*B by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have he : 8*(8/U)/Y=64/(U*Y) := by ring
          rw [he]
          nlinarith [mul_nonneg hB (show 0 ≤ τ/Yv^2 by positivity)]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
  rw [ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal (by positivity)] at hreal
  unfold coarseDispPrimitive
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hq hτ.le)]
  exact (mul_le_mul_of_nonneg_left hreal (mul_nonneg hq hτ.le)).trans_eq (by unfold τ B Yv U Y; ring)
end ChaosF.Proofs
