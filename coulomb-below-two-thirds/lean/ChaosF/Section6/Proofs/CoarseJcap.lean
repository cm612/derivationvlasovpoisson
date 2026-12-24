module
public import ChaosF.Section6.Proofs.CoarseVisit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarse_ref_visit {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (i j : Fin N) (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal ‖(F.rel s Z i j F.α).2‖ * volume {t ∈ F.hor N | ‖(F.rel s Z i j t).1‖ ≤ r} ≤ ENNReal.ofReal (8*r) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hp := h.env.data.pad_pos
  have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hwin (t : ℝ) (ht : t ∈ F.hor N) : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,ht.1],by linarith [h.ok.stop,h.ok.order,ht.2]⟩
  let x := fun t => (F.rel s Z i j t).1
  let v := fun t => (F.rel s Z i j t).2
  let a := fun t => E F.E.f t (F.path s Z i t).1 - E F.E.f t (F.path s Z j t).1
  have hx (t : ℝ) (ht : t ∈ F.hor N) : HasDerivAt x (v t) t := by
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (h.env.flow.deriv s hs t (hwin t ht) (Z i))).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (h.env.flow.deriv s hs t (hwin t ht) (Z j)))
  have hv (t : ℝ) (ht : t ∈ F.hor N) : HasDerivAt v (a t) t := by
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (h.env.flow.deriv s hs t (hwin t ht) (Z i))).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (h.env.flow.deriv s hs t (hwin t ht) (Z j)))
  have ha (t : ℝ) (ht : t ∈ F.hor N) : ‖a t‖ ≤ Cf*‖x t‖ :=
    sp_E_lip F.E.T pad Cf cf F.E.f h.env.data _ (hwin t ht) _ _
  exact coarse_visit_length F.α (scTau N) r Cf hτ hr h.env.data.C_pos.le hsmall x v a hx hv ha

theorem coarse_Jw_cap {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf A : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (hA : 0 < A) (i j : Fin N) :
    F.Jw s Z A (F.hor N) i j ≤ 8*A*jStar N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  let r := A*scRf N
  let I := F.hor N
  let J := {t ∈ I | ‖(F.rel s Z i j t).1‖ ≤ r}
  let w := ‖(F.rel s Z i j F.α).2‖
  have hw : 0 ≤ w := norm_nonneg _
  have hJ : MeasurableSet J := by
    have hI : IsClosed I := isClosed_Icc
    have hpc (l : Fin N) : ContinuousOn (fun t => F.path s Z l t) I := by
      intro t ht
      have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
      have ht' : t ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,ht.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.ok.order,ht.2]⟩
      exact (h.env.flow.deriv s hs t ht' (Z l)).continuousAt.continuousWithinAt
    have hc : ContinuousOn (fun t => ‖(F.rel s Z i j t).1‖) I := (continuous_fst.comp_continuousOn ((hpc i).sub (hpc j))).norm
    exact (hc.preimage_isClosed_of_isClosed hI isClosed_Iic).measurableSet
  have hJfin : volume J ≠ ∞ := ne_of_lt ((measure_mono (show J ⊆ I from fun _ ht => ht.1)).trans_lt measure_Icc_lt_top)
  have hv := coarse_ref_visit s Z P Bs T pad Cf cf h hpad hsmall i j r (mul_pos hA hR)
  change ENNReal.ofReal w * volume J ≤ ENNReal.ofReal (8*r) at hv
  have hv' : w*(volume J).toReal ≤ 8*r := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hw,ENNReal.toReal_ofReal (by positivity : 0 ≤ 8*r)] at hh
    exact hh
  have hInt : (∫ t in I, if ‖(F.rel s Z i j t).1‖ ≤ A*scRf N then min 1 w else 0) ≤ 8*r := by
    have he : (∫ t in I, if ‖(F.rel s Z i j t).1‖ ≤ A*scRf N then min 1 w else 0) =
      ∫ t in I, J.indicator (fun _ => min 1 w) t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      change (if ‖(F.rel s Z i j t).1‖ ≤ r then min 1 w else 0) = J.indicator (fun _ => min 1 w) t
      by_cases hh : ‖(F.rel s Z i j t).1‖ ≤ r
      · rw [if_pos hh,indicator_of_mem (show t ∈ J from ⟨ht,hh⟩)]
      · rw [if_neg hh,indicator_of_notMem (show t ∉ J from fun ht' => hh ht'.2)]
    rw [he,integral_indicator hJ,Measure.restrict_restrict hJ,inter_eq_left.mpr (show J ⊆ I from fun _ ht => ht.1),setIntegral_const,smul_eq_mul]
    change (volume J).toReal * min 1 w ≤ _
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ENNReal.toReal_nonneg).trans (by linarith [hv'])
  change charge N*scRho N/scRf N^3*(∫ t in I, if ‖(F.rel s Z i j t).1‖ ≤ A*scRf N then min 1 w else 0) ≤ _
  calc
    _ ≤ charge N*scRho N/scRf N^3*(8*r) := mul_le_mul_of_nonneg_left hInt (by unfold charge scRho powScale; positivity)
    _ = _ := by unfold jStar r; field_simp
end ChaosF.Proofs
