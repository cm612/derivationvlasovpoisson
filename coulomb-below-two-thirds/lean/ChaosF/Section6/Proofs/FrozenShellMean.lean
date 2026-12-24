module

public import ChaosF.Section6.Proofs.FrozenWork
public import ChaosF.Section6.Proofs.FrozenProbe
public import ChaosF.Section6.Proofs.FrozenWeight
public import ChaosF.Section6.Proofs.XvalMeas

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs

set_option maxHeartbeats 800000 in
theorem frozen_shell_measurable {N : ℕ} (F : Pred) (s a b z w K : ℝ) (i j : Fin N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ha : s ≤ a) (hb : b ≤ F.θ) :
    Measurable (frozenShell F s a b z w K i j) := by
  unfold frozenShell
  have hV := (frozen_visit_measure_measurable F s a b z i j P Bs T pad Cf cf h ha hb).ennreal_toReal
  have hW := (xv_speed_meas s i j P Bs T pad Cf cf h).norm
  exact Measurable.ite (measurableSet_lt measurable_const hW) (measurable_const.mul hV) measurable_const

theorem frozen_shell_nonneg {N : ℕ} (F : Pred) (s a b z w K : ℝ) (i j : Fin N)
    (Z : Config N) (hw : 0 ≤ w) (hK : 0 ≤ K) : 0 ≤ frozenShell F s a b z w K i j Z := by
  unfold frozenShell charge
  split_ifs <;> positivity

set_option maxHeartbeats 1200000 in
theorem frozen_shell_mean {N n : ℕ} (F : Pred) (s a b z K D : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (A : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ha : s ≤ a) (hb : b ≤ F.θ) (hz : 0 < z) (hK : 0 ≤ K) (hD : 0 ≤ D)
    [IsProbabilityMeasure (F.pairLaw s Zh M e)]
    (hw : 0 < ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)
    (hprobe : (∫ x, volume.real (frozenVisit F s a b z (M e).1 (M e).2
      (frozenArray Zh M ξ Q ω e x)) ∂(F.pairLaw s Zh M e)) ≤
      D * z^3 / (scRf N^2 * ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖))
    (hweight : jStar N*(min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖/‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)
      ≤ 2*F.Jw s Zh (A+1) (F.hor N) (M e).1 (M e).2) :
    (∫ x, frozenShell F s a b z ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ K (M e).1 (M e).2
      (frozenArray Zh M ξ Q ω e x) ∂(F.pairLaw s Zh M e)) ≤
      (2*K*D/scRho N * F.Jw s Zh (A+1) (F.hor N) (M e).1 (M e).2)*z := by
  let μ := F.pairLaw s Zh M e
  let i := (M e).1
  let j := (M e).2
  let w := ‖(F.rel s Zh i j F.α).2‖
  let Y := frozenArray Zh M ξ Q ω e
  let V (x : Pos × Pos) := volume.real (frozenVisit F s a b z i j (Y x))
  let d := K*charge N*min 1 w/z^2
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hYm : Measurable Y := frozen_array_measurable Zh M ξ Q ω e
  have hm : Measurable (fun x => frozenShell F s a b z w K i j (Y x)) :=
    (frozen_shell_measurable F s a b z w K i j P Bs T pad Cf cf h ha hb).comp hYm
  have hVm : Measurable V :=
    ((frozen_visit_measure_measurable F s a b z i j P Bs T pad Cf cf h ha hb).comp hYm).ennreal_toReal
  have hVi : Integrable V μ := by
    refine Integrable.mono' (integrable_const ((volume (Icc a b)).toReal)) hVm.aestronglyMeasurable ?_
    exact ae_of_all _ (fun x => by
      change ‖(volume (frozenVisit F s a b z i j (Y x))).toReal‖ ≤ _
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono (fun _ ht => ht.1)))
  have hdom (x : Pos × Pos) : frozenShell F s a b z w K i j (Y x) ≤ d*V x := by
    unfold frozenShell
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hd ENNReal.toReal_nonneg
  have hfi : Integrable (fun x => frozenShell F s a b z w K i j (Y x)) μ := by
    refine (hVi.const_mul d).mono' hm.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
    rw [Real.norm_of_nonneg (frozen_shell_nonneg F s a b z w K i j (Y x) hw.le hK)]
    exact hdom x
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hρ : 0 < scRho N := Real.rpow_pos_of_pos hn _
  change (∫ x, frozenShell F s a b z w K i j (Y x) ∂μ) ≤ _
  calc
    _ ≤ ∫ x, d*V x ∂μ := integral_mono hfi (hVi.const_mul d) hdom
    _ = d*(∫ x, V x ∂μ) := integral_const_mul _ _
    _ ≤ d*(D*z^3/(scRf N^2*w)) := mul_le_mul_of_nonneg_left hprobe hd
    _ = (K*D/scRho N*z)*(jStar N*(min 1 w/w)) := by
      unfold d jStar
      field_simp [hR.ne',hρ.ne',hw.ne',hz.ne']
      <;> ring
    _ ≤ (K*D/scRho N*z)*(2*F.Jw s Zh (A+1) (F.hor N) i j) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = _ := by ring

end ChaosF.S6
