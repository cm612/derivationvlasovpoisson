module

public import ChaosF.Section7.Proofs.ArrRepeatDefs
public import ChaosF.Section6.Proofs.CoarseLawTransport

/-! # Measurability of the repeated-source tests -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

theorem arr_signed_occ_joint {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s a b : ℝ} (hs : s ∈ paddedWindow T pad) (hab : a ≤ b)
    (hw : Icc a b ⊆ paddedWindow T pad) (r : ℝ) :
    Measurable (fun p : Phase × Phase => signedOcc φ s a b p.1 r p.2) := by
  let c (t : ℝ) := max a (min b t)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcm (t : ℝ) : c t ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hce (t : ℝ) (ht : t ∈ Icc a b) : c t = t := by
    simp [c, min_eq_right ht.2, max_eq_right ht.1]
  have hflow := visit_flow_continuous_on_clock hφ hs c hc (fun t => hw (hcm t))
  have hp₁ : Continuous (fun p : (Phase × Phase) × ℝ => φ (c p.2) s p.1.1) :=
    hflow.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hp₂ : Continuous (fun p : (Phase × Phase) × ℝ => φ (c p.2) s p.1.2) :=
    hflow.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  let g (p : (Phase × Phase) × ℝ) :=
    if ‖(φ (c p.2) s p.1.2).1 - (φ (c p.2) s p.1.1).1‖ ≤ r then (1 : ℝ≥0∞) else 0
  have hg : Measurable g := Measurable.ite (measurableSet_le (hp₂.fst.sub hp₁.fst).norm.measurable
    measurable_const) measurable_const measurable_const
  have he (p : Phase × Phase) : signedOcc φ s a b p.1 r p.2 = ∫⁻ t in Icc a b, g (p,t) := by
    unfold signedOcc
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [g, hce t ht]
  simp_rw [he]
  exact hg.lintegral_prod_right'

private lemma arr_rep_occ_sum_meas {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s a b : ℝ} (hs : s ∈ paddedWindow T pad) (hab : a ≤ b)
    (hw : Icc a b ⊆ paddedWindow T pad) (i : Fin 3)
    (G : Finset ℝ) (coef : ℝ → ℝ≥0∞) (rad : ℝ → ℝ) :
    Measurable (fun w : Fin 3 → Phase => ∑ r ∈ G, coef r * signedOcc φ s a b (w i) (rad r) (w 2)) := by
  let m (w : Fin 3 → Phase) : Phase × Phase := (w i, w 2)
  have hm : Measurable m := (measurable_pi_apply i).prodMk (measurable_pi_apply 2)
  let X (r : ℝ) (w : Fin 3 → Phase) := coef r * signedOcc φ s a b (w i) (rad r) (w 2)
  have hX (r : ℝ) : Measurable (X r) :=
    ((arr_signed_occ_joint hφ hs hab hw (rad r)).comp hm).const_mul (coef r)
  exact Finset.measurable_sum G (f := X) (fun r _ => hX r)

set_option backward.isDefEq.respectTransparency false in
theorem arr_rep_majorant_meas {N : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    {pad Cf cf : ℝ} (h : arr_RepSetup F L b pad Cf cf) (j : Fin 3) (G J : Finset ℝ) :
    Measurable (arr_rep_majorant F L b j G J) := by
  have h₁ : L.I.a ≤ L.I.b + L.I.h := by linarith [h.order, h.hpos]
  have h₂ : F.α ≤ F.θ + scTau N := h.start.trans (h₁.trans h.finish)
  have hW : Icc L.I.a (L.I.b + L.I.h) ⊆ paddedWindow F.E.T pad :=
    (Icc_subset_Icc h.start h.finish).trans h.inside
  let X (w : Fin 3 → Phase) : ℝ≥0∞ := ∑ r ∈ G, ENNReal.ofReal (32*charge N/r^2) *
    signedOcc F.E.φ (L.I.from' b) L.I.a (L.I.b + L.I.h) (w 0) (4*r) (w 2)
  let Y (w : Fin 3 → Phase) : ℝ≥0∞ := ∑ v ∈ J, ENNReal.ofReal (8*charge N*scTau N/v^3) *
    signedOcc F.E.φ (L.I.from' b) F.α (F.θ + scTau N) (w j) (8*v) (w 2)
  have hx : Measurable X :=
    arr_rep_occ_sum_meas h.env.flow h.padded h₁ hW 0 G (fun r => ENNReal.ofReal (32*charge N/r^2)) (fun r => 4*r)
  have hy : Measurable Y :=
    arr_rep_occ_sum_meas h.env.flow h.padded h₂ h.inside j J
      (fun v => ENNReal.ofReal (8*charge N*scTau N/v^3)) (fun v => 8*v)
  have he : arr_rep_majorant F L b j G J = fun w => X w * Y w := by funext w; rfl
  rw [he]
  exact hx.fun_mul hy

theorem arr_rep_speed_meas {N n : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    {pad Cf cf : ℝ} (h : arr_RepSetup F L b pad Cf cf) (R : ℝ) :
    MeasurableSet {w : Fin (n+2) → Phase | arr_rep_speed F L b R w} := by
  have hα : F.α ≤ F.θ + scTau N := by linarith [h.start, h.order, h.hpos, h.finish]
  have hflow := (coarse_reference_transport h.env.data h.env.flow h.padded
    (h.inside (left_mem_Icc.mpr hα))).1
  exact measurableSet_le (((hflow.comp (continuous_apply 0)).sub
    (hflow.comp (continuous_apply 1))).snd.norm.measurable) measurable_const

end ChaosF.Proofs
