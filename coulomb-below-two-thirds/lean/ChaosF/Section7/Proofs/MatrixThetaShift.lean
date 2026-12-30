module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MatrixReferenceMeans
public import ChaosF.Section7.Proofs.ArrTubeSetup
public import ChaosF.Section7.Proofs.ArrTubeNet

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem matrix_theta_shift {N : ℕ} {F : Pred} {s pad Cf cf : ℝ}
    (h : arr_WindowSetup F s N pad Cf cf) (x x' y : Phase)
    (hx : ‖x'-x‖≤scRf N) :
    matrixTheta F N s x' y≤27*matrixTheta F N s x y := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.pop; omega)
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N*scTau N := by unfold charge scTau powScale; positivity
  let J := Icc F.α F.θ
  let u (a : Phase) (t : ℝ) := ((scRf N+‖(F.E.φ t s a).1-(F.E.φ t s y).1‖)^3)⁻¹
  have hcont (a : Phase) : ContinuousOn (u a) J := by
    have hpath (w : Phase) : ContinuousOn (fun t=>F.E.φ t s w) J := by
      intro t ht
      exact (h.env.flow.deriv _ (dns_stop_padded h.env.data.toDensData (h.in_time h.time))
        t (dns_stop_padded h.env.data.toDensData (h.in_time ht)) w).continuousAt.continuousWithinAt
    unfold u
    exact ((continuousOn_const.add (((continuous_fst.comp_continuousOn (hpath a)).sub
      (continuous_fst.comp_continuousOn (hpath y))).norm)).pow 3).inv₀
      (fun t ht=>pow_ne_zero _ (add_pos_of_pos_of_nonneg hR (norm_nonneg _)).ne')
  have hInt (a : Phase) : IntegrableOn (u a) J := (hcont a).integrableOn_compact isCompact_Icc
  have hbound (t : ℝ) (ht : t∈J) : u x' t≤27*u x t := by
    have hflow := arr_tube_flow h.env (h.in_time h.time) (h.in_time ht) h.small (h.gap ht h.time) x' x
    have hf := (norm_fst_le (F.E.φ t s x' - F.E.φ t s x)).trans (hflow.trans (mul_le_mul_of_nonneg_left hx (by norm_num)))
    change ‖(F.E.φ t s x').1-(F.E.φ t s x).1‖≤2*scRf N at hf
    have H := norm_sub_le_norm_sub_add_norm_sub ((F.E.φ t s x).1) ((F.E.φ t s x').1) ((F.E.φ t s y).1)
    rw [norm_sub_rev (F.E.φ t s x).1 (F.E.φ t s x').1] at H
    have hden : scRf N+‖(F.E.φ t s x).1-(F.E.φ t s y).1‖≤
        3*(scRf N+‖(F.E.φ t s x').1-(F.E.φ t s y).1‖) := by
      linarith [norm_nonneg ((F.E.φ t s x').1-(F.E.φ t s y).1)]
    have ha : 0<scRf N+‖(F.E.φ t s x).1-(F.E.φ t s y).1‖ := by positivity
    have hb : 0<scRf N+‖(F.E.φ t s x').1-(F.E.φ t s y).1‖ := by positivity
    unfold u
    have hc := pow_le_pow_left₀ ha.le hden 3
    rw [mul_pow] at hc
    field_simp
    norm_num at hc ⊢
    simpa only [mul_comm (27:ℝ)] using hc
  have hB : coarseB F N s x' y≤27*coarseB F N s x y := by
    unfold coarseB
    have H := setIntegral_mono_on (hInt x') ((hInt x).const_mul 27) measurableSet_Icc hbound
    rw [integral_const_mul] at H
    change charge N*scTau N*(∫ t in J,u x' t)≤27*(charge N*scTau N*(∫ t in J,u x t))
    exact (mul_le_mul_of_nonneg_left H hq).trans_eq (by ring)
  unfold matrixTheta
  by_cases hB₁ : coarseB F N s x y≤1
  · rw [min_eq_right hB₁]
    exact (min_le_right _ _).trans hB
  · rw [min_eq_left (le_of_not_ge hB₁)]
    exact (min_le_left _ _).trans (by norm_num)

end ChaosF.Proofs
