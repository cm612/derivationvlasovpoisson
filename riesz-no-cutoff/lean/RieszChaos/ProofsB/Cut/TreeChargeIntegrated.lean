module

public import RieszChaos.ProofsB.Cut.TreeChargeFactors

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Finset
open scoped ENNReal

set_option maxHeartbeats 500000 in
theorem cut_charge_integrated (D : CutTrial) (n N : ℕ) (s : ℝ)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 D.T) {q : ℕ}
    (f : Fin q → CutChargeIndex N)
    (hf : Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j))))
    (μ : Measure (Config N)) [SFinite μ] (C : ℝ≥0∞)
    (H : ∀ u : Fin q → ℝ, (∀ t, u t ∈ Ioc (20*signm D.row N) (signH D.row N)) →
      (∫⁻ Z, cut_tube_active D n s (cut_charge_forest f hf) (cut_charge_time u)
        (cut_charge_seed f) Z ∂μ) ≤ C) :
    (∫⁻ Z, ENNReal.ofReal (∏ t, cut_charge_piece D n s (f t) Z) ∂μ) ≤
      (ENNReal.ofReal ((N:ℝ)⁻¹))^q * (C * ENNReal.ofReal (signH D.row N)^q) := by
  classical
  let F := fun t : Fin q => cut_charge_fixed D n s (f t)
  let W := fun Z => ∏ t, cut_charge_visits D (f t) Z
  let a := 20*signm D.row N
  let h := signH D.row N
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (signm_pos _ hN).le
  have hF (t : Fin q) : Measurable (Function.uncurry (F t)) := by
    exact (((cut_triple_raw_measurable D n N s hN
      (cut_triple_symbol_continuous D N hN).measurable (f t).1.1 (f t).1.2).comp
      measurable_swap).abs).ennreal_ofReal
  have hW : Measurable W := Finset.measurable_fun_prod _ (fun t _ =>
    (cut_forest_actual_meas D n N hN s _ _ none).mul
      (cut_forest_actual_meas D n N hN s _ _ none))
  have hI (t : Fin q) (Z : Config N) :
      ENNReal.ofReal (cut_row_late D n N s (f t).1.1 (f t).1.2 Z) =
        ∫⁻ u in Ioc a h, F t u Z := by
    unfold cut_row_late
    have hc := (cut_triple_raw_continuousOn D n N hN s hs (f t).1.1 (f t).1.2
      (cut_charge_index_ne (f t)).1 Z (cut_triple_symbol_continuous D N hN)).abs
    have hi := (hc.integrableOn_Icc (μ := volume)).mono_set
      ((Ioc_subset_Ioc_left ha).trans Ioc_subset_Icc_self)
    exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u => abs_nonneg _)
  have hi := cut_charge_weighted_offsets μ ha F hF W hW (C := C)
    (fun u hu => by simpa only [cut_charge_active_factors D n s f hf u,F,W] using H u hu)
  have hpoint (Z : Config N) :
      ENNReal.ofReal (∏ t, cut_charge_piece D n s (f t) Z) ≤
       (ENNReal.ofReal ((N:ℝ)⁻¹))^q * ((∏ t, ∫⁻ u in Ioc a h, F t u Z) * W Z) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun t _ => cut_charge_nonneg D n s (f t) Z)]
    refine (Finset.prod_le_prod fun t _ => cut_charge_weight_le D n s (f t) Z).trans_eq ?_
    simp only [hI,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,W,mul_assoc]
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact mul_le_mul' le_rfl (by simpa only [Fintype.card_fin] using hi)

end RieszChaos.ProofsB
