module

public import ChaosF.Section7.Proofs.OutImpBias

/-! # Time modulus for the untruncated reference impulse -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S7

theorem out_imp_modulus {N : ℕ} (hN : 2≤N) (I : Step N) (E : Env)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : I.h = sch1 N)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : Bool) (Z : Config N) (i : Fin N) :
    ∀ u ∈ Icc I.a I.b, ∀ s ∈ Icc I.a I.b,
      ‖farImp E I χ (scD N) b Z u i - farImp E I χ (scD N) b Z s i‖ ≤
        (16+Cf)*(N:ℝ)^2*|u-s| := by
  let K := outForce χ E.ζ (E.ε N) (scD N)
  let X := fun v j => I.path E b v (Z j)
  let Y := fun v => outRow K E.f v (X v) univ i
  have hw := miss_padded hE ht
  have ha := hw (miss_from_mem ht b)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn := zero_lt_one.trans_le hn1
  have hε : 0<E.ε N := by unfold Env.ε coreRadius; positivity
  obtain ⟨hD,hqD,_,_,_,_⟩ := out_imp_scales hN hh
  have hi (v) (hv : v ∈ Icc I.a I.b) : IntervalIntegrable Y volume (I.from' b) v := by
    have hv' := hw hv
    have hsum := IntervalIntegrable.sum (univ.erase i) (fun j _ =>
      (ir_int_kernel hχ hE.cut hE.flow ha ha hv' hε hD (charge N) (Z i) (Z j)).sub
        (ir_E_int hE.data hE.flow ha ha hv' N (Z i)))
    simp only [Finset.sum_fn,Pi.sub_apply] at hsum
    exact hsum
  have heq (v) : farImp E I χ (scD N) b Z v i = ∫ t in I.from' b..v, Y t := by
    unfold Y
    simp_rw [out_univ_row hN]
    rfl
  intro u hu s hs
  rw [heq,heq,intervalIntegral.integral_interval_sub_left (hi u hu) (hi s hs)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  have hv' := uIcc_subset_Icc hs hu (uIoc_subset_uIcc hv)
  have hfield : ‖ChaosF.E E.f v (X v i).1‖ ≤ Cf := by
    have h := hE.data.field_score_derivatives v (hw hv') (X v i) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
  have hq : 0<charge N := inv_pos.mpr hn
  have hkernel (x : Pos) : ‖K x‖ ≤ 16 * (N:ℝ)^2 := by
    refine (xt_out_le hχ hE.cut hε hD x).2.trans ?_
    refine (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hq)
      (pow_le_pow_left₀ hq.le hqD 2)).trans_eq ?_
    rw [charge,inv_pow,div_inv_eq_mul]
  unfold Y
  rw [out_univ_row hN]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ (hfield.trans (le_mul_of_one_le_right hE.data.C_pos.le (one_le_pow₀ hn1)))
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ univ.erase i, charge N * (16*(N:ℝ)^2) := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_smul,Real.norm_of_nonneg hq.le]
      exact mul_le_mul_of_nonneg_left (hkernel _) hq.le
    _ ≤ (N:ℝ)*(charge N*(16*(N:ℝ)^2)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simp)) (by positivity)
    _ = _ := by rw [← mul_assoc,charge,mul_inv_cancel₀ hn.ne',one_mul]

theorem out_imp_mesh_error {N : ℕ} (hN : 2≤N) {h C : ℝ} (hh : h=sch1 N) (hC : 0 ≤ C) :
    C * (N:ℝ)^2 * (N:ℝ)^(-10:ℝ) ≤ C * (h * scD N) := by
  obtain ⟨hD,hqD,hDh,_,_,_⟩ := out_imp_scales hN hh
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn := zero_lt_one.trans_le hn1
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul (hqD.trans hDh) hqD
    (by unfold charge; positivity) (hD.trans_le hDh).le)) hC
  rw [charge,← Real.rpow_neg_one,← Real.rpow_natCast (N:ℝ) 2,← Real.rpow_add hn,← Real.rpow_add hn]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

end ChaosF.Proofs
