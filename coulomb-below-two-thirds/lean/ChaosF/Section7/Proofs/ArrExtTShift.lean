module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrTubeRequest
public import ChaosF.Section6.Proofs.CoarseKernelBounds

/-! # Stability of the capped tube weight under a receiver shift -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7

private lemma arr_ext_inv_cube_compare {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b ≤ 3 * a) : (a^3)⁻¹ ≤ 27 * (b^3)⁻¹ := by
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (pow_pos ha _) (pow_pos hb _)).mpr
  have hp := pow_le_pow_left₀ hb.le h 3
  nlinarith only [hp]

theorem arr_ext_tshift {N : ℕ} (F : Pred) (s : ℝ) {pad Cf cf : ℝ}
    (h : arr_WindowSetup F s N pad Cf cf) (x y w : Phase) (hxy : ‖x-y‖ ≤ scRf N) :
    min 1 (coarseB F N s x w) ≤ 27 * min 1 (coarseB F N s y w) := by
  let R := scRf N
  let I := Icc F.α F.θ
  let K (z : Phase) (t : ℝ) := ((R + ‖(F.E.φ t s z).1 - (F.E.φ t s w).1‖)^3)⁻¹
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := h.pop; omega)
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hwin (t : ℝ) (ht : t ∈ I) : t ∈ paddedWindow F.E.T pad :=
    dns_stop_padded h.env.data.toDensData (h.in_time ht)
  have hφ (z : Phase) : ContinuousOn (fun t => F.E.φ t s z) I := fun t ht =>
    (h.env.flow.deriv s (hwin s h.time) t (hwin t ht) z).continuousAt.continuousWithinAt
  have hKi (z : Phase) : IntegrableOn (K z) I := by
    have hc : ContinuousOn (K z) I := ((continuousOn_const.add ((hφ z).fst.sub (hφ w).fst).norm).pow 3).inv₀
      (fun t _ => (pow_pos (add_pos_of_pos_of_nonneg hR (norm_nonneg _)) _).ne')
    exact hc.integrableOn_compact isCompact_Icc
  have hPt (t : ℝ) (ht : t ∈ I) : K x t ≤ 27 * K y t := by
    have hmove : ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 2*R :=
      (norm_fst_le (F.E.φ t s x - F.E.φ t s y)).trans
        ((arr_tube_flow h.env (h.in_time h.time) (h.in_time ht) h.small (h.gap ht h.time) x y).trans
          (mul_le_mul_of_nonneg_left hxy (by norm_num)))
    have htri := norm_sub_le_norm_sub_add_norm_sub (F.E.φ t s y).1 (F.E.φ t s x).1 (F.E.φ t s w).1
    rw [norm_sub_rev (F.E.φ t s y).1 (F.E.φ t s x).1] at htri
    apply arr_ext_inv_cube_compare (add_pos_of_pos_of_nonneg hR (norm_nonneg _))
      (add_pos_of_pos_of_nonneg hR (norm_nonneg _))
    linarith only [htri, hmove, norm_nonneg ((F.E.φ t s x).1 - (F.E.φ t s w).1)]
  have hJ : (∫ t in I, K x t) ≤ 27 * ∫ t in I, K y t := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hKi x) ((hKi y).const_mul _) measurableSet_Icc hPt
  have hq : 0 ≤ charge N * scTau N := by unfold charge scTau powScale; positivity
  have hB : coarseB F N s x w ≤ 27 * coarseB F N s y w := by
    change charge N * scTau N * (∫ t in I, K x t) ≤ 27 * (charge N * scTau N * ∫ t in I, K y t)
    exact (mul_le_mul_of_nonneg_left hJ hq).trans_eq (by ring)
  by_cases hy : coarseB F N s y w ≤ 1
  · rw [min_eq_right hy]
    exact (min_le_right _ _).trans hB
  · rw [min_eq_left (le_of_not_ge hy), mul_one]
    exact (min_le_left _ _).trans (by norm_num)

end ChaosF.Proofs
