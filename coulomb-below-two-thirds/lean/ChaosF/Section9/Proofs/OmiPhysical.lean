module

public import ChaosF.Section9.Proofs.OmiProjection
public import ChaosF.Section7.Proofs.OutFarSpeed

/-! # Physical position control between deterministic tests -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

/-- The force bound used for the speed cap, applied directly to the solution. -/
private lemma omi_force_le {K : Pos → Pos} {M : ℝ} (hM0 : 0 ≤ M) (hK : ∀ x, ‖K x‖ ≤ M) {N : ℕ} (hN : 1 ≤ N)
    (Z : Config N) (i : Fin N) : ‖CoulombCutoff.particleForce K Z i‖ ≤ M := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hS : ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖ ≤ (N:ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ M (fun j _ => hK _)).trans ?_
    rw [nsmul_eq_mul]
    have hc : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      have h1 := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right hc hM0
  unfold CoulombCutoff.particleForce
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN0.le)]
  calc (N:ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖ ≤ (N:ℝ)⁻¹ * ((N:ℝ) * M) :=
        mul_le_mul_of_nonneg_left hS (inv_nonneg.2 hN0.le)
    _ = M := by field_simp

lemma omi_physical_modulus {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2 ≤ N) {Z : ℝ → Config N} (hZ : E.Solution Z)
    {s t : ℝ} (hst : s ≤ t) (hgap : t - s ≤ (N : ℝ) ^ (-10 : ℝ))
    (i : Fin N) (hs : ‖(Z s i).2‖ ≤ (N : ℝ) ^ (2 : ℕ)) :
    ‖(Z t i).1 - (Z s i).1‖ ≤ (charge N) ^ 5 := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := by linarith
  have h1 : (1 : ℝ) ≤ N := by linarith
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn _
  have hrad : (N : ℝ)⁻¹ ≤ E.ε N := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hE.beta.2])
  have hK (x : Pos) : ‖E.K N x‖ ≤ 4 * (N : ℝ) ^ 2 := by
    refine (omi_core_bound hE.cut hε x).trans ?_
    refine (div_le_div_of_nonneg_left (by norm_num)
      (show 0 < ((N : ℝ)⁻¹) ^ 2 by positivity)
      (pow_le_pow_left₀ (by positivity) hrad 2)).trans_eq ?_
    rw [inv_pow, div_inv_eq_mul]
  have hv (w : ℝ) : HasDerivAt (fun u => (Z u i).2)
      (CoulombCutoff.particleForce (E.K N) (Z w) i) w :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt w
      ((hasDerivAt_pi.1 (hZ.2 w)) i)
  have hx (w : ℝ) : HasDerivAt (fun u => (Z u i).1) (Z w i).2 w :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt w
      ((hasDerivAt_pi.1 (hZ.2 w)) i)
  have hbound (w : ℝ) (hw : w ∈ Icc s t) : ‖(Z w i).2‖ ≤ (N : ℝ) ^ (5 : ℕ) := by
    have hgap1 : t - s ≤ 1 := hgap.trans (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))
    have hdist : ‖w - s‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw.1)]; linarith [hw.2]
    have hvel : ‖(Z w i).2 - (Z s i).2‖ ≤ 4 * (N : ℝ) ^ 2 * ‖w - s‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ => (hv u).hasDerivWithinAt)
        (fun u _ => omi_force_le (by positivity) hK (by omega) (Z u) i)
        (convex_Icc _ _) (left_mem_Icc.mpr hst) hw
    have hbig := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 3
    have hv' := hvel.trans (mul_le_of_le_one_right (by positivity) hdist)
    nlinarith [norm_sub_norm_le (Z w i).2 (Z s i).2,
      mul_le_mul_of_nonneg_right hbig (sq_nonneg (N : ℝ))]
  have hmove : ‖(Z t i).1 - (Z s i).1‖ ≤ (N : ℝ)^5 * ‖t - s‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun w _ => (hx w).hasDerivWithinAt)
      hbound (convex_Icc _ _) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hmove
  refine (hmove.trans (mul_le_mul_of_nonneg_left hgap (by positivity))).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add hn, charge, ← Real.rpow_neg_one, ← Real.rpow_mul_natCast hn.le]
  norm_num

end ChaosF.Proofs
