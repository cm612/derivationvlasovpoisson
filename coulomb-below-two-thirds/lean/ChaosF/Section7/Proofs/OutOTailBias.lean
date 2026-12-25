module

public import ChaosF.Section7.Proofs.OutOTailMeas
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section2.Proofs.ImpBias
public import ChaosF.Section2.Proofs.ImpRows

/-! # Bias and envelope of the weighted exterior kernel -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set S6 S7

private theorem out_o_bias_three (n d K L : ℝ) (hn : 3 ≤ n) (hd : n⁻¹ ≤ d)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (P V : Pos) (hV : ‖V‖ ≤ L)
    (hP : ‖P - (n-1)⁻¹ • V‖ ≤ K*n⁻¹*(d+n⁻¹)) :
    ‖(n-3) • P - V‖ ≤ (2*K+3*L)*d := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n-1 := by linarith
  have hn₃ : 0 ≤ n-3 := by linarith
  have hd₀ : 0 ≤ d := (inv_pos.mpr hn₀).le.trans hd
  have h₁ : (n-3)*n⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hn₀]
    linarith
  have h₂ : 2/(n-1) ≤ 3*d :=
    ((div_le_div_iff₀ hn₁ hn₀).mpr (by linarith) : 2/(n-1) ≤ 3/n).trans
      (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hd (by norm_num))
  have he : (n-3)*(n-1)⁻¹ + 2/(n-1) = 1 := by field_simp; ring
  have heq : (n-3) • P - V =
      (n-3) • (P-(n-1)⁻¹ • V) - (2/(n-1)) • V := by
    rw [smul_sub, smul_smul, sub_sub, ← add_smul, he, one_smul]
  rw [heq]
  calc
    _ ≤ ‖(n-3) • (P-(n-1)⁻¹ • V)‖ + ‖(2/(n-1)) • V‖ := norm_sub_le _ _
    _ = (n-3)*‖P-(n-1)⁻¹ • V‖ + (2/(n-1))*‖V‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hn₃, Real.norm_of_nonneg (by positivity)]
    _ ≤ (n-3)*(K*n⁻¹*(d+n⁻¹)) + (2/(n-1))*L := by gcongr
    _ = (K*((n-3)*n⁻¹))*(d+n⁻¹) + L*(2/(n-1)) := by ring
    _ ≤ (K*1)*(2*d) + L*(3*d) := by gcongr; linarith
    _ = _ := by ring

theorem out_o_tail_bias (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 3 ≤ N → ∀ (E : Env) (I : Step N),
      E.Good pad Cf cf → I.InTime E.T → ∀ d : ℝ, E.ε N ≤ d/16 → charge N ≤ d →
      ∀ (b : Bool) (x : Phase) (w : ℝ → ℝ) (u : ℝ), u ∈ Icc I.a I.b → |w u| ≤ 1 →
      ‖((N:ℝ)-3) • (∫ z, out_o_tail_g E I b χ d w x u z
          ∂RepulsiveChaos.markLaw E.f (I.from' b)) -
        w u • ChaosF.E E.f u (E.φ u (I.from' b) x).1‖ ≤ C*d := by
  let K := 3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf
  let C := 2*max 0 K+3*max 0 Cf+1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro N hn E I hE ht d hεd hqd b x w u hu hw
  have hN : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hn₀ : 0 < (N:ℝ) := by linarith
  have hd : 0 < d := (inv_pos.mpr hn₀).trans_le hqd
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn₀ _
  have hs := miss_padded hE ht (miss_from_mem ht b)
  have hu' := miss_padded hE ht hu
  have hCf := hE.data.C_pos.le
  have hball : 0 ≤ RepulsiveChaos.ballVol := measureReal_nonneg
  have hK : 0 ≤ K := by
    have : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hCf
    dsimp [K]
    positivity
  have hraw := ib_pointwise hχ hE.cut hE.data hE.flow hs hu' hε hεd hd N (by omega) x
  have hV := ro_E_bound hE.data hu' (E.φ u (I.from' b) x).1
  have hb := out_o_bias_three (N:ℝ) d K Cf hN hqd hK hCf _ _ hV hraw
  unfold out_o_tail_g
  rw [integral_smul, smul_comm ((N:ℝ)-3) (w u), ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (2*K+3*Cf)*d := (mul_le_of_le_one_left (norm_nonneg _) hw).trans hb
    _ ≤ _ := by
      dsimp [C]
      rw [max_eq_right hK, max_eq_right hCf]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le

private theorem out_o_tail_kernel {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (v : Pos) :
    ‖outForce χ ζ ε d v‖ ≤ 100 * ((d+‖v‖)^2)⁻¹ := by
  by_cases h : ‖v‖ ≤ d/4
  · rw [xt_out_zero hχ hd h, norm_zero]
    positivity
  · have hv : 0 < ‖v‖ := by linarith [lt_of_not_ge h]
    refine (xt_out_le hχ hζ hε hd v).1.trans ?_
    have hle := pow_le_pow_left₀ (show 0 ≤ d+‖v‖ by positivity)
      (show d+‖v‖ ≤ 10*‖v‖ by linarith [lt_of_not_ge h]) 2
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hle]

theorem out_o_tail_rr_bound {N : ℕ} (hn : 0 < N) (F : Pred) (L : Restart N)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hr : 0 < rr L) (b : Bool) (w : ℝ → ℝ) (x z : Phase) (u : ℝ) (hw : |w u| ≤ 1) :
    ‖out_o_tail_g F.E L.I b χ (rr L) w x u z‖ ≤
      100*charge N*((rr L + ‖(F.E.φ u (L.I.from' b) x - F.E.φ u (L.I.from' b) z).1‖)^2)⁻¹ := by
  have hn₀ : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hq : 0 ≤ charge N := (inv_pos.mpr hn₀).le
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn₀ _
  unfold out_o_tail_g
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hq]
  refine (mul_le_of_le_one_left (mul_nonneg hq (norm_nonneg _)) hw).trans ?_
  refine (mul_le_mul_of_nonneg_left (out_o_tail_kernel hχ hE.cut hε hr _) hq).trans_eq ?_
  rw [Prod.fst_sub]
  ring

end ChaosF.Proofs
