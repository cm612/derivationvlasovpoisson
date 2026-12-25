module

public import ChaosF.Section7.Proofs.ArrLargeWork
public import ChaosF.Section7.Proofs.PthLargeScore
public import ChaosF.Section7.Proofs.PthLargeVelocity
public import ChaosF.Section7.Proofs.PthWorkSlow

/-! # Absolute pair work on one launch without regularity assumptions -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)

theorem pth_large_work (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ κ cq : ℝ)
    (hP : P.Ok) (hN : 2 ≤ N) (hsetup : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hok : L.Ok F Λ) (hsol : F.E.Solution Z) (hκ : 2 ≤ κ) (hr : (N : ℝ)^(-cq) ≤ 1/32)
    (hsmall : 2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 32)
    (hR : 4 * scRf N ≤ scBf N) (b : Bool) (i j : Fin N) (hij : i ≠ j)
    (hQ : 0 < mu F L Z false i j →
      dzQ F L U (Z L.I.a) i j L.I.b = 0 ∧ ∃ Q' : ℝ → Pos, Continuous Q' ∧
        ∀ t ∈ Icc L.I.b L.T',
          HasDerivWithinAt (dzQ F L U (Z L.I.a) i j) (Q' t) (Icc L.I.b L.T') t ∧
          ‖dzQ F L U (Z L.I.a) i j t‖ ≤ (N : ℝ) ^ (-cq) * scRho N ∧
          ‖Q' t‖ ≤ (N : ℝ) ^ (-cq) * scBf N) :
    |pairWork F L Z U b i j| ≤ 224 * (2 + max 0 (Bs 0)) * (4 * |Cf|) *
      ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hp _
  have he : 0 < F.E.ε N := Real.rpow_pos_of_pos hp _
  have hρ : 0 < scRho N := Real.rpow_pos_of_pos hp _
  have h := hsetup b
  have heρ : F.E.ε N ≤ scRho N := by
    unfold Env.ε coreRadius scRho powScale
    apply Real.rpow_le_rpow_of_exponent_le h₁
    norm_num [eta]
    linarith [h.env.beta.1]
  by_cases hw : scBf N / 2 ≤ pth_work_speed F L Z i j b
  · have hv := pth_large_velocity F L Z U P Bs T pad Cf cf Λ hN hsetup hok hP i j
      (fun hm => by
        obtain ⟨_,Q',hcont,hQ'⟩ := hQ hm
        exact ⟨Q',hcont,fun t ht => ⟨(hQ' t ht).1,(hQ' t ht).2.2.trans (by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hr) hb.le)⟩⟩)
      hsmall b
    have hs (hm : 0 < mu F L Z false i j) (t) (ht : t ∈ Icc L.I.b L.T') :
        ‖dzQ F L U (Z L.I.a) i j t‖ ≤ scRho N := by
      obtain ⟨_,_,_,hq⟩ := hQ hm
      exact (hq t ht).2.1.trans (mul_le_of_le_one_left hρ.le (hr.trans (by norm_num)))
    exact arr_large_work F L Z U i j b P Bs T pad Cf cf Λ h hok hN hij hκ
      (by positivity : 0 ≤ 4 * |Cf|) he heρ hv hw
      (pth_large_score F L Z U P Bs T pad Cf cf Λ hN hP hsetup hok hsol i j hs hsmall hR b hw)
  · have hz := pth_work_coef_eq_zero F L Z i j b (h.prof.symm ▸ hP) hb
      ((le_of_not_ge hw).trans (by linarith))
    rw [pth_work_pair]
    simp only [pth_work_fn,hz,inner_zero_right,mul_zero,MeasureTheory.integral_zero,abs_zero]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z hzs => ?_)
    have hz' := he.trans_le (pth_work_shell_range F hN h.env.beta z hzs).1
    unfold Uw charge
    split <;> positivity

end ChaosF.Proofs
