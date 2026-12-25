module

public import ChaosF.Section7.Proofs.PthWorkCore
public import ChaosF.Section6.Proofs.PairCapKernel

/-! # Comparison at the closer endpoint of a pair of fine-force evaluations -/

@[expose] public section

namespace ChaosF.Proofs

open S6

lemma pth_work_large {r d B J : ℝ} (hr : 0 < r) (hd : r/2 ≤ d) (hB : 0 ≤ B)
    (hJ : 1 ≤ J) : B/r^2 + B/r^2 ≤ 4*B*d*J*(r^3)⁻¹ := by
  have hd₀ : 0 ≤ d := by linarith
  calc
    _ = 4*B*(r/2)*1*(r^3)⁻¹ := by field_simp; ring
    _ ≤ _ := by gcongr

lemma pth_work_smooth {N : ℕ} {F : Pred} {Bs : ℕ → ℝ}
    (hs : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N)
    (x y : Pos) (h : ‖x-y‖ ≤ max (F.E.ε N) ‖y‖ / 2) :
    ‖F.Kt x - F.Kt y‖ ≤ 8 * max 0 (Bs 1) * ‖x-y‖ * pth_work_profile (F.E.ε N) ‖y‖ *
      ((max (F.E.ε N) ‖y‖)^3)⁻¹ := by
  have hr := hε.trans_le hρ
  have htr : IsTrunc Bs (scRho N) F.Kt := ⟨hs.smooth,hs.radial,hs.outside,hs.bounds⟩
  have hmax : max (F.E.ε N) ‖y‖ ≤ scRho N + ‖y‖ :=
    max_le (by linarith [norm_nonneg y]) (by linarith)
  have hm := hε.trans_le (le_max_left (F.E.ε N) ‖y‖)
  refine (pth_regular_kernel htr hr x y y (by linarith)
    (by rw [sub_self,norm_zero]; positivity)).trans ?_
  exact mul_le_mul (le_mul_of_one_le_right (by positivity) (pth_work_profile_one _ _))
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le hmax 3)) (by positivity)
    (by have := zero_le_one.trans (pth_work_profile_one (F.E.ε N) ‖y‖); positivity)

theorem pth_work_fine {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (Bs : ℕ → ℝ)
    (pad Cf cf : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {N : ℕ} (F : Pred), F.E.Good pad Cf cf →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt → 0 < F.E.ε N → F.E.ε N ≤ scRho N →
      ∀ x y : Pos, y ≠ 0 → ‖y‖ ≤ ‖x‖ →
      ‖fineK F.E F.Kt N x - fineK F.E F.Kt N y‖ ≤
        A * ‖x-y‖ * pth_work_profile (F.E.ε N) ‖y‖ * ((max (F.E.ε N) ‖y‖)^3)⁻¹ := by
  obtain ⟨L,hL,hk⟩ := pth_work_core hχ
  let B := 2 + max 0 (Bs 0)
  let A := max (4*B) (L * (1+Cf) + 8 * max 0 (Bs 1))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A,lt_of_lt_of_le (by positivity : 0 < 4*B) (le_max_left _ _),?_⟩
  intro N F hE hs hε hρ x y hy hyx
  have hr := hε.trans_le (le_max_left (F.E.ε N) ‖y‖)
  have hJ := pth_work_profile_one (F.E.ε N) ‖y‖
  have hJ₀ := zero_le_one.trans hJ
  rcases le_total ‖x-y‖ (max (F.E.ε N) ‖y‖ / 2) with h|h
  · have hcore := hk Cf hE.data.C_pos.le _ hE.cut hE.core _ hε x y hy h
    have hsm := pth_work_smooth hs hε hρ x y h
    unfold fineK
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add hcore hsm).trans ?_)
    rw [← add_mul,← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hJ₀) (by positivity)
  · have hx : ‖fineK F.E F.Kt N x‖ ≤ B / (max (F.E.ε N) ‖y‖)^2 := by
      refine (cap_fine_bound hE.cut hs hε hρ x).trans ?_
      exact div_le_div_of_nonneg_left hB.le (by positivity)
        (pow_le_pow_left₀ hr.le (max_le_max_left _ hyx) 2)
    refine (norm_sub_le _ _).trans
      ((add_le_add hx (cap_fine_bound hE.cut hs hε hρ y)).trans ?_)
    refine (pth_work_large hr h hB.le hJ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hJ₀) (by positivity)

end ChaosF.Proofs
