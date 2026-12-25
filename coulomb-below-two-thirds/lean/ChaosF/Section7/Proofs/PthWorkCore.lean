module

public import ChaosF.Section7.Proofs.PthWorkProfile

/-! # A core secant estimate with a uniform cutoff constant -/

@[expose] public section

namespace ChaosF.Proofs

theorem pth_work_core {χ : ℝ → ℝ} (hχ : RadialCutoff χ) :
    ∃ L : ℝ, 0 < L ∧ ∀ C ≥ 0, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound C ζ →
    ∀ ε : ℝ, 0 < ε → ∀ x y : Pos, y ≠ 0 →
      ‖x-y‖ ≤ (max ε ‖y‖)/2 →
      ‖coreForce ζ ε x - coreForce ζ ε y‖ ≤ L * (1+C) * ‖x-y‖ *
        pth_work_profile ε ‖y‖ * ((max ε ‖y‖)^3)⁻¹ := by
  obtain ⟨L,hL,hk⟩ := pair_kernel_secant hχ
  refine ⟨4*L,by positivity,?_⟩
  intro C hC ζ hζ hb ε he x y hy h
  have hr : 0 < max ε ‖y‖ := he.trans_le (le_max_left _ _)
  have hδ : 0 ≤ ‖x-y‖ / max ε ‖y‖ := by positivity
  have hδ' : ‖x-y‖ / max ε ‖y‖ ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith)
  have hxy := (div_mul_cancel₀ ‖x-y‖ hr.ne').symm.le
  refine (hk C hC ζ hζ hb ε (3*ε) he le_rfl x y hy _ hδ hδ' hxy
    (coreForce ζ ε) (by simp)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pth_work_profile_bound he) (by positivity)).trans_eq ?_
  field_simp

end ChaosF.Proofs
