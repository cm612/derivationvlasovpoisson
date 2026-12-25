module

public import ChaosF.Section7.Proofs.SignedIncrRestoreCoreTransition
public import ChaosF.Section7.Proofs.SignedIncrRestoreHomogeneous

@[expose] public section
namespace ChaosF.S7
open Filter
open scoped Topology

/-- The first and second derivatives at unit scale retain the Coulomb
decay outside the core and the sharp, subcritical power inside it. -/
theorem signed_incr_restore_core_unit_jets (Cf : ℝ) (hCf : 0 ≤ Cf) (j : ℕ) (hj : j ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ → ℝ), Cutoff ζ → CutoffBound Cf ζ →
      ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ j (coreForce ζ 1) x‖ ≤
        C*((max 1 ‖x‖)^(2+j))⁻¹*(1+‖x‖⁻¹^(sigmaStar+(j:ℝ)-1)) := by
  obtain ⟨A,hA,hInner⟩ := signed_incr_restore_radial_power_jets (-sigmaStar) j
  obtain ⟨B,hB,hOuter⟩ := signed_incr_restore_radial_power_jets (-3) j
  obtain ⟨D,hD,hTrans⟩ := signed_incr_restore_core_transition Cf hCf
  let C := A+B+D
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro ζ hζ hζB x hx
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  change ‖iteratedFDeriv ℝ j (coreForce ζ 1) x‖ ≤
    C*((max 1 r)^(2+j))⁻¹*(1+r⁻¹^(sigmaStar+(j:ℝ)-1))
  have hw : 0 ≤ r⁻¹^(sigmaStar+(j:ℝ)-1) := by positivity
  have hw₁ : 1 ≤ 1+r⁻¹^(sigmaStar+(j:ℝ)-1) := le_add_of_nonneg_right hw
  by_cases hnear : r < 3/4
  · rw [(signed_incr_restore_core_unit_near ζ hζ x hx hnear).iteratedFDeriv ℝ j |>.eq_of_nhds,
      max_eq_left (by linarith : r ≤ 1),one_pow,inv_one,mul_one]
    have hE : r^(-sigmaStar+1-(j:ℝ))=r⁻¹^(sigmaStar+(j:ℝ)-1) := by
      rw [Real.inv_rpow hr.le,←Real.rpow_neg hr.le]
      congr 1
      ring
    have hI := hInner x hx
    change ‖iteratedFDeriv ℝ j (fun y : Pos => ‖y‖^(-sigmaStar) • y) x‖ ≤
      A*r^(-sigmaStar+1-(j:ℝ)) at hI
    rw [hE] at hI
    refine hI.trans ((mul_le_mul_of_nonneg_right (by unfold C; linarith : A ≤ C) hw).trans ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC
  by_cases hfar : 1 < r
  · rw [(signed_incr_restore_core_unit_far ζ hζ x hfar).iteratedFDeriv ℝ j |>.eq_of_nhds,
      max_eq_right hfar.le]
    have hO := hOuter x hx
    change ‖iteratedFDeriv ℝ j (fun y : Pos => ‖y‖^(-(3:ℝ)) • y) x‖ ≤
      B*r^(-(3:ℝ)+1-(j:ℝ)) at hO
    rw [show -(3:ℝ)+1-(j:ℝ)=-((2+j:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg hr.le,Real.rpow_natCast] at hO
    refine hO.trans ((mul_le_mul_of_nonneg_right (by unfold C; linarith : B ≤ C)
      (by positivity)).trans ?_)
    exact le_mul_of_one_le_right (by positivity) hw₁
  rw [max_eq_left (le_of_not_gt hfar),one_pow,inv_one,mul_one]
  exact (hTrans ζ hζ hζB x (le_of_not_gt hnear) (le_of_not_gt hfar) j hj).trans
    ((by unfold C; linarith : D ≤ C).trans (le_mul_of_one_le_right hC hw₁))

end ChaosF.S7
