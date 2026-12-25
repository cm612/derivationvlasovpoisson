module

public import ChaosF.Setting.CutoffBound
public import ChaosF.Section7.Proofs.SignedIncrScalarChain
public import ChaosF.Section7.Proofs.SignedIncrRestoreHomogeneous

@[expose] public section
namespace ChaosF.S7
open Set Filter
open scoped Topology

/-- Cutoff derivatives on the transition annulus are uniform over all
profiles satisfying the setup's quantitative cutoff bound. -/
theorem signed_incr_restore_cutoff_jets :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ → ℝ) (Cf : ℝ), 0 ≤ Cf → Cutoff ζ →
      CutoffBound Cf ζ → ∀ x : Pos, 1/2 ≤ ‖x‖ →
      let f := fun y : Pos => ζ ‖y‖
      ContDiffAt ℝ 2 f x ∧
        (∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j f x‖ ≤ C*Cf) := by
  obtain ⟨B,hB,h₁⟩ := signed_incr_restore_norm_jets 1
  obtain ⟨D,hD,h₂⟩ := signed_incr_restore_norm_jets 2
  let C := 1+B+B^2+2*D
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro ζ Cf hCf hζ hBound x hx
  let U : Set Pos := {y | y ≠ 0}
  have hU : IsOpen U := isOpen_ne
  have hp : 0 < ‖x‖ := by linarith
  have hxU : x ∈ U := norm_pos_iff.mp hp
  let c (r : ℝ) := if 0 ≤ r then ζ r else 1
  have hcζ (r : ℝ) (hr : 0 < r) : c =ᶠ[𝓝 r] ζ := by
    filter_upwards [Ioi_mem_nhds hr] with y hy
    exact if_pos (le_of_lt hy)
  have hc : ContDiff ℝ 2 c := by
    refine contDiff_iff_contDiffAt.2 fun r => ?_
    by_cases hr : 0 < r
    · have hζr : ContDiffAt ℝ 2 ζ r :=
        (hζ.smooth.contDiffAt (mem_of_superset (Ioi_mem_nhds hr) Ioi_subset_Ici_self)).of_le (by simp)
      exact hζr.congr_of_eventuallyEq (hcζ r hr)
    · have he : c =ᶠ[𝓝 r] fun _ : ℝ => (1:ℝ) := by
        filter_upwards [Iio_mem_nhds (show r<(3/4:ℝ) by linarith [le_of_not_gt hr])] with y hy
        by_cases hy₀ : 0 ≤ y
        · exact (if_pos hy₀).trans (hζ.one_of_le y hy₀ (le_of_lt hy))
        · exact if_neg hy₀
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hDer (j : ℕ) (hj : j ≤ 3) : ‖iteratedDeriv j c ‖x‖‖ ≤ Cf := by
    have h := hBound j hj ‖x‖ hp.le
    have hzj : ContDiffAt ℝ (j : ℕ) ζ ‖x‖ :=
      (hζ.smooth.contDiffAt (mem_of_superset (Ioi_mem_nhds hp) Ioi_subset_Ici_self)).of_le (by simp)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (0:ℝ)) hzj hp.le] at h
    rw [(hcζ ‖x‖ hp).iteratedDeriv_eq j]
    exact h
  have hζ₁ : ‖deriv c ‖x‖‖ ≤ Cf := by simpa only [iteratedDeriv_one] using hDer 1 (by norm_num)
  have hζ₂ : ‖deriv (deriv c) ‖x‖‖ ≤ Cf := by
    have hh := hDer 2 (by norm_num)
    rwa [show (2:ℕ)=1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hh
  have hNorm : ContDiffOn ℝ 2 (fun y : Pos => ‖y‖) U :=
    fun y hy => (contDiffAt_norm ℝ (show y≠0 from hy)).contDiffWithinAt
  have hB' : ‖fderiv ℝ (fun y : Pos => ‖y‖) x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_one, Nat.cast_one, sub_self, Real.rpow_zero, mul_one]
      using h₁ x hxU
  have hD' : ‖iteratedFDeriv ℝ 2 (fun y : Pos => ‖y‖) x‖ ≤ 2*D := by
    have hh := h₂ x hxU
    rw [show (1:ℝ)-(2:ℕ) = -1 by norm_num, Real.rpow_neg_one] at hh
    refine hh.trans ?_
    have hInv : ‖x‖⁻¹ ≤ (2:ℝ) := calc
      _ ≤ ((1/2:ℝ))⁻¹ := (inv_le_inv₀ hp (by norm_num : (0:ℝ)<1/2)).2 hx
      _ = _ := by norm_num
    exact (mul_le_mul_of_nonneg_left hInv hD).trans_eq (mul_comm D 2)
  obtain ⟨hF,hF₁,hF₂⟩ := signed_incr_scalar_chain c U hU (fun y : Pos => ‖y‖)
    hc hNorm x hxU Cf B (2*D) hCf hB (by positivity) hζ₁ hζ₂ hB' hD'
  have hcomp : c ∘ (fun y : Pos => ‖y‖) = fun y : Pos => ζ ‖y‖ := by
    funext y
    exact if_pos (norm_nonneg y)
  rw [hcomp] at hF hF₁ hF₂
  refine ⟨hF.contDiffAt (hU.mem_nhds hxU),?_⟩
  intro j hj
  interval_cases j
  · rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hζ.mem_Icc _ hp.le).1]
    exact (hζ.mem_Icc _ hp.le).2.trans
      (calc
        (1:ℝ) ≤ Cf := by
          have hh := hBound 0 (by norm_num) 0 le_rfl
          simpa [iteratedDerivWithin_zero,hζ.one_of_le 0 le_rfl (by norm_num)] using hh
        _ ≤ C*Cf := le_mul_of_one_le_left hCf (by unfold C; nlinarith [sq_nonneg B]))
  · exact hF₁.trans (by unfold C; nlinarith [mul_nonneg hCf hD,mul_nonneg hCf (sq_nonneg B)])
  · exact hF₂.trans (by unfold C; nlinarith [mul_nonneg hCf hB])

end ChaosF.S7
