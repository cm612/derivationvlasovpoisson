module

public import ChaosF.Section7.Proofs.SignedIncrRestoreDyadic
public import ChaosF.Section7.Proofs.SignedIncrRadialJets

@[expose] public section
namespace ChaosF.S7
open Set Metric Filter
open scoped Topology

/-- Away from zero every radial shell inherits the regularity of the fine
force. Non-core shells are constant on a neighborhood of zero. -/
theorem signed_restore_piece_contDiff (φ : ℝ → ℝ) (hφ : RadialCutoff φ)
    (ε : ℝ) (hε : 0 < ε) (D : Pos → Pos)
    (hD : ContDiffOn ℝ 2 D {x | x ≠ 0}) :
    ∀ k, ContDiffOn ℝ 2 (signedRestorePiece φ ε D k) {x | x ≠ 0} ∧
      (k ≠ 0 → ContDiff ℝ 2 (signedRestorePiece φ ε D k)) := by
  obtain ⟨_,_,hcut⟩ := signed_incr_radial_profile_jets φ 1 2 (by norm_num)
    (by norm_num) (hφ.smooth.of_le (by simp))
    (fun r hr => (hφ.inner r hr).trans (hφ.inner 0 (by norm_num)).symm)
    (fun r hr => (hφ.outer r hr).trans (hφ.outer 2 le_rfl).symm)
  have hp (k : ℕ) : ContDiffOn ℝ 2 (signedRestorePrefix φ ε D k) {x | x ≠ 0} := by
    exact ((hcut _ (signed_restore_scale_pos hε k)).1.contDiffOn).smul hD
  intro k
  cases k with
  | zero => exact ⟨hp 0,fun h => (h rfl).elim⟩
  | succ k =>
    have hreg : ContDiffOn ℝ 2 (signedRestorePiece φ ε D (k+1)) {x | x ≠ 0} :=
      (hp (k+1)).sub (hp k)
    refine ⟨hreg,fun _ => contDiff_iff_contDiffAt.2 fun x => ?_⟩
    by_cases hx : x=0
    · subst x
      have hE : signedRestorePiece φ ε D (k+1) =ᶠ[𝓝 (0:Pos)] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (signed_restore_scale_pos hε k))] with y hy
        exact signed_restore_dyadic_inner φ hφ ε hε D k y (by
          have hh : ‖y‖ < signedRestoreScale ε k := by simpa [mem_ball,dist_zero_right] using hy
          exact hh.le)
      exact contDiffAt_const.congr_of_eventuallyEq hE
    · exact hreg.contDiffAt (isOpen_ne.mem_nhds hx)

/-- The derivative of the completed dyadic expansion agrees pointwise
with the sum of the derivatives. At zero only the core piece survives;
no differentiability at zero needs to be added as a hypothesis. -/
theorem signed_restore_dyadic_fderiv (φ : ℝ → ℝ) (hφ : RadialCutoff φ)
    (ε ρ : ℝ) (hε : 0 < ε) (D : Pos → Pos) (n : ℕ)
    (hn : ρ ≤ signedRestoreScale ε n) (hsupp : ∀ x, ρ < ‖x‖ → D x=0)
    (hD : ContDiffOn ℝ 2 D {x | x ≠ 0}) (x : Pos) :
    fderiv ℝ D x = ∑ k ∈ Finset.range (n+1), fderiv ℝ (signedRestorePiece φ ε D k) x := by
  let F := signedRestorePiece φ ε D
  by_cases hx : x=0
  · subst x
    have hCore : F 0 =ᶠ[𝓝 (0:Pos)] D := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (signed_restore_scale_pos hε 0))] with w hw
      have hh : ‖w‖ < signedRestoreScale ε 0 := by simpa [mem_ball,dist_zero_right] using hw
      change φ (‖w‖/signedRestoreScale ε 0) • D w = D w
      rw [hφ.inner _ ((div_le_one₀ (signed_restore_scale_pos hε 0)).2 hh.le),one_smul]
    have hRest (k : ℕ) : fderiv ℝ (F (k+1)) 0 = 0 := by
      have hE : F (k+1) =ᶠ[𝓝 (0:Pos)] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (signed_restore_scale_pos hε k))] with w hw
        have hh : ‖w‖ < signedRestoreScale ε k := by simpa [mem_ball,dist_zero_right] using hw
        exact signed_restore_dyadic_inner φ hφ ε hε D k w hh.le
      rw [hE.fderiv_eq,fderiv_fun_const]
    change fderiv ℝ D 0 = ∑ k ∈ Finset.range (n+1), fderiv ℝ (F k) 0
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n)) ?_]
    · exact hCore.fderiv_eq.symm
    · intro i hi hi₀
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀
      exact hRest k
  · have hDiff (k : ℕ) : DifferentiableAt ℝ (F k) x :=
      (((signed_restore_piece_contDiff φ hφ ε hε D hD k).1.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt
        (by norm_num))
    have hSum : (fun y => ∑ k ∈ Finset.range (n+1), F k y)=D := by
      funext y
      have h := congrFun (signed_restore_dyadic_sum φ hφ ε ρ hε D n hn hsupp) y
      simpa only [F,Finset.sum_apply] using h
    calc
      _ = fderiv ℝ (fun y => ∑ k ∈ Finset.range (n+1), F k y) x :=
        congrArg (fun V => fderiv ℝ V x) hSum.symm
      _ = _ := fderiv_fun_sum (fun k _ => hDiff k)

end ChaosF.S7
