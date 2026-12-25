module

public import ChaosF.Section6.Proofs.GuardKernel
public import ChaosF.Section6.Proofs.RestorePsi

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs
open scoped NNReal

/-- The near force on the actual offset array is charged to its own
multiplier row, rather than to an enlarged coarse encounter cutoff. -/
theorem signed_incr_near_force_le_row {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hP : F.P.Ok) (hK : IsTrunc Bs (scRf N) F.KR) (hR : 0<scRf N) (x v : Pos) :
    let R := scRf N
    ‖F.Psi N x v • F.KR x‖ ≤ max 0 (Bs 0)*R*
      (((R^2+‖x‖^2)^(3/2:ℝ))⁻¹+F.Psi N x v/(R*(R^2+‖x‖^2))) := by
  dsimp only
  let R := scRf N
  let p := F.Psi N x v
  let B := max 0 (Bs 0)
  have hp : 0≤p := (guard_psi_bounds F N hP x v).1
  have hB : 0≤B := le_max_left _ _
  have hR' : 0<R := hR
  have hr : 0<R^2+‖x‖^2 := by positivity
  have hcmp : R^2+‖x‖^2 ≤ (R+‖x‖)^2 := by nlinarith [mul_nonneg hR.le (norm_nonneg x)]
  rw [norm_smul,Real.norm_of_nonneg hp]
  calc
    _ ≤ p*(B/(R+‖x‖)^2) := mul_le_mul_of_nonneg_left (guard_KR_norm hK hR x) hp
    _ ≤ p*(B/(R^2+‖x‖^2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB hr hcmp) hp
    _ = B*R*(p/(R*(R^2+‖x‖^2))) := by field_simp [hR'.ne',hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- Changing to an admissible offset array changes the far force only
by a coarse inverse-cubic row. The expanded velocity cutoff does not
enter the actual near term. -/
theorem signed_incr_far_force_close {F : Pred} {N : ℕ} {Bs : ℕ → ℝ} {L : ℝ≥0}
    (hP : F.P.Ok) (hK : IsTrunc Bs (scRf N) F.KR) (hLip : LipschitzWith L F.P.φ)
    (hR : 0<scRf N) (hRf : scRf N ≤ scYf N) (hRv : scRf N ≤ scYv N) (hVU : scYv N ≤ scUv N)
    (x y v w : Pos) (hxy : ‖x-y‖≤4*scRf N) (hv : ‖v-w‖≤8*scRf N) :
    ‖(1-F.Psi N x v) • F.KR x-(1-F.Psi N y w) • F.KR y‖ ≤
      (500*max 0 (Bs 1)+168*(L:ℝ)*max 0 (Bs 0))*scRf N*((scRf N+‖y‖)^3)⁻¹ := by
  let R := scRf N
  let r := ‖y‖
  let a := F.Psi N x v
  let b := F.Psi N y w
  let B := max 0 (Bs 0)
  let D := (R+r)
  have hD : 0<D := by unfold D R; positivity
  have hB : 0≤B := le_max_left _ _
  have ha := guard_psi_bounds F N hP x v
  have hp := restore_psi_weight F hP hLip R r x y v w hR (norm_nonneg y)
    hRf hRv hVU ((abs_norm_sub_norm_le _ _).trans hxy) (by simp [r,R,hR.le])
    ((abs_norm_sub_norm_le _ _).trans hv)
  have he : (1-a) • F.KR x-(1-b) • F.KR y =
      (1-a) • (F.KR x-F.KR y)+(b-a) • F.KR y := by
    module
  change ‖(1-a) • F.KR x-(1-b) • F.KR y‖ ≤ _
  rw [he]
  have h₁ : ‖(1-a) • (F.KR x-F.KR y)‖ ≤ 500*max 0 (Bs 1)*R*(D^3)⁻¹ := by
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ha.1])).trans
      (guard_KR_difference hK hR x y hxy)
  have h₂ : ‖(b-a) • F.KR y‖ ≤ 168*(L:ℝ)*B*R*(D^3)⁻¹ := by
    rw [norm_smul,Real.norm_eq_abs,abs_sub_comm b a]
    have hp' : |a-b| ≤ 168*(L:ℝ)*R/D := (le_div_iff₀ hD).2 hp
    calc
      _ ≤ (168*(L:ℝ)*R/D)*(B/D^2) :=
        mul_le_mul hp' (guard_KR_norm hK hR y) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [hD.ne'] <;> ring
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold B D R r; ring))

end ChaosF.S7
