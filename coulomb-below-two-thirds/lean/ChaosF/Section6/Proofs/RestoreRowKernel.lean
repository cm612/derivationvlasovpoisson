module

public import ChaosF.Section6.Proofs.RestorePsi
public import ChaosF.Section6.Proofs.GuardWeights

@[expose] public section
namespace ChaosF.S6

open Set ChaosF.Proofs
open scoped NNReal

private theorem restore_soft_inv (R : ℝ) (hR : 0 < R)
    (x X : Pos) (hx : ‖x-X‖ ≤ 4*R) :
    (R^2+‖x‖^2)⁻¹ ≤ 50*((R+‖X‖)^2)⁻¹ := by
  have ha : 0 < R^2+‖x‖^2 := by positivity
  have h2 : (R+‖x‖)^2 ≤ 2*(R^2+‖x‖^2) := by nlinarith [sq_nonneg (R-‖x‖)]
  have h3 : (R^2+‖x‖^2)⁻¹ ≤ 2*((R+‖x‖)^2)⁻¹ := by
    rw [←one_div,←one_div,←mul_div_assoc,mul_one]
    exact (div_le_div_iff₀ ha (by positivity)).mpr (by simpa using h2)
  exact h3.trans ((mul_le_mul_of_nonneg_left (guard_inv_square_compare R hR x X hx)
    (by norm_num)).trans_eq (by ring))

private theorem restore_hard_inv (R : ℝ) (hR : 0 < R) (x X : Pos)
    (hx : ‖x-X‖ ≤ 4*R) :
    ((R^2+‖x‖^2)^(3/2:ℝ))⁻¹ ≤ 1000*((R+‖X‖)^3)⁻¹ := by
  have ha : 0 < R^2+‖x‖^2 := by positivity
  rw [←Real.rpow_neg ha.le]
  exact (guard_inv_power R ‖x‖ hR (norm_nonneg x)).trans
    ((mul_le_mul_of_nonneg_left (guard_inv_cube_compare R hR x X hx) (by norm_num)).trans_eq (by ring))

/-- A difference of the velocity-gated rows has an inverse-cubic
majorant; the weaker inverse-square tail does not enter this price. -/
theorem restore_row_kernel_diff (F : Pred) {N : ℕ} {L : ℝ≥0}
    (hP : F.P.Ok) (hL : LipschitzWith L F.P.φ)
    (R : ℝ) (x y X v w : Pos) (hR : 0 < R)
    (hRf : R ≤ scYf N) (hRv : R ≤ scYv N) (hVU : scYv N ≤ scUv N)
    (hx : ‖x-X‖ ≤ 4*R) (hy : ‖y-X‖ ≤ 4*R)
    (hv : |‖v‖-‖w‖| ≤ 8*R) :
    let H (u : Pos) := ((R^2+‖u‖^2)^(3/2:ℝ))⁻¹
    let G (u : Pos) := (R*(R^2+‖u‖^2))⁻¹
    |(H x+F.Psi N x v*G x)-(H y+F.Psi N y w*G y)| ≤
      (162000+8400*(L:ℝ))*((R+‖X‖)^3)⁻¹ := by
  dsimp only
  let H (u : Pos) := ((R^2+‖u‖^2)^(3/2:ℝ))⁻¹
  let G (u : Pos) := (R*(R^2+‖u‖^2))⁻¹
  let A := R^2+‖x‖^2
  let B := R^2+‖y‖^2
  let M := R+‖X‖
  let p := F.Psi N x v
  let q := F.Psi N y w
  have hM : 0 < M := by unfold M; positivity
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hX := (abs_norm_sub_norm_le x X).trans hx
  have hY := (abs_norm_sub_norm_le y X).trans hy
  have hd : |‖x‖-‖y‖| ≤ 8*R := by
    have hh := abs_sub_le ‖x‖ ‖X‖ ‖y‖
    rw [abs_sub_comm ‖X‖ ‖y‖] at hh
    linarith
  have hs : ‖x‖+‖y‖ ≤ 8*M := by
    unfold M
    linarith [(abs_le.mp hX).2,(abs_le.mp hY).2,norm_nonneg X]
  have hAi : A⁻¹ ≤ 50*(M^2)⁻¹ := restore_soft_inv R hR x X hx
  have hBi : B⁻¹ ≤ 50*(M^2)⁻¹ := restore_soft_inv R hR y X hy
  have hH : |H x-H y| ≤ 2000*(M^3)⁻¹ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ H x by unfold H; positivity),
      abs_of_nonneg (show 0 ≤ H y by unfold H; positivity)]
    exact (add_le_add (restore_hard_inv R hR x X hx) (restore_hard_inv R hR y X hy)).trans_eq
      (by unfold M; ring)
  have hG : |G x-G y| ≤ 160000*(M^3)⁻¹ := by
    have he : G x-G y = (‖y‖-‖x‖)/R*(‖x‖+‖y‖)*A⁻¹*B⁻¹ := by
      change (R*A)⁻¹-(R*B)⁻¹ = _
      field_simp [hA.ne',hB.ne',hR.ne']
      unfold A B
      ring
    rw [he,abs_mul,abs_mul,abs_mul,abs_div,abs_of_nonneg hR.le,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (inv_nonneg.mpr hA.le),abs_of_nonneg (inv_nonneg.mpr hB.le),abs_sub_comm]
    calc
      _ ≤ (8*R/R)*(8*M)*(50*(M^2)⁻¹)*(50*(M^2)⁻¹) := by
        gcongr
      _ = _ := by field_simp [hR.ne',hM.ne'] <;> ring
  have hpsi : |p-q| *M ≤ 168*(L:ℝ)*R :=
    restore_psi_weight F hP hL R ‖X‖ x y v w hR (norm_nonneg X) hRf hRv hVU hX hY hv
  have hpq : |p-q| ≤ 168*(L:ℝ)*R/M := (le_div_iff₀ hM).mpr hpsi
  have hGx : G x ≤ 50*(M^2)⁻¹/R := by
    change (R*A)⁻¹ ≤ _
    rw [mul_inv,div_eq_mul_inv,mul_comm R⁻¹]
    exact mul_le_mul_of_nonneg_right hAi (inv_nonneg.mpr hR.le)
  have hq := guard_psi_bounds F N hP y w
  have hprod : |p*G x-q*G y| ≤ (160000+8400*(L:ℝ))*(M^3)⁻¹ := by
    rw [show p*G x-q*G y=(p-q)*G x+q*(G x-G y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ G x by unfold G; positivity),abs_of_nonneg hq.1]
    calc
      _ ≤ (168*(L:ℝ)*R/M)*(50*(M^2)⁻¹/R)+160000*(M^3)⁻¹ :=
        add_le_add (mul_le_mul hpq hGx (by positivity) (by positivity))
          ((mul_le_of_le_one_left (abs_nonneg _) hq.2).trans hG)
      _ = _ := by field_simp [hM.ne',hR.ne'] <;> ring
  change |(H x+p*G x)-(H y+q*G y)| ≤ (162000+8400*(L:ℝ))*(M^3)⁻¹
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hH hprod).trans_eq (by ring))

end ChaosF.S6
