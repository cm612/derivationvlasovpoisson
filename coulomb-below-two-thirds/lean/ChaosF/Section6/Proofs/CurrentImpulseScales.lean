module
public import ChaosF.Section6.Proofs.CurrentSignedScaleCore

@[expose] public section
namespace ChaosF.Proofs

/-- The deterministic centring bias and discarded-colour cap are
strictly below the weighted current impulse scale. -/
theorem current_impulse_scales (N : ℕ) (hN : 2≤N) :
    let h := scH N
    let r := curSigR N
    let R := scRf N
    let q := charge N
    let Bq := q/R^2
    let W := (N:ℝ)*h*q/r
    h*(R+r+q)≤3*q/r ∧
      ((N:ℝ)^2*Bq*((N:ℝ)*(2*q*(16/r^2)*h)))*(N:ℝ)^(-10:ℝ)≤32*W := by
  intro h r R q Bq W
  have hn₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : h=(N:ℝ)^(-0.260880:ℝ) := by norm_num [h,scH,powScale,eta]
  have hq : q=(N:ℝ)^(-1:ℝ) := by simp [q,charge,Real.rpow_neg_one]
  have hR : R=(N:ℝ)^(-0.501919:ℝ) := by norm_num [R,scRf,powScale,eta]
  have hr : r=(N:ℝ)^(-0.381060:ℝ) := (cur_sig_raw N hN (7/10) (by norm_num [BetaRange])).1
  have hqr : q/r=(N:ℝ)^(-0.618940:ℝ) := by rw [hq,hr,←Real.rpow_sub hn₀]; norm_num
  have hW : W=(N:ℝ)^(0.120180:ℝ) := by
    unfold W
    rw [hh,hq,hr]
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    rw [←Real.rpow_add hn₀,←Real.rpow_add hn₀,←Real.rpow_sub hn₀]
    norm_num
  have h1 : h*R≤q/r := by rw [hh,hR,hqr,←Real.rpow_add hn₀]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have h2 : h*r≤q/r := by rw [hqr,hh,hr,←Real.rpow_add hn₀]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have h3 : h*q≤q/r := by rw [hqr,hh,hq,←Real.rpow_add hn₀]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  refine ⟨?_,?_⟩
  · calc
      _ = h*R+h*r+h*q := by ring
      _ ≤ q/r+q/r+q/r := add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring
  have hBq : Bq=(N:ℝ)^(0.003838:ℝ) := by unfold Bq; rw [hq,hR,←Real.rpow_natCast,←Real.rpow_mul hn₀.le,←Real.rpow_sub hn₀]; norm_num
  rw [hBq,hq,hr,hh,hW]
  have hEq : (N:ℝ)^2*(N:ℝ)^(0.003838:ℝ)*((N:ℝ)*(2*(N:ℝ)^(-1:ℝ)*(16/((N:ℝ)^(-0.381060:ℝ))^2)*(N:ℝ)^(-0.260880:ℝ)))*(N:ℝ)^(-10:ℝ)=
      32*(N:ℝ)^(-7.494922:ℝ) := by
    have hR2 : ((N:ℝ)^(-0.381060:ℝ))^2=(N:ℝ)^(-0.762120:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hn₀.le]
      norm_num
    have hInv : (16:ℝ)/(N:ℝ)^(-0.762120:ℝ)=16*(N:ℝ)^(0.762120:ℝ) := by
      rw [show (-0.762120:ℝ)=-(0.762120:ℝ) by norm_num,Real.rpow_neg hn₀.le,div_eq_mul_inv,inv_inv]
    rw [hR2,hInv]
    calc
      _ = 32*((N:ℝ)^2*(N:ℝ)^(0.003838:ℝ)*(N:ℝ)*(N:ℝ)^(-1:ℝ)*(N:ℝ)^(0.762120:ℝ)*(N:ℝ)^(-0.260880:ℝ)*(N:ℝ)^(-10:ℝ)) := by ring
      _ = 32*((N:ℝ)^(2:ℝ)*(N:ℝ)^(0.003838:ℝ)*(N:ℝ)^(1:ℝ)*(N:ℝ)^(-1:ℝ)*(N:ℝ)^(0.762120:ℝ)*(N:ℝ)^(-0.260880:ℝ)*(N:ℝ)^(-10:ℝ)) := by rw [Real.rpow_one,show (N:ℝ)^(2:ℝ)=(N:ℝ)^2 from by exact_mod_cast Real.rpow_natCast (N:ℝ) 2]
      _ = _ := by simp only [←Real.rpow_add hn₀]; norm_num
  rw [hEq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)) (by norm_num)

end ChaosF.Proofs
