module
public import ChaosF.Section5.Proofs.CentralDiagLag

@[expose] public section
namespace ChaosF.Proofs
open Set Classical ChaosF.S5

/-- The four integrated terms of the repeated-source mean, including
the deterministic field part, have the same h/v allowance. -/
theorem central_diag_mean_arith (C B Cf A K L h τ r v d j P V PV : ℝ)
    (hC : 0≤C) (hB : 0≤B) (hCf : 0≤Cf) (hA : 1≤A)
    (hK : 0≤K) (hKL : K≤12*L) (hL : 1≤L)
    (hh : 0<h) (hr : 0<r) (hv : 0<v) (hτ : 0≤τ) (hτ1 : τ≤1) (hvτ : v≤τ)
    (hd : 0≤d) (hdv : d≤v) (hj : 0≤j) (hjB : j≤6*L*h/v)
    (hP : P≤2*(1+4*C*K)*h) (hV : V≤C*(A*r)^3*d)
    (hPV : PV≤2*A^3*r^3*(C*h*d+16*B*K*j)) :
    τ*r^2*(P+2*Cf*h)+2/r*(PV+2*Cf*h*V)≤
      (2*(1+48*C)+2*Cf+4*A^3*(C+1152*B)+4*Cf*C*A^3)*L^2*r^2*h/v := by
  have hv1 : v≤1 := hvτ.trans hτ1
  have hd1 : d≤1 := hdv.trans hv1
  have hL2 : 1≤L^2 := one_le_pow₀ hL
  have hL12 : L≤L^2 := by nlinarith only [mul_le_mul_of_nonneg_left hL (show 0≤L by linarith)]
  have hhv : h≤h/v := (le_div_iff₀ hv).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hv1 hh.le])
  have hPv : P≤2*(1+48*C)*L^2*(h/v) := by
    have hk := mul_le_mul_of_nonneg_left hKL (show 0≤4*C by positivity)
    have h₁ : 2*(1+4*C*K)≤2*(1+48*C)*L := by nlinarith only [hk,hL]
    have h₂ := mul_le_mul_of_nonneg_left hL12 (show 0≤2*(1+48*C) by positivity)
    exact hP.trans ((mul_le_mul_of_nonneg_right (h₁.trans h₂) hh.le).trans (mul_le_mul_of_nonneg_left hhv (by positivity)))
  have hdet : 2*Cf*h≤2*Cf*L^2*(h/v) :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL2) hh.le).trans (mul_le_mul_of_nonneg_left hhv (by positivity))
  have h₁ : τ*r^2*(P+2*Cf*h)≤r^2*((2*(1+48*C)+2*Cf)*L^2*(h/v)) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hPv hdet) (by positivity)).trans ?_
    have he : 2*(1+48*C)*L^2*(h/v)+2*Cf*L^2*(h/v)=(2*(1+48*C)+2*Cf)*L^2*(h/v) := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg r) hτ1) (by positivity)
  have hCd : C*h*d≤C*L^2*(h/v) := by
    have h₀ : C*h*d≤C*h := mul_le_of_le_one_right (by positivity) hd1
    exact h₀.trans ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hL2) hh.le).trans (mul_le_mul_of_nonneg_left hhv (by positivity)))
  have hBj : 16*B*K*j≤1152*B*L^2*(h/v) := by
    calc
      _ ≤ 16*B*(12*L)*(6*L*h/v) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hKL (by positivity)) hjB hj (by positivity)
      _ = _ := by ring
  have h₂ : PV≤2*A^3*r^3*((C+1152*B)*L^2*(h/v)) :=
    hPV.trans ((mul_le_mul_of_nonneg_left (add_le_add hCd hBj) (by positivity)).trans_eq (by ring))
  have h₃ : 2*Cf*h*V≤2*Cf*C*A^3*r^3*L^2*(h/v) := by
    refine (mul_le_mul_of_nonneg_left hV (by positivity)).trans ?_
    have hconst : C*(A*r)^3*d≤C*(A*r)^3 := mul_le_of_le_one_right (by positivity) hd1
    calc
      _ ≤ 2*Cf*h*(C*(A*r)^3) := mul_le_mul_of_nonneg_left hconst (by positivity)
      _ = (2*Cf*C*A^3*r^3)*h := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL2) hh.le).trans (mul_le_mul_of_nonneg_left hhv (by positivity))
  have ht := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (show 0≤2/r by positivity)
  calc
    _ ≤ r^2*((2*(1+48*C)+2*Cf)*L^2*(h/v))+2/r*(2*A^3*r^3*((C+1152*B)*L^2*(h/v))+2*Cf*C*A^3*r^3*L^2*(h/v)) := add_le_add h₁ ht
    _ = _ := by field_simp; ring

end ChaosF.Proofs
