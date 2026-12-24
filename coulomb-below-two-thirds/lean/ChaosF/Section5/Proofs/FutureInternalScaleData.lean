module
public import ChaosF.Section5.Proofs.FutureInternalKernelFacts
public import ChaosF.Section5.Proofs.FutureInternalFresh
public import ChaosF.Section5.Proofs.FuturePriceBins

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- The actual scale A_* dominates both one and Nh³. -/
theorem future_aStep_lower (N : ℕ) (hN : 2≤N) : 1≤S4.aStep N ∧ (N:ℝ)*scH N^3≤S4.aStep N := by
  obtain ⟨hh,_,hd,hq,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hD : 0≤scD N := by unfold scD; positivity
  have hds : 0≤scds N := by unfold scds powScale; positivity
  have ha0 : 0≤a0 (scd N) N := by unfold a0; positivity
  have he : scH N≤S4.aOne N := by
    unfold S4.aOne
    linarith [show 0≤scH N*(charge N/scd N^3)*(scH N+scds N) by positivity]
  constructor
  · unfold S4.aStep
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hh.le.trans he))
  · unfold S4.aStep
    have h := mul_le_mul_of_nonneg_left he (show 0≤(N:ℝ)*scH N^2 by positivity)
    nlinarith only [h]

/-- The two-label and three-label first-price costs for one fixed
upper bin, with past speed enlargement absorbed into the common
coefficient. -/
theorem future_internal_first_scale (N : ℕ) (hN : 1≤N)
    (A h m y u r C V : ℝ) (hA : 0≤A) (hh : 0≤h) (hm : 0≤m)
    (hy : 0<y) (hu : 0<u) (hr : 0<r) (hC : 0≤C) (hV : 1≤V) (huV : u≤V) :
    (256*A*charge N^2/(y^2*u^3))*((N:ℝ)^3*((C*m/N)*(C*h*y^2*u^4))+
      (N:ℝ)^2*(C*(min y r)^2*max y r*u^3))≤
      256*(C^2+C)*V*A*(h*m+r) := by
  have h₁ := future_internal_fresh N hN A h m y u hy hu
  have h₂ := future_internal_repeat N hN A y r u hA hy hr hu
  have hx : (N:ℝ)^3*(A*charge N^2/(y^2*u^3))*(h*y^2*u^4)*(m/N)≤A*h*m*V := h₁.le.trans (mul_le_mul_of_nonneg_left huV (by positivity))
  have h₂' := mul_le_mul_of_nonneg_left h₂ (show 0≤256*C by positivity)
  have h₁' := mul_le_mul_of_nonneg_left hx (show 0≤256*C^2 by positivity)
  calc
    _ = 256*C^2*((N:ℝ)^3*(A*charge N^2/(y^2*u^3))*(h*y^2*u^4)*(m/N))+
          256*C*((N:ℝ)^2*(A*charge N^2/(y^2*u^3))*((min y r)^2*max y r*u^3)) := by ring
    _ ≤ 256*C^2*(A*h*m*V)+256*C*(A*r) := add_le_add h₁' h₂'
    _ ≤ _ := by
      have hV0 : 0≤V := zero_le_one.trans hV
      nlinarith only [mul_nonneg (by positivity : 0≤256*C^2*V*A) hr.le,
        mul_nonneg (by positivity : 0≤256*C*V*A) (mul_nonneg hh hm),
        mul_nonneg (by positivity : 0≤256*C*A*r) (sub_nonneg.mpr hV)]

/-- The three wedge patterns have the uniform bin bound A(hm+r)
with a fixed polynomial in the velocity cap. -/
theorem future_internal_wedge_scale (N : ℕ) (hN : 1≤N)
    (A h m y u z v r C V : ℝ) (hA : 0≤A) (hh : 0<h) (hm : 0≤m)
    (hy : 0<y) (hu : 0<u) (hz : 0<z) (hv : 0<v) (hr : 0<r) (hC : 0≤C)
    (hV : 1≤V) (huV : u≤V) (hvV : v≤V) (hzV : z≤h*V) (hrh : r≤h) (hAh : (N:ℝ)*h^3≤A) :
    (256*h*charge N^2/(y^2*u*z*v))*((N:ℝ)^4*((C*m/N)*(C*h*y^2*u^4)*(C*h*z^2*v^4))+
      (N:ℝ)^3*((C*(min y r)^2*max y r*u^3)*(C*h*z^2*v^4)+
        (C*(min z r)^2*max z r*v^2*V)*(C*h*y^2*u^4)))≤
      256*(C^3+2*C^2)*V^7*A*(h*m+r) := by
  have hV0 : 0≤V := zero_le_one.trans hV
  have hpow3u := pow_le_pow_left₀ hu.le huV 3
  have hpow3v := pow_le_pow_left₀ hv.le hvV 3
  have hpow2u := pow_le_pow_left₀ hu.le huV 2
  have h₁ := future_internal_fresh_wedge N hN A h m y z u v V hA hh.le hm hy hz hu hv hV0 hzV hAh
  have h₂ : (N:ℝ)^3*h^2*charge N^2*r*z*u^2*v^3≤A*V*r*u^2*v^3 := by
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have he : (N:ℝ)^3*charge N^2=N := by unfold charge; field_simp
    calc
      _ = ((N:ℝ)^3*charge N^2)*(h^2*z)*r*u^2*v^3 := by ring
      _ ≤ (N:ℝ)*(h^2*(h*V))*r*u^2*v^3 := by rw [he]; gcongr
      _ = ((N:ℝ)*h^3)*V*r*u^2*v^3 := by ring
      _ ≤ _ := by gcongr
  have hb := future_internal_other_wedge N hN h A z r u v hh.le hA hz hr hu.le hv.le hrh hAh
  have hnorm1 : (N:ℝ)^4*(h*charge N^2/(y^2*z*u*v))*(h*y^2*u^4)*(h*z^2*v^4)*(m/N)≤A*h*m*V^7 := by
    refine h₁.trans ?_
    calc
      _ ≤ A*h*m*V*V^3*V^3 := by gcongr
      _ = _ := by ring
  have hnorm2 : (N:ℝ)^3*(h*charge N^2/(y^2*u*z*v))*((min y r)^2*max y r*u^3)*(h*z^2*v^4)≤A*r*V^7 := by
    calc
      _ = (N:ℝ)^3*h^2*charge N^2*((min y r)^2*max y r/y^2)*z*u^2*v^3 := by field_simp
      _ ≤ (N:ℝ)^3*h^2*charge N^2*r*z*u^2*v^3 := by gcongr; exact (future_joint_radius_arithmetic y r hy hr).1
      _ ≤ A*V*r*u^2*v^3 := h₂
      _ ≤ A*V*r*V^2*V^3 := by gcongr
      _ = A*r*V^6 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have hnorm3 : (N:ℝ)^3*(h*charge N^2/(y^2*u*z*v))*((min z r)^2*max z r*v^2*V)*(h*y^2*u^4)≤A*r*V^7 := by
    calc
      _ = ((N:ℝ)^3*h^2*charge N^2*u^3*v*((min z r)^2*max z r/z))*V := by field_simp
      _ ≤ A*r*u^3*v*V := mul_le_mul_of_nonneg_right hb hV0
      _ ≤ A*r*V^3*V*V := by gcongr
      _ = A*r*V^5 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  calc
    _ = 256*C^3*((N:ℝ)^4*(h*charge N^2/(y^2*z*u*v))*(h*y^2*u^4)*(h*z^2*v^4)*(m/N))+
         256*C^2*((N:ℝ)^3*(h*charge N^2/(y^2*u*z*v))*((min y r)^2*max y r*u^3)*(h*z^2*v^4))+
         256*C^2*((N:ℝ)^3*(h*charge N^2/(y^2*u*z*v))*((min z r)^2*max z r*v^2*V)*(h*y^2*u^4)) := by ring
    _ ≤ 256*C^3*(A*h*m*V^7)+256*C^2*(A*r*V^7)+256*C^2*(A*r*V^7) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hnorm1 (by positivity)) (mul_le_mul_of_nonneg_left hnorm2 (by positivity))) (mul_le_mul_of_nonneg_left hnorm3 (by positivity))
    _ ≤ _ := by nlinarith only [show 0≤256*C^3*V^7*A*r by positivity,show 0≤512*C^2*V^7*A*h*m by positivity]
end ChaosF.Proofs
