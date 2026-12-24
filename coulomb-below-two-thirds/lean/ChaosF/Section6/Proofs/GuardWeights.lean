module
public import ChaosF.Section6.Proofs.GuardRows

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem guard_psi_bounds (F : Pred) (N : ℕ) (hP : F.P.Ok) (x v : Pos) :
    0  ≤  F.Psi N x v ∧ F.Psi N x v  ≤  1 := by
  let a := F.P.φ (‖x‖/scYf N)
  let b := F.P.φ (‖x‖/scYv N)
  let c := F.P.φ (‖v‖/scUv N)
  have ha : 0 ≤ a ∧ a ≤ 1 := hP.φ.range (‖x‖/scYf N)
  have hb : 0 ≤ b ∧ b ≤ 1 := hP.φ.range (‖x‖/scYv N)
  have hc : 0 ≤ c ∧ c ≤ 1 := hP.φ.range (‖v‖/scUv N)
  change 0 ≤ a+(1-a)*b*c ∧ a+(1-a)*b*c ≤ 1
  refine ⟨add_nonneg ha.1 (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hb.1) hc.1),?_⟩
  have hbc : b*c ≤ 1 := mul_le_one₀ hb.2 hc.1 hc.2
  calc
    _ = a+(1-a)*(b*c) := by ring
    _  ≤  a+(1-a)*1 := add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr ha.2))
    _ = _ := by ring

theorem guard_psi_le_Xi (F : Pred) (N : ℕ) (hP : F.P.Ok) (hN : 0 < N)
    (x v X V : Pos) (hx : ‖x-X‖ ≤ 4*scRf N) (hv : ‖v-V‖ ≤ 4*scRf N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N) :
    F.Psi N x v ≤ Pred.Xi N X V := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hf0 : 0 < scYf N := Real.rpow_pos_of_pos hn _
  have hy0 : 0 < scYv N := Real.rpow_pos_of_pos hn _
  have hu0 : 0 < scUv N := Real.rpow_pos_of_pos hn _
  have hnx : ‖X‖ ≤ ‖x‖+4*scRf N := by
    have hh := norm_sub_le x (x-X)
    rw [sub_sub_cancel] at hh
    linarith
  have hnv : ‖V‖ ≤ ‖v‖+4*scRf N := by
    have hh := norm_sub_le v (v-V)
    rw [sub_sub_cancel] at hh
    linarith
  unfold Pred.Xi
  by_cases hxf : ‖X‖ ≤ 4*scYf N
  · rw [if_pos hxf]
    have hh := (guard_psi_bounds F N hP x v).2
    split_ifs <;> linarith
  · rw [if_neg hxf,zero_add]
    have hφf : F.P.φ (‖x‖/scYf N)=0 := hP.φ.outer _ ((le_div_iff₀ hf0).mpr (by linarith [lt_of_not_ge hxf]))
    by_cases hxy : ‖X‖ ≤ 4*scYv N ∧ ‖V‖ ≤ 4*scUv N
    · rw [if_pos hxy]
      exact (guard_psi_bounds F N hP x v).2
    · rw [if_neg hxy]
      unfold Pred.Psi
      rw [hφf]
      push_neg at hxy
      by_cases hX : ‖X‖ ≤ 4*scYv N
      · have hφv : F.P.φ (‖v‖/scUv N)=0 := hP.φ.outer _ ((le_div_iff₀ hu0).mpr (by linarith [hxy hX]))
        simp [hφv]
      · have hφy : F.P.φ (‖x‖/scYv N)=0 := hP.φ.outer _ ((le_div_iff₀ hy0).mpr (by linarith [lt_of_not_ge hX]))
        simp [hφy]

theorem guard_dist_compare (R : ℝ) (hR : 0 < R) (x X : Pos) (hx : ‖x-X‖ ≤ 4*R) :
    R+‖X‖ ≤ 5*(R+‖x‖) := by
  have hh := norm_sub_le x (x-X)
  rw [sub_sub_cancel] at hh
  linarith [norm_nonneg x]

theorem guard_inv_cube_compare (R : ℝ) (hR : 0 < R) (x X : Pos) (hx : ‖x-X‖ ≤ 4*R) :
    ((R+‖x‖)^3)⁻¹  ≤  125*((R+‖X‖)^3)⁻¹ := by
  have hposx : 0 < R+‖x‖ := by positivity
  have hposX : 0 < R+‖X‖ := by positivity
  have hh := pow_le_pow_left₀ hposX.le (guard_dist_compare R hR x X hx) 3
  rw [←one_div,←one_div,←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem guard_inv_square_compare (R : ℝ) (hR : 0 < R) (x X : Pos) (hx : ‖x-X‖ ≤ 4*R) :
    ((R+‖x‖)^2)⁻¹  ≤  25*((R+‖X‖)^2)⁻¹ := by
  have hposx : 0 < R+‖x‖ := by positivity
  have hposX : 0 < R+‖X‖ := by positivity
  have hh := pow_le_pow_left₀ hposX.le (guard_dist_compare R hR x X hx) 2
  rw [←one_div,←one_div,←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem guard_inv_power (R r : ℝ) (hR : 0 < R) (hr : 0 ≤ r) :
    (R^2+r^2) ^ (-(3/2:ℝ))  ≤  8*((R+r)^3)⁻¹ := by
  have hx : 0 < (R+r)/2 := by positivity
  have ha : 0 < R^2+r^2 := by positivity
  have h1 : ((R+r)/2)^2 ≤ R^2+r^2 := by nlinarith [sq_nonneg (R-r)]
  have hh := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : 0 ≤ (3/2:ℝ))
  rw [←Real.rpow_natCast_mul hx.le] at hh
  norm_num at hh
  rw [Real.rpow_neg ha.le,←one_div,←one_div,←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos ha _) (by positivity)).mpr
  nlinarith

theorem guard_L_integrand (F : Pred) (N : ℕ) (hP : F.P.Ok) (hN : 0 < N)
    (x v X V : Pos) (hx : ‖x-X‖ ≤ 4*scRf N) (hv : ‖v-V‖ ≤ 4*scRf N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N) :
    (((scRf N^2+‖x‖^2)^(3/2:ℝ))⁻¹ + F.Psi N x v/(scRf N*(scRf N^2+‖x‖^2)))  ≤ 
      1000*((scRf N+‖X‖)^3)⁻¹ + 1000/scRf N*(Pred.Xi N X V/(scRf N+‖X‖)^2) := by
  let R := scRf N
  have hR : 0 < R := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hpsi := guard_psi_le_Xi F N hP hN x v X V hx hv hf hy hu
  have hpsi0 := (guard_psi_bounds F N hP x v).1
  have hXi0 := (guard_Xi_bounds N X V).1
  have ha : 0 < R^2+‖x‖^2 := by positivity
  have h1 : ((R^2+‖x‖^2)^(3/2:ℝ))⁻¹ ≤ 1000*((R+‖X‖)^3)⁻¹ := by
    rw [←Real.rpow_neg ha.le]
    exact (guard_inv_power R ‖x‖ hR (norm_nonneg x)).trans
      ((mul_le_mul_of_nonneg_left (guard_inv_cube_compare R hR x X hx) (by norm_num)).trans_eq (by ring))
  have h2 : (R+‖x‖)^2 ≤ 2*(R^2+‖x‖^2) := by nlinarith [sq_nonneg (R-‖x‖)]
  have h3 : (R^2+‖x‖^2)⁻¹ ≤ 2*((R+‖x‖)^2)⁻¹ := by
    rw [←one_div,←one_div,←mul_div_assoc,mul_one]
    exact (div_le_div_iff₀ ha (by positivity)).mpr (by simpa using h2)
  have h4 : (R^2+‖x‖^2)⁻¹ ≤ 50*((R+‖X‖)^2)⁻¹ := h3.trans ((mul_le_mul_of_nonneg_left (guard_inv_square_compare R hR x X hx) (by norm_num)).trans_eq (by ring))
  have h5 : F.Psi N x v/(R*(R^2+‖x‖^2)) ≤ 1000/R*(Pred.Xi N X V/(R+‖X‖)^2) := by
    calc
      _ = (F.Psi N x v/R)*((R^2+‖x‖^2)⁻¹) := by field_simp [hR.ne',ha.ne']
      _  ≤  (Pred.Xi N X V/R)*(50*((R+‖X‖)^2)⁻¹) :=
        mul_le_mul (div_le_div_of_nonneg_right hpsi hR.le) h4 (by positivity) (by positivity)
      _  ≤  (Pred.Xi N X V/R)*(1000*((R+‖X‖)^2)⁻¹) := by gcongr; norm_num
      _ = _ := by ring
  exact add_le_add h1 h5

end ChaosF.Proofs
