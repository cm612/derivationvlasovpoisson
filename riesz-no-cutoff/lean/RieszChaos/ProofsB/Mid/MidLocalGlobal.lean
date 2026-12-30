module

public import RieszChaos.ProofsB.Mid.MidAnnulusDifference

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false

/-- Uniform local finite-difference bounds extend to entire affine
velocity fibres without any additional constant: divide a line segment
into arbitrarily many equal increments. -/
theorem mid_local_global_lip (F : Pos→Pos) {ε C : ℝ} (hε : 0<ε) (hC : 0≤C)
    (H : ∀ x y,‖y-x‖≤ε→‖F y-F x‖≤C*‖y-x‖) :
    ∀ x y,‖F y-F x‖≤C*‖y-x‖ := by
  intro x y
  obtain ⟨n,hn⟩ := exists_nat_gt (‖y-x‖/ε)
  have hn0 : 0<(n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let a := ((n:ℝ)⁻¹) • (y-x)
  have hna : (n:ℝ) • a=y-x := by
    unfold a
    rw [smul_smul,mul_inv_cancel₀ hn0.ne',one_smul]
  have ha : ‖a‖≤ε := by
    unfold a
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),←div_eq_inv_mul]
    apply (div_le_iff₀ hn0).mpr
    have hh := (div_lt_iff₀ hε).mp hn
    linarith
  have hi (m : ℕ) : ‖F (x+(m:ℝ)•a)-F x‖≤(m:ℝ)*(C*‖a‖) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have he : (x+((m+1:ℕ):ℝ)•a)-(x+(m:ℝ)•a)=a := by
        push_cast
        rw [add_smul,one_smul]
        abel
      have hh := H (x+(m:ℝ)•a) (x+((m+1:ℕ):ℝ)•a) (by rwa [he])
      rw [he] at hh
      have hsplit : F (x+((m+1:ℕ):ℝ)•a)-F x=
          (F (x+((m+1:ℕ):ℝ)•a)-F (x+(m:ℝ)•a))+(F (x+(m:ℝ)•a)-F x) := by abel
      rw [hsplit]
      exact (norm_add_le _ _).trans ((add_le_add hh ih).trans_eq (by push_cast; ring))
  have hh := hi n
  rw [hna,add_sub_cancel] at hh
  have hnorm : (n:ℝ)*‖a‖=‖y-x‖ := by
    calc
      _ = ‖(n:ℝ) • a‖ := by simpa only [Real.norm_eq_abs,abs_of_pos hn0] using (norm_smul (n:ℝ) a).symm
      _ = _ := congrArg norm hna
  exact hh.trans_eq (by rw [show (n:ℝ)*(C*‖a‖)=C*((n:ℝ)*‖a‖) by ring,hnorm])

end RieszChaos.ProofsB
