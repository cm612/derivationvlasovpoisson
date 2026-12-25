module

public import ChaosF.Section7.RestartDefs

/-! # Scale cancellation for the repeated-source bound -/

@[expose] public section
namespace ChaosF.Proofs

open Set S6 S7

private theorem arr_rep_cancel {N : ℕ} {z R τ h B C D : ℝ}
    (hn : (N:ℝ) ≠ 0) (hz : z ≠ 0) (hR : R ≠ 0) :
    charge N / z^2 * (C*(z/R)^2*(B*((N:ℝ)^3*(τ*R^2)*(charge N^2*τ*h/R)))*D) =
      (C*B*D)*(τ*(τ*h/R)) := by
  unfold charge
  field_simp [hn,hz,hR]
  <;> ring

private theorem arr_rep_floor {N : ℕ} (hn : 2 ≤ N) (F : Pred)
    (hβ : BetaRange F.E.β) :
    (N:ℝ)⁻¹ ≤ F.E.ε N ∧ (N:ℝ)⁻¹ ≤ scTau N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rw [← Real.rpow_neg_one]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le hN (by linarith [hβ.2])
  · exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [eta])

theorem arr_rep_scale {N : ℕ} (hn : 2≤N) (F : Pred) (L : Restart N) (hh : 0≤L.I.h)
    (hβ : BetaRange F.E.β) {A B C D z s : ℝ} (hz : F.E.ε N ≤ z) (hs : s≤(N:ℝ)^3)
    (hA : 0≤A) (hB : B∈Ioc 0 A) (hC : C∈Ioc 0 A) (hD : 0≤D) (hd : D ≤ 12*(1+A)^2) :
    charge N / z^2 * (s*((N:ℝ)^10)⁻¹ +
      C*(z/scRf N)^2*(B*((N:ℝ)^3*(scTau N*scRf N^2)*(charge N^2*scTau N*L.I.h/scRf N)))*D) ≤
      13*(1+A)^4 * (scTau N*(scTau N+scTau N*L.I.h/scRf N)) := by
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hnp : 0 < (N:ℝ) := zero_lt_one.trans_le hn₁
  obtain ⟨hε, hτ⟩ := arr_rep_floor hn F hβ
  have hx : (N:ℝ)⁻¹ ≤ z := hε.trans hz
  have hxp : 0 < z := (inv_pos.mpr hnp).trans_le hx
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hnp _
  have htp : 0 < scTau N := (inv_pos.mpr hnp).trans_le hτ
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hqz : charge N/z^2 ≤ (N:ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hxp)).mpr
    calc
      charge N = (N:ℝ) * ((N:ℝ)⁻¹)^2 := by unfold charge; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) hnp.le
  have hres : charge N / z^2 * (s*((N:ℝ)^10)⁻¹) ≤ scTau N^2 := by
    calc
      _ ≤ charge N / z^2 * ((N:ℝ)^3*((N:ℝ)^10)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)
      _ ≤ (N:ℝ) * ((N:ℝ)^3*((N:ℝ)^10)⁻¹) := mul_le_mul_of_nonneg_right hqz (by positivity)
      _ = ((N:ℝ)^6)⁻¹ := by field_simp
      _ ≤ ((N:ℝ)^2)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_right₀ hn₁ (by decide))
      _ = ((N:ℝ)⁻¹)^2 := by rw [inv_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hτ _
  let k := (1+A)^4
  have hk : 1 ≤ k := one_le_pow₀ (by linarith)
  have hBD : C*B*D ≤ 12*k := by
    have hc : C ≤ 1+A := hC.2.trans (by linarith)
    have hb : B ≤ 1+A := hB.2.trans (by linarith)
    have hB₀ := hB.1.le
    have hC₀ := hC.1.le
    calc
      _ ≤ (1+A)*(1+A)*(12*(1+A)^2) := by gcongr
      _ = _ := by dsimp [k]; ring
  rw [mul_add, arr_rep_cancel hnp.ne' hxp.ne' hR.ne']
  have htail : 0 ≤ scTau N*(scTau N*L.I.h/scRf N) := by positivity
  calc
    _ ≤ scTau N^2 + (12*k)*(scTau N*(scTau N*L.I.h/scRf N)) :=
      add_le_add hres (mul_le_mul_of_nonneg_right hBD htail)
    _ ≤ (13*k)*scTau N^2 + (13*k)*(scTau N*(scTau N*L.I.h/scRf N)) :=
      add_le_add (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
        (mul_le_mul_of_nonneg_right (by linarith) htail)
    _ = _ := by dsimp [k]; ring

end ChaosF.Proofs
