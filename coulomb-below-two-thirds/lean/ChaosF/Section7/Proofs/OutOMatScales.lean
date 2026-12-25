module

public import ChaosF.Section7.Proofs.OutOMatKernel
public import ChaosF.Section7.Proofs.OutODrowSum

/-! # Size of a step displacement after the gap exclusion -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

theorem out_o_mat_displacement {N : ℕ} (hn : 2 ≤ N) (L : Restart N) (ho : L.Outer) :
    let D := charge N / scZ0 N
    let U := Real.sqrt (L.I.h/likelihoodScale N)
    L.I.h * (L.I.h + a0 L.I.d N) ≤ 3*D ∧ D ≤ U ∧
    L.I.h^2 ≤ powScale (-10000) N ∧ powScale (-10000) N ≤ 1 ∧
    L.I.h * D ≤ scRf N ∧ L.I.h^2 * D ≤ L.I.h * rr L := by
  intro D U
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hh : L.I.h = (N:ℝ)^(-0.219583:ℝ) := by rw [ho.1]; norm_num [sch1,powScale,eta]
  have hd : L.I.d = (N:ℝ)^(-0.390269:ℝ) := by rw [ho.2.1]; norm_num [scd1,powScale,eta]
  have hp : likelihoodScale N = (N:ℝ)^(0.100315:ℝ) := by norm_num [likelihoodScale,eta]
  have hg : powScale (-10000) N = (N:ℝ)^(-0.01:ℝ) := by norm_num [powScale,eta]
  have hr := out_o_mat_radius hn₀ L ho
  have hq : 0 < charge N := inv_pos.mpr hn₀
  have hh₀ : 0 < L.I.h := by rw [hh]; positivity
  have hr₀ : 0 < rr L := by rw [hr]; positivity
  have hg₀ : 0 < powScale (-10000) N := Real.rpow_pos_of_pos hn₀ _
  have hD : D = (N:ℝ)^(-0.2893845:ℝ) := by
    have he : D = rr L*powScale (-10000) N/L.I.h := by
      unfold D scZ0
      rw [show scrr N = rr L by rw [rr,ho.1]; rfl,← ho.1]
      field_simp
    rw [he,hh,hr,hg,← Real.rpow_add hn₀,← Real.rpow_sub hn₀]
    norm_num
  have hU : U = (N:ℝ)^(-0.159949:ℝ) := by
    rw [show U = Real.sqrt (L.I.h/likelihoodScale N) from rfl,hh,hp,Real.sqrt_eq_rpow,
      ← Real.rpow_sub hn₀,← Real.rpow_mul hn₀.le]
    norm_num
  rw [hU,hD,hh,hd,hg,hr,← Real.rpow_mul_natCast hn₀.le]
  refine ⟨?_,Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num),
    Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num),?_,?_⟩
  · unfold a0 scD charge
    rw [hp,← Real.rpow_mul hn₀.le,← Real.rpow_add hn₀,← Real.rpow_neg_one,
      ← Real.rpow_mul_natCast hn₀.le,← Real.rpow_sub hn₀,mul_add,mul_add,
      ← Real.rpow_add hn₀,← Real.rpow_add hn₀,← Real.rpow_add hn₀]
    rw [show (3:ℝ) = 1 + (1+1) by norm_num,add_mul,add_mul,one_mul]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
      (add_le_add (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
        (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)))
  · rw [← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  · rw [← Real.rpow_add hn₀,← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)

end ChaosF.Proofs
