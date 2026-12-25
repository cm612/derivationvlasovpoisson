module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.SparseCells

/-! # Admissible parameter ranges for the three launch balls -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set

lemma lngA_ball_scale {N : ℕ} (hN : 2 ≤ N) (m : ℕ) (hm : 1 ≤ m)
    (y U : ℝ) (hy : sc (-1/2) N ≤ y) (hy' : y ≤ sc (-1/5) N)
    (hU : sc (-1/50) N ≤ U) (hU' : U ≤ sc (1/5) N) :
    y/U ≤ 3 * sc xT N ∧
      ∀ x ∈ ({y/U,y,U} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ m := by
  have h₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le h₁
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < U := (Real.rpow_pos_of_pos hp _).trans_le hU
  have hlow : sc (-7/10) N ≤ y/U := by
    rw [le_div_iff₀ hpos]
    refine (mul_le_mul_of_nonneg_left hU' (Real.rpow_nonneg hp.le _)).trans ?_
    unfold sc
    rw [← Real.rpow_add hp, show (-7/10 : ℝ)+1/5 = -1/2 by norm_num]
    exact hy
  have hhigh : y/U ≤ sc xT N := by
    rw [div_le_iff₀ hpos]
    refine hy'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hU (Real.rpow_nonneg hp.le _)))
    unfold sc
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [xT,eta])
  refine ⟨hhigh.trans (le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) (by norm_num)), ?_⟩
  intro x hx
  rw [← Real.rpow_natCast]
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)).trans hlow,
      hhigh.trans (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [xT,eta] <;> linarith))⟩
  · exact ⟨(Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)).trans hy,
      hy'.trans (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith))⟩
  · exact ⟨(Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)).trans hU,
      hU'.trans (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith))⟩

end ChaosF.Proofs
