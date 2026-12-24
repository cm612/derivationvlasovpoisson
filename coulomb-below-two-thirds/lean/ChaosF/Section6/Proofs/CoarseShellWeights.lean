module
public import ChaosF.Section6.Proofs.CoarseTimeShells
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarse_geom_sum (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    ∑ j ∈ Finset.range n, a^j ≤ (1-a)⁻¹ := by
  have h : Summable (fun j => a^j) := summable_geometric_of_lt_one ha ha1
  exact (h.sum_le_tsum _ (fun j _ => pow_nonneg ha _)).trans_eq (tsum_geometric_of_lt_one ha ha1)

theorem coarse_weight_second_two (R : ℝ) (hR : 0 < R) (k : ℕ) :
    (1+∑ j ∈ Finset.range (k+1), ENNReal.ofReal ((2/(R*2^j))^2)*ENNReal.ofReal ((R*2^j)^2)) =
      ENNReal.ofReal (1+4*((k:ℝ)+1)) := by
  have he (j : ℕ) : ENNReal.ofReal ((2/(R*2^j))^2)*ENNReal.ofReal ((R*2^j)^2) = ENNReal.ofReal 4 := by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp [hR.ne']
    norm_num
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_one,
    ←ENNReal.ofReal_add zero_le_one (by positivity)]
  congr 1
  push_cast
  ring

theorem coarse_weight_second_three (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (k : ℕ) :
    (1+∑ j ∈ Finset.range (k+1), ENNReal.ofReal ((2/(R*2^j))^3)*ENNReal.ofReal ((R*2^j)^2)) ≤ ENNReal.ofReal (17/R) := by
  have he (j : ℕ) : ENNReal.ofReal ((2/(R*2^j))^3)*ENNReal.ofReal ((R*2^j)^2) = ENNReal.ofReal (8/R*(1/2:ℝ)^j) := by
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow]
    field_simp [hR.ne']
    rw [div_pow]
    simp
    field_simp
    norm_num
  simp_rw [he]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun j _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [←Finset.mul_sum]
  have hh := coarse_geom_sum (k+1) (1/2) (by norm_num) (by norm_num)
  norm_num at hh
  have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8/R)
  have hh'' : 1 ≤ 1/R := (le_div_iff₀ hR).mpr (by simpa using hR1)
  exact (add_le_add hh'' hh').trans_eq (by ring)

theorem coarse_weight_fourth_two (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (k : ℕ) :
    (1+∑ j ∈ Finset.range (k+1), ENNReal.ofReal ((2/(R*2^j))^2)*ENNReal.ofReal ((R*2^j)*Real.sqrt (R*2^j))) ≤
      ENNReal.ofReal (17/Real.sqrt R) := by
  have hsR := Real.sqrt_pos.mpr hR
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have he (j : ℕ) : ENNReal.ofReal ((2/(R*2^j))^2)*ENNReal.ofReal ((R*2^j)*Real.sqrt (R*2^j)) = ENNReal.ofReal (4/Real.sqrt R*(1/Real.sqrt 2)^j) := by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    have hy : 0 < R*(2:ℝ)^j := by positivity
    have hsq := Real.sq_sqrt hy.le
    have hh : ((2/(R*2^j))^2)*((R*2^j)*Real.sqrt (R*2^j)) = 4/Real.sqrt (R*2^j) := by
      field_simp [hR.ne', (Real.sqrt_pos.mpr hy).ne']
      nlinarith
    have hpow (j : ℕ) : Real.sqrt ((2:ℝ)^j)=(Real.sqrt 2)^j := by
      induction j with
      | zero => simp
      | succ n ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
    rw [hh,Real.sqrt_mul hR.le,hpow,div_pow]
    field_simp [hsR.ne',hs2.ne']
    simp
  simp_rw [he]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity),←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun j _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [←Finset.mul_sum]
  have hratio : 1/Real.sqrt 2 ≤ 3/4 := by
    rw [div_le_iff₀ hs2]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith
  have hsum : ∑ j ∈ Finset.range (k+1), (1/Real.sqrt 2)^j ≤ 4 := by
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1), (3/4:ℝ)^j := Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (by positivity) hratio _
      _ ≤ _ := by convert coarse_geom_sum (k+1) (3/4) (by norm_num) (by norm_num) using 1 <;> norm_num
  have hh := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4/Real.sqrt R)
  have h1 : 1 ≤ 1/Real.sqrt R := (le_div_iff₀ hsR).mpr (by simpa using (Real.sqrt_le_sqrt hR1))
  exact (add_le_add h1 hh).trans_eq (by ring)
end ChaosF.Proofs
