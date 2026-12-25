module
public import ChaosF.Section4.Proofs.FdiffRegSmall
public import ChaosF.Section4.Proofs.CappedMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- The narrow free groups can be tested at radius 50 d; the gap
between 260880 + 2*370559 and one million absorbs the fixed radius. -/
theorem regular_flight_scales :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      50*scd N ≤ scH N ∧
      (N:ℝ)*scH N*(50*scd N)^2≤(N:ℝ)^(-0.001:ℝ) ∧
      (N:ℝ)*scH N*scd N^2≤1 := by
  obtain ⟨n₁,hn₁⟩ := cap_small_power 0.109679 (1/50) (by norm_num) (by norm_num)
  obtain ⟨n₂,hn₂⟩ := cap_small_power 0.000998 (1/2500) (by norm_num) (by norm_num)
  refine ⟨max n₁ n₂,?_⟩
  intro N hN hN2
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh : scH N=(N:ℝ)^(-0.260880:ℝ) := by unfold scH powScale; congr 1; norm_num [eta]
  have hd : scd N=(N:ℝ)^(-0.370559:ℝ) := by unfold scd powScale; congr 1; norm_num [eta]
  have h1 : 50*scd N ≤ scH N := by
    have h := hn₁ N (by omega)
    rw [hd,hh,show (N:ℝ)^(-0.370559:ℝ)=(N:ℝ)^(-0.260880:ℝ)*(N:ℝ)^(-0.109679:ℝ) by rw [←Real.rpow_add hn]; norm_num]
    nlinarith [mul_le_mul_of_nonneg_right h (show 0≤(N:ℝ)^(-0.260880:ℝ) by positivity)]
  have h3 : (N:ℝ)*scH N*scd N^2=(N:ℝ)^(-0.001998:ℝ) := by
    rw [hh,hd,←Real.rpow_mul_natCast hn.le]
    calc
      _ = (N:ℝ)^(1:ℝ)*(N:ℝ)^(-0.260880:ℝ)*(N:ℝ)^(-0.741118:ℝ) := by rw [Real.rpow_one]; norm_num
      _ = _ := by rw [←Real.rpow_add hn,←Real.rpow_add hn]; norm_num
  refine ⟨h1,?_,?_⟩
  · have he : (N:ℝ)*scH N*(50*scd N)^2=2500*((N:ℝ)*scH N*scd N^2) := by ring
    rw [he,h3,show (N:ℝ)^(-0.001998:ℝ)=(N:ℝ)^(-0.001:ℝ)*(N:ℝ)^(-0.000998:ℝ) by rw [←Real.rpow_add hn]; norm_num]
    have h := hn₂ N (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h (show 0≤(N:ℝ)^(-0.001:ℝ) by positivity)]
  · rw [h3]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
end ChaosF.Proofs
