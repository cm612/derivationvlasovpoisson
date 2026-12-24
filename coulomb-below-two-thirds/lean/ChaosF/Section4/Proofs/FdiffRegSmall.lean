module
public import ChaosF.Section4.Proofs.SquareScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem fdiff_reg_small (Cl : ℝ) (hCl : 0≤Cl) (ml : ℕ) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      Step.regErr (Cl*logScale N^ml) N ≤ scd N/8 ∧
      Cl*logScale N^ml*powScale (-20700) N≤1/2 := by
  obtain ⟨n,hn⟩ := RepulsiveChaos.polylog_le_rpow 0.01 (16*Cl) (by norm_num) ml (by positivity)
  refine ⟨n,?_⟩
  intro N hN hN2
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2; exact hL
  let Λ := Cl*logScale N^ml
  have hΛ : 0≤Λ := by unfold Λ; positivity
  have hΛb : 16*Λ≤(N:ℝ)^(0.01:ℝ) := by unfold Λ; simpa only [logScale,mul_assoc] using hn N hN
  have hh : scH N=(N:ℝ)^(-0.260880:ℝ) := by unfold scH powScale; congr 1; norm_num [eta]
  have hd : scd N=(N:ℝ)^(-0.370559:ℝ) := by unfold scd powScale; congr 1; norm_num [eta]
  have hs : scds N=(N:ℝ)^(-0.130440:ℝ) := by unfold scds powScale; congr 1; norm_num [eta]
  have hHsmall : scH N ≤ scds N := by rw [hh,hs]; apply Real.rpow_le_rpow_of_exponent_le hn1; norm_num
  refine ⟨?_,?_⟩
  · unfold Step.regErr
    change Λ*(scH N*(scH N+scds N)) ≤ scd N/8
    calc
      _ ≤ Λ*(scH N*(2*scds N)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by rw [hh]; positivity)) hΛ
      _ = (16*Λ)*(scH N*scds N)/8 := by ring
      _ ≤ (N:ℝ)^(0.01:ℝ)*(scH N*scds N)/8 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΛb (by rw [hh,hs]; positivity)) (by norm_num)
      _ ≤ _ := by
        rw [hh,hs,hd,←Real.rpow_add hn0,←Real.rpow_add hn0]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  · change Λ*powScale (-20700) N≤_
    have he : powScale (-20700) N=(N:ℝ)^(-0.0207:ℝ) := by unfold powScale; congr 1; norm_num [eta]
    calc
      _ = (16*Λ)*powScale (-20700) N/16 := by ring
      _ ≤ (N:ℝ)^(0.01:ℝ)*(N:ℝ)^(-0.0207:ℝ)/16 := by rw [he]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΛb (by positivity)) (by norm_num)
      _ ≤ _ := by rw [←Real.rpow_add hn0]; have h := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num : (0.01:ℝ)+(-0.0207)≤0); linarith
end ChaosF.Proofs
