module
public import ChaosF.Section4.Proofs.FarSquareScales
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem square_basic_scales {N : ℕ} (I : Step N) (hN : 2≤N) (hI : I.Scales) :
    I.h≤(N:ℝ)^(-0.2:ℝ) ∧ (N:ℝ)^(-0.4:ℝ)≤I.d ∧
    (N:ℝ)^(-0.3:ℝ)≤hc I.h N ∧
    pPlus I.h N≤3*(N:ℝ)^(0.21:ℝ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh : I.h≤(N:ℝ)^(-0.2:ℝ) := by
    rcases hI with h|h|h <;> rw [h.1] <;> simp only [scH,sch1,powScale] <;>
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hd : (N:ℝ)^(-0.4:ℝ)≤I.d := by
    rcases hI with h|h|h <;> rw [h.2] <;> simp only [scd,scd1,powScale] <;>
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hc₁ : (N:ℝ)^(-0.3:ℝ)≤I.h := by
    rcases hI with h|h|h <;> rw [h.1] <;> simp only [scH,sch1,powScale] <;>
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hc₂ : (N:ℝ)^(-0.3:ℝ) ≤ scD N*scW N^(-(2/3:ℝ)) := by
    unfold scD scW powScale
    rw [←Real.rpow_mul hn.le,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hc₀ : (N:ℝ)^(-0.3:ℝ)≤hc I.h N := le_min hc₁ hc₂
  have hp : likelihoodScale N≤(N:ℝ)^(0.11:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [likelihoodScale,eta])
  have hh0 : 0≤I.h := (Real.rpow_nonneg hn.le _).trans hc₁
  have hhco : 0<hc I.h N := (Real.rpow_pos_of_pos hn _).trans_le hc₀
  have hr : I.h/hc I.h N≤(N:ℝ)^(0.1:ℝ) := by
    calc
      _ ≤ (N:ℝ)^(-0.2:ℝ)/((N:ℝ)^(-0.3:ℝ)) :=
        (div_le_div_of_nonneg_right hh hhco.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hc₀)
      _ = _ := by rw [←Real.rpow_sub hn]; norm_num
  have hn2 : 1≤(N:ℝ)^(0.1:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  refine ⟨hh,hd,hc₀,?_⟩
  unfold pPlus muPlus
  calc
    _ ≤ (N:ℝ)^(0.11:ℝ)*(3*(N:ℝ)^(0.1:ℝ)) := mul_le_mul hp (by linarith) (by positivity) (by positivity)
    _ = _ := by rw [mul_comm (3:ℝ),←mul_assoc,←Real.rpow_add hn]; norm_num; ring

theorem square_scalar_scales {N : ℕ} (I : Step N) (hN : 2≤N) (hI : I.Scales) :
    I.h^2*charge N/I.d^3≤(N:ℝ)^(-0.2:ℝ) ∧
    I.h*pPlus I.h N^2*(charge N/I.d^2+I.h)^2≤36*(N:ℝ)^(-0.18:ℝ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have ⟨hh,hd,_,hp⟩ := square_basic_scales I hN hI
  obtain ⟨hh0,_,hd0,_,_⟩ := miss_step_scales I hN hI
  have hq : charge N=(N:ℝ)^(-1:ℝ) := by unfold charge; rw [Real.rpow_neg_one]
  have hp0 : 0≤pPlus I.h N := by unfold pPlus muPlus hc scD scW powScale likelihoodScale; positivity
  have hqd : charge N/I.d^2≤(N:ℝ)^(-0.2:ℝ) := by
    calc
      _ ≤ (N:ℝ)^(-1:ℝ)/((N:ℝ)^(-0.4:ℝ))^2 := by rw [hq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hd _)
      _ = _ := by rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_sub hn]; norm_num
  refine ⟨?_,?_⟩
  · calc
      _ ≤ ((N:ℝ)^(-0.2:ℝ))^2*(N:ℝ)^(-1:ℝ)/((N:ℝ)^(-0.4:ℝ))^3 := by
        rw [hq]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh0.le hh 2) (by positivity)) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hd 3))
      _ = _ := by rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]; norm_num
  · calc
      _ ≤ (N:ℝ)^(-0.2:ℝ)*(3*(N:ℝ)^(0.21:ℝ))^2*(2*(N:ℝ)^(-0.2:ℝ))^2 := by
        apply mul_le_mul
        · exact mul_le_mul hh (pow_le_pow_left₀ hp0 hp 2) (by positivity) (by positivity)
        · exact pow_le_pow_left₀ (show 0≤charge N/I.d^2+I.h by unfold charge; positivity) (show charge N/I.d^2+I.h≤2*(N:ℝ)^(-0.2:ℝ) by linarith) 2
        · positivity
        · positivity
      _ = 36*(((N:ℝ)^(-0.2:ℝ))*((N:ℝ)^(0.21:ℝ))^2*((N:ℝ)^(-0.2:ℝ))^2) := by ring
      _ = _ := by
        rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_add hn]
        norm_num
end ChaosF.Proofs
