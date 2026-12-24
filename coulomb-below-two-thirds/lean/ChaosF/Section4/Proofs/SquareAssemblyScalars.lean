module
public import ChaosF.Section4.Proofs.SquareScales
public import ChaosF.Section4.Proofs.SquareAbsorb

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem square_feedback_small (C Cl : ℝ) (hC : 0<C) (hCl : 0≤Cl) (ml : ℕ) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N → ∀ I : Step N,I.Scales →
      (C*I.h^2)^2*(4*(2*(Cl*logScale N^ml)*(charge N/I.d^3))^2)≤1/8 := by
  obtain ⟨N₀,hN₀⟩ := RepulsiveChaos.polylog_le_rpow 0.1 (16*C*Cl) (by norm_num) ml (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN hN2 I hI
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN2 hI
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2; exact hL
  have h := (square_scalar_scales I hN2 hI).1
  have h1 : 16*C*(Cl*logScale N^ml)*(I.h^2*charge N/I.d^3)≤1 := by
    calc
      _ ≤ 16*C*(Cl*logScale N^ml)*(N:ℝ)^(-0.2:ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (16*C*Cl*logScale N^ml)*(N:ℝ)^(-0.2:ℝ) := by ring
      _ ≤ (N:ℝ)^(0.1:ℝ)*(N:ℝ)^(-0.2:ℝ) := mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
      _ = (N:ℝ)^(-0.1:ℝ) := by rw [←Real.rpow_add hn]; norm_num
      _ ≤ _ := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have h1' : 0≤16*C*(Cl*logScale N^ml)*(I.h^2*charge N/I.d^3) := by unfold charge; positivity
  have hsq := pow_le_pow_left₀ h1' h1 2
  calc
    _ = (16*C*(Cl*logScale N^ml)*(I.h^2*charge N/I.d^3))^2/16 := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right hsq (by norm_num : (0:ℝ)≤16)).trans (by norm_num)

theorem square_miss_squares {N : ℕ} (I : Step N) (hN : 2≤N) (hI : I.Scales)
    (Cm Cl : ℝ) (hCm : 0<Cm) (hCl : 0≤Cl) (mm ml : ℕ) (S : Finset (Fin N)) (M : Fin N → ℝ)
    (hM : ∀ i∈S,0≤M i) (hP : I.P≤Cl*logScale N^ml*pPlus I.h N)
    (hMiss : ∑ i∈S,M i≤Cm*logScale N^mm*(I.h*I.P*(charge N/I.d^2+I.h))) :
    ∑ i∈S,M i^2≤36*Cm^2*Cl^2*logScale N^(2*mm+2*ml)*I.h := by
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN hI
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hL0 : 0≤logScale N := by linarith
  let W := charge N/I.d^2+I.h
  have hW : 0≤W := by unfold W charge; positivity
  have hMiss' : ∑ i∈S,M i≤Cm*logScale N^mm*(I.h*(Cl*logScale N^ml*pPlus I.h N)*W) := by
    refine hMiss.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hh.le) hW) (by positivity)
  have hsq := pow_le_pow_left₀ (sum_nonneg hM) hMiss' 2
  have hs := (square_scalar_scales I hN hI).2
  have hs' : I.h*pPlus I.h N^2*W^2≤36 := hs.trans (mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)))
  calc
    _ ≤ (∑ i∈S,M i)^2 := square_positive_sum _ _ hM
    _ ≤ _ := hsq
    _ = Cm^2*Cl^2*logScale N^(2*mm+2*ml)*I.h*(I.h*pPlus I.h N^2*W^2) := by rw [pow_add,pow_mul,pow_mul]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs' (by positivity)).trans_eq (by ring)
end ChaosF.Proofs
