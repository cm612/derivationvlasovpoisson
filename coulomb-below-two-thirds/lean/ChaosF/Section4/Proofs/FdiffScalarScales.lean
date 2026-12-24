module
public import ChaosF.Section4.Proofs.SquareScales
public import ChaosF.Section4.Proofs.FdiffEdgeWeights

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem fdiff_inner_scale {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (hN : 2≤N) (hI : I.Inner) :
    I.h^4*charge N/(I.d^3*E.ε N)≤I.h^2*Real.sqrt ((N:ℝ)*I.h) ∧
    I.h≤I.h^2*Real.sqrt ((N:ℝ)*I.h) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<I.h := (miss_step_scales I hN (Or.inl hI)).1
  have hd : 0<I.d := (miss_step_scales I hN (Or.inl hI)).2.2.1
  have he : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hq : charge N=(N:ℝ)^(-1:ℝ) := by unfold charge; rw [Real.rpow_neg_one]
  have hH : I.h=(N:ℝ)^(-0.260880:ℝ) := by rw [hI.1]; unfold scH powScale; congr 1; norm_num [eta]
  have hD : I.d=(N:ℝ)^(-0.370559:ℝ) := by rw [hI.2]; unfold scd powScale; congr 1; norm_num [eta]
  have hε : (N:ℝ)^(-0.739:ℝ)≤E.ε N := by unfold Env.ε coreRadius; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hE.beta.2])
  have hright' : I.h^2*Real.sqrt ((N:ℝ)*I.h)=(N:ℝ)^(-0.1522:ℝ) := by
    rw [hH,←Real.rpow_mul_natCast hn.le,Real.sqrt_eq_rpow]
    have heq : (N:ℝ)*(N:ℝ)^(-0.260880:ℝ)=(N:ℝ)^(0.739120:ℝ) := by
      calc
        _ = (N:ℝ)^(1:ℝ)*(N:ℝ)^(-0.260880:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add hn]; norm_num
    rw [heq,←Real.rpow_mul hn.le,←Real.rpow_add hn]; norm_num
  rw [hright']
  refine ⟨?_,?_⟩
  · calc
      _ ≤ I.h^4*charge N/(I.d^3*(N:ℝ)^(-0.739:ℝ)) :=
        div_le_div_of_nonneg_left (by unfold charge; positivity) (by positivity) (mul_le_mul_of_nonneg_left hε (by positivity))
      _ = (N:ℝ)^(-0.192843:ℝ) := by
        rw [hH,hD,hq,←Real.rpow_mul_natCast hn.le,←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_sub hn]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  · rw [hH]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

theorem fdiff_sqrt_identity {N : ℕ} (h : ℝ) (hh : 0≤h) :
    h*Real.sqrt ((N:ℝ)*h^3)=h^2*Real.sqrt ((N:ℝ)*h) := by
  rw [show (N:ℝ)*h^3=h^2*((N:ℝ)*h) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hh]
  ring

theorem fdiff_feedback_weight {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (hN : 2≤N) (hI : I.Inner) (Cs Λ : ℝ) (hCs : 0≤Cs) (hΛ : 0≤Λ)
    (Rsum : ℝ) (hRsum : 0≤Rsum)
    (hR : Rsum≤(Cs*I.h^2)^2*(4*(2*Λ*(charge N/I.d^3))^2)*(Λ*I.h)) :
    2*Real.sqrt (2*Λ*logScale N^2*I.h^3/(E.ε N)^2)*Real.sqrt (Λ*Rsum)≤
      12*Cs*(1+Λ)^3*logScale N*(I.h*Real.sqrt ((N:ℝ)*I.h^3)) := by
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN (Or.inl hI)
  have he : 0<E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  have hq : 0≤charge N := by unfold charge; positivity
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hpow : 128*Λ^5≤144*(1+Λ)^6 := by
    have h1 : Λ^5≤(1+Λ)^5 := pow_le_pow_left₀ hΛ (by linarith) 5
    have h2 : (1+Λ)^5≤(1+Λ)^6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : 0≤(1+Λ)^6 := by positivity
    linarith [h1.trans h2]
  let X := I.h^4*charge N/(I.d^3*E.ε N)
  have hX : 0≤X := by unfold X; positivity
  have hbound : 2*Real.sqrt (2*Λ*logScale N^2*I.h^3/(E.ε N)^2)*Real.sqrt (Λ*Rsum)≤12*Cs*(1+Λ)^3*logScale N*X := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2:ℕ)≠0)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    calc
      _ ≤ 2^2*(2*Λ*logScale N^2*I.h^3/(E.ε N)^2)*(Λ*((Cs*I.h^2)^2*(4*(2*Λ*(charge N/I.d^3))^2)*(Λ*I.h))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hΛ) (by positivity)
      _ = (128*Λ^5)*(Cs^2*logScale N^2*X^2) := by unfold X; ring
      _ ≤ (144*(1+Λ)^6)*(Cs^2*logScale N^2*X^2) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  refine hbound.trans ?_
  rw [fdiff_sqrt_identity I.h hh.le]
  exact mul_le_mul_of_nonneg_left (fdiff_inner_scale I E hE hN hI).1 (by positivity)
end ChaosF.Proofs
