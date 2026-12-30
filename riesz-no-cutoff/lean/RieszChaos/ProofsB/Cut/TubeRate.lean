module

public import RieszChaos.ProofsB.Cut.TubeCost
public import RieszChaos.ProofsB.Cut.TriMixedScale
public import RieszChaos.ProofsB.Cut.TriGrowth

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

set_option maxHeartbeats 700000 in
theorem cut_tube_rate (D : CutTrial) {C₀ C₃ δ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC₃ : 0 ≤ C₃) (hδ : 0 < δ) (ν : Measure Pos) [IsFiniteMeasure ν] :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, let V := 2 * (N : ℝ)^δ
      cut_tube_cost D.row N (2 * (C₃ * (1 + V)) + 1) 6 V (ENNReal.ofReal C₀) (ν univ) ≤
        ENNReal.ofReal (C * ((N : ℝ)^δ)^4 * cut_tri_scale D.row N * signM D.row N) := by
  let p := predictionP D.row
  let S := ((2 : ℝ)^p)^2
  let K₂ := 3 * volume.real (Metric.ball (0 : Pos) 1) *
    (1 / 3 + (Real.sqrt 2) ^ (2 * p) / (3 - 2 * p))
  let K₄ := (2 : ℝ) ^ (4 * p) * (3 * volume.real (Metric.ball (0 : Pos) 1) *
    (1 / 3 + 1 / (4 * p - 3)))
  have hp : 1 ≤ p := predictionP_one_le D.hrow
  have hp₃ : 2 * p < 3 := predictionP_two_mul_lt_three D.hrow
  have hball : 0 ≤ (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity [show 0 < 3 - 2*p by linarith]
  have hK₄ : 0 ≤ K₄ := by dsimp [K₄]; positivity [show 0 < 4*p - 3 by linarith]
  obtain ⟨B₂,B₃,B₁,hB₂,hB₃,hB₁,hB⟩ := cut_tri_growth (by linarith : 0 ≤ p) hC₃ (le_refl (0 : ℝ))
  obtain ⟨Bₗ,hBₗ,hlog⟩ := cut_tri_log_loss hδ
  let Klo := 2*B₂*K₂ + 72*K₄
  let Khi := 3*S*(B₂+36*S)
  let Ktotal := C₀*Klo + Khi * ν.real univ
  let Kpref := C₀ * (3200*(Bₗ+2)*5400)
  let C := Kpref * Ktotal
  have hC : 0 ≤ C := by dsimp [C,Kpref,Ktotal,Klo,Khi,S]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hlog,eventually_ge_atTop (1:ℕ)] with N hlog hN
  dsimp only
  let P := (N : ℝ)^δ
  let Λ := cut_tri_scale D.row N
  let m := signm D.row N
  let b := signB D.row N
  let θ := predictionTheta D.row N b
  let V := 2 * P
  let A := 2 * (C₃ * (1 + V)) + 1
  let Q := (2*A^2 + (6 * (4 : ℝ)^p)^2) * Λ
  let E := (6/m*b)^2
  let U := 3200 * ((Nat.log 2 N + 3 : ℕ) + V)
  have hP : 1 ≤ P := Real.one_le_rpow (by exact_mod_cast hN) hδ.le
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hb := signB_pos D.row hN
  have hm := signm_pos D.row hN
  have hθ := predictionTheta_pos D.row hN hb
  have hrate : 0 ≤ Λ := by
    change 0 ≤ cut_tri_scale D.row N
    unfold cut_tri_scale
    exact add_nonneg (add_nonneg (add_nonneg (pow_nonneg (signH_pos D.row hN).le 4) (sq_nonneg _))
      (div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hθ.le _)) (sq_nonneg _)))
      (Real.rpow_nonneg (div_nonneg hb.le hm.le) _)
  have hmass : ν univ = ENNReal.ofReal (ν.real univ) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  obtain ⟨hM₁,_,h₂,_⟩ := hB P hP
  have hQ : Q ≤ B₂*P^2*Λ := mul_le_mul_of_nonneg_right h₂ hrate
  obtain ⟨hE,hE'⟩ := cut_tri_mixed_scale D.hrow hN 6
  have hE₀ : E ≤ 36 * Λ := by norm_num [E,m,b,Λ] at hE ⊢; exact hE
  have hE₁ : E * θ^(3-4*p) ≤ 36 * Λ := by norm_num [E,m,b,Λ,θ,p] at hE' ⊢; exact hE'
  have hP₂ : 1 ≤ P^2 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hP 2
  have hP₃ : 1 ≤ P^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hP 3
  have hE₂ := hE₀.trans (by nlinarith only [mul_le_mul_of_nonneg_right hP₂ hrate] :
    36*Λ ≤ 36*P^2*Λ)
  have hlow : 2*Q*K₂ + 2*E*K₄*θ^(3-4*p) ≤ Klo * P^3 * Λ := by
    have h₁ := mul_le_mul_of_nonneg_right hQ (show 0 ≤ 2*K₂ by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hE₁ (show 0 ≤ 2*K₄ by positivity)
    have h₃ := mul_le_mul_of_nonneg_right
      (show P^2 ≤ P^3 by simpa [pow_succ] using mul_le_mul_of_nonneg_left hP (sq_nonneg P))
      (show 0 ≤ Klo*Λ by dsimp [Klo]; positivity)
    dsimp [Klo] at *
    nlinarith only [h₁,h₂,h₃, mul_le_mul_of_nonneg_right hP₂ (mul_nonneg hK₄ hrate)]
  have hhigh : (1+V)*S*(Q+E*S) ≤ Khi * P^3 * Λ := by
    have hV : 1+V ≤ 3*P := by dsimp [V]; linarith
    have hS : 0 ≤ S := sq_nonneg _
    have hQ₀ : 0 ≤ Q := by dsimp [Q]; positivity
    have hs := mul_le_mul (mul_le_mul_of_nonneg_right hV hS)
      (add_le_add hQ (mul_le_mul_of_nonneg_right hE₂ hS))
      (add_nonneg hQ₀ (mul_nonneg (sq_nonneg _) hS)) (by positivity)
    dsimp [Khi]
    nlinarith only [hs]
  have hU : U ≤ 3200 * (Bₗ+2)*P := by dsimp [U,V]; linarith
  let T := 2*Q*K₂ + 2*E*K₄*θ^(3-4*p)
  let H := (1+V)*S*(Q+E*S)
  have hT : 0 ≤ T := by dsimp [T,Q,E]; positivity
  have hH : 0 ≤ H := by dsimp [H,Q,E,S,V]; positivity
  have hU₀ : 0 ≤ U := by dsimp [U,V]; positivity
  have hm₀ : 0 ≤ signM D.row N := by unfold signM; positivity
  have hν₀ : 0 ≤ ν.real univ := measureReal_nonneg
  have hreal :
      C₀ * (U*(5400*signM D.row N)) * (C₀*T + H * ν.real univ) ≤
        C * P^4 * Λ * signM D.row N := by
    have hterm : C₀*T+H*ν.real univ ≤ Ktotal * P^3 * Λ := by
      dsimp [Ktotal]
      have ha := mul_le_mul_of_nonneg_left hlow hC₀
      have hb := mul_le_mul_of_nonneg_right hhigh hν₀
      change C₀*T ≤ _ at ha
      change H*ν.real univ ≤ _ at hb
      nlinarith only [ha,hb]
    have hprod := mul_le_mul hU hterm (by positivity : 0 ≤ C₀*T+H*ν.real univ) (by positivity)
    have hscaled := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ C₀*5400*signM D.row N by positivity)
    dsimp [C,Kpref]
    nlinarith only [hscaled]
  let A₂ := U*(5400*signM D.row N)
  let A₃ := C₀*T + H*ν.real univ
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hsum : ENNReal.ofReal C₀ *
      (ENNReal.ofReal (2*Q*K₂) + ENNReal.ofReal (2*E*K₄*θ^(3-4*p))) +
        ENNReal.ofReal H * ν univ = ENNReal.ofReal A₃ := by
    rw [hmass, ← ENNReal.ofReal_add (by positivity : 0 ≤ 2*Q*K₂)
      (by positivity : 0 ≤ 2*E*K₄*θ^(3-4*p))]
    change ENNReal.ofReal C₀ * ENNReal.ofReal T +
      ENNReal.ofReal H * ENNReal.ofReal (ν.real univ) = _
    rw [← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul hH, ← ENNReal.ofReal_add
      (mul_nonneg hC₀ hT) (mul_nonneg hH hν₀)]
  change ENNReal.ofReal C₀ * ENNReal.ofReal A₂ *
    (ENNReal.ofReal C₀ * (ENNReal.ofReal (2*Q*K₂) + ENNReal.ofReal (2*E*K₄*θ^(3-4*p))) +
    ENNReal.ofReal H * ν univ) ≤ _
  rw [hsum, ← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul (mul_nonneg hC₀ hA₂)]
  exact ENNReal.ofReal_le_ofReal hreal

end RieszChaos.ProofsB
