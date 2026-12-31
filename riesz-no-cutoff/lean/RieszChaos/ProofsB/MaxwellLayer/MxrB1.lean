module

public import RieszChaos.ProofsB.MaxwellLayer.MxtC
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Polynomial bounds for the logarithm of the time-zero density

The closed form `log f_0 = log ρ₀(x) + const - β|v|²/2` (`mxt_log_f0`) gives polynomial bounds on
all phase derivatives of `log f_0`: the position part is controlled by the polynomial bounds of
`log ρ₀`, and the velocity part is a continuous quadratic form, whose derivatives of all orders are
bounded by a multiple of the bracket squared. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ContDiff

namespace RieszChaos

namespace ProofsB.Mxw

/-- The bracket dominates `1 + ‖x‖` of the position part, up to the factor two. -/
theorem mxr_brk_fst (z : Phase) : 1 + ‖z.1‖ ≤ 2 * japaneseBracket z := by
  have hs : japaneseBracket z ^ 2 = 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rw [japaneseBracket_sq, phaseNormSq_def]; ring
  have hp := japaneseBracket_pos z
  have hsq : (1 + ‖z.1‖) ^ 2 ≤ (2 * japaneseBracket z) ^ 2 := by
    rw [mul_pow, hs]
    nlinarith [sq_nonneg (‖z.1‖ - 1 / 3), sq_nonneg ‖z.2‖]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq

/-- The position norm is dominated by the bracket. -/
theorem mxr_brk_norm_fst (z : Phase) : ‖z.1‖ ≤ japaneseBracket z := by
  have hs : japaneseBracket z ^ 2 = 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rw [japaneseBracket_sq, phaseNormSq_def]; ring
  have hsq : ‖z.1‖ ^ 2 ≤ japaneseBracket z ^ 2 := by
    rw [hs]
    nlinarith [sq_nonneg ‖z.2‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (japaneseBracket_pos z).le two_ne_zero).mp hsq

/-- The velocity norm is dominated by the bracket. -/
theorem mxr_brk_norm_snd (z : Phase) : ‖z.2‖ ≤ japaneseBracket z := by
  have hs : japaneseBracket z ^ 2 = 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rw [japaneseBracket_sq, phaseNormSq_def]; ring
  have hsq : ‖z.2‖ ^ 2 ≤ japaneseBracket z ^ 2 := by
    rw [hs]
    nlinarith [sq_nonneg ‖z.1‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (japaneseBracket_pos z).le two_ne_zero).mp hsq

/-- The bracket is dominated by the sum of the two norms plus one. -/
theorem mxr_brk_le_sum (z : Phase) : japaneseBracket z ≤ 1 + ‖z.1‖ + ‖z.2‖ := by
  have hs : japaneseBracket z ^ 2 = 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rw [japaneseBracket_sq, phaseNormSq_def]; ring
  have hsq : japaneseBracket z ^ 2 ≤ (1 + ‖z.1‖ + ‖z.2‖) ^ 2 := by
    rw [hs]
    nlinarith [mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2), norm_nonneg z.1, norm_nonneg z.2]
  exact (pow_le_pow_iff_left₀ (japaneseBracket_pos z).le (by positivity) two_ne_zero).mp hsq

/-- The phase norm is dominated by the bracket. -/
theorem mxr_brk_norm (z : Phase) : ‖z‖ ≤ japaneseBracket z :=
  norm_prod_le_iff.mpr ⟨mxr_brk_norm_fst z, mxr_brk_norm_snd z⟩

/-- Under a unit displacement the bracket grows at most by the factor five. -/
theorem mxr_brk_slow (y y' : Phase) (h : ‖y - y'‖ ≤ 1) :
    japaneseBracket y' ≤ 5 * japaneseBracket y := by
  have hh : ‖y' - y‖ ≤ 1 := by rw [norm_sub_rev]; exact h
  have h1 : ‖y'.1‖ ≤ ‖y.1‖ + 1 := by
    have hd : ‖y'.1 - y.1‖ ≤ 1 := by
      rw [← Prod.fst_sub]
      exact (norm_fst_le _).trans hh
    linarith [norm_sub_norm_le y'.1 y.1]
  have h2 : ‖y'.2‖ ≤ ‖y.2‖ + 1 := by
    have hd : ‖y'.2 - y.2‖ ≤ 1 := by
      rw [← Prod.snd_sub]
      exact (norm_snd_le _).trans hh
    linarith [norm_sub_norm_le y'.2 y.2]
  have hb := mxr_brk_le_sum y'
  have hfy := mxr_brk_fst y
  have hsy := mxr_brk_norm_snd y
  have h1y := one_le_japaneseBracket y
  linarith

/-- The bracket power grows at most by the factor `5^k` under a unit displacement. -/
theorem mxr_brk_pow_slow (k : ℕ) (y y' : Phase) (h : ‖y - y'‖ ≤ 1) :
    japaneseBracket y' ^ k ≤ 5 ^ k * japaneseBracket y ^ k := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (japaneseBracket_pos y').le (mxr_brk_slow y y' h) k

/-- Mean value bound: the value of `L` at `x` is controlled by its value at `0` and a polynomial
bound on its derivative over the ball of radius `‖x‖`. -/
theorem mxr_mean_value (L : Pos → ℝ) (hL : ContDiff ℝ (⊤ : ℕ∞) L) (C : ℝ) (k : ℕ) (hC : 0 ≤ C)
    (hD : ∀ y, ‖fderiv ℝ L y‖ ≤ C * (1 + ‖y‖) ^ k) (x : Pos) :
    ‖L x‖ ≤ ‖L 0‖ + C * (1 + ‖x‖) ^ (k + 1) := by
  have hdiff : ∀ y ∈ Metric.closedBall (0 : Pos) ‖x‖, DifferentiableAt ℝ L y := fun y _ =>
    (hL.differentiable (by simp)) y
  have hbd : ∀ y ∈ Metric.closedBall (0 : Pos) ‖x‖, ‖fderiv ℝ L y‖ ≤ C * (1 + ‖x‖) ^ k := by
    intro y hy
    have hy' : ‖y‖ ≤ ‖x‖ := by simpa using hy
    exact (hD y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) k) hC)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdiff hbd
    (convex_closedBall (0 : Pos) ‖x‖) (x := 0) (y := x) (by simp) (by simp)
  rw [sub_zero] at hmv
  have hpow : (0 : ℝ) ≤ C * (1 + ‖x‖) ^ k := by positivity
  have hx1 : ‖x‖ ≤ 1 + ‖x‖ := by linarith
  calc ‖L x‖ = ‖(L x - L 0) + L 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖L x - L 0‖ + ‖L 0‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖x‖) ^ k * ‖x‖ + ‖L 0‖ := by
      exact add_le_add hmv le_rfl
    _ ≤ C * (1 + ‖x‖) ^ k * (1 + ‖x‖) + ‖L 0‖ := by
      have := mul_le_mul_of_nonneg_left hx1 hpow
      linarith
    _ = ‖L 0‖ + C * (1 + ‖x‖) ^ (k + 1) := by ring

/-- The logarithm of the density `ρ₀` is polynomially bounded. -/
theorem mxr_log_rho_value {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : Pos,
      ‖Real.log (ρ₀ x)‖ ≤ C * (1 + ‖x‖) ^ k := by
  obtain ⟨k, C, hC, H⟩ := h.log_density 1 one_pos
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun y => Real.log (ρ₀ y)) :=
    (mxt_rho_contDiff h).log (fun y => (h.density_pos y).ne')
  have hD : ∀ y, ‖fderiv ℝ (fun y => Real.log (ρ₀ y)) y‖ ≤ C * (1 + ‖y‖) ^ k := by
    intro y
    have hy := H y
    rwa [norm_iteratedFDeriv_one] at hy
  refine ⟨k + 1, ‖Real.log (ρ₀ 0)‖ + C, by positivity, fun x => ?_⟩
  have hv := mxr_mean_value _ hL C k hC hD x
  have hge : 1 ≤ (1 + ‖x‖) ^ (k + 1) := one_le_pow₀ (by linarith [norm_nonneg x])
  have hA := norm_nonneg (Real.log (ρ₀ 0))
  nlinarith [mul_le_mul_of_nonneg_left hge hA]

/-- Adding a constant does not change the iterated derivatives of positive order. -/
theorem mxr_const_add_norm (F : Pos → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (c : ℝ) {j : ℕ}
    (hj : j ≠ 0) (x : Pos) :
    ‖iteratedFDeriv ℝ j (fun y => F y + c) x‖ = ‖iteratedFDeriv ℝ j F x‖ := by
  have hle : ((j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have h : (fun y => F y + c) = F + fun _ => c := rfl
  rw [h, iteratedFDeriv_add_apply (hF.of_le hle).contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne hj]
  simp

/-- The first derivative of `ℝ`-valued functions of the velocity part. -/
theorem mxr_snd_iter_le (i : ℕ) (z : Phase) :
    ‖iteratedFDeriv ℝ i (⇑(ContinuousLinearMap.snd ℝ Pos Pos)) z‖ ≤ 2 * japaneseBracket z := by
  have hb := one_le_japaneseBracket z
  have hz := mxr_brk_norm_snd z
  rcases i with _ | _ | m
  · rw [norm_iteratedFDeriv_zero]
    show ‖z.2‖ ≤ _
    linarith
  · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
    have := ContinuousLinearMap.norm_snd_le ℝ Pos Pos
    linarith
  · have hfd : fderiv ℝ (⇑(ContinuousLinearMap.snd ℝ Pos Pos)) =
        fun _ => ContinuousLinearMap.snd ℝ Pos Pos :=
      funext fun x => ContinuousLinearMap.fderiv _
    show ‖iteratedFDeriv ℝ (m + 1 + 1) (⇑(ContinuousLinearMap.snd ℝ Pos Pos)) z‖ ≤ _
    rw [← norm_iteratedFDeriv_fderiv, hfd, iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- All phase derivatives of `z ↦ B z.2 z.2` are at most `‖B‖ 2^j 4 ⟨z⟩²`. -/
theorem mxr_quad_iter (B : Pos →L[ℝ] Pos →L[ℝ] ℝ) (j : ℕ) (z : Phase) :
    ‖iteratedFDeriv ℝ j (fun y : Phase => B y.2 y.2) z‖ ≤
      ‖B‖ * (2 ^ j * (4 * japaneseBracket z ^ 2)) := by
  have hsnd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (⇑(ContinuousLinearMap.snd ℝ Pos Pos)) :=
    (ContinuousLinearMap.snd ℝ Pos Pos).contDiff
  have hb := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear B hsnd hsnd z
    (n := j) (by simp)
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑(ContinuousLinearMap.snd ℝ Pos Pos)) z‖ *
        ‖iteratedFDeriv ℝ (j - i) (⇑(ContinuousLinearMap.snd ℝ Pos Pos)) z‖ ≤
      (j.choose i : ℝ) * (4 * japaneseBracket z ^ 2) := by
    intro i _
    have h1 := mxr_snd_iter_le i z
    have h2 := mxr_snd_iter_le (j - i) z
    have e : (j.choose i : ℝ) * (4 * japaneseBracket z ^ 2) =
        (j.choose i : ℝ) * (2 * japaneseBracket z) * (2 * japaneseBracket z) := by ring
    rw [e]
    have hpos := japaneseBracket_pos z
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  calc ‖iteratedFDeriv ℝ j (fun y : Phase => B y.2 y.2) z‖
      ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (⇑(ContinuousLinearMap.snd ℝ Pos Pos)) z‖ *
          ‖iteratedFDeriv ℝ (j - i) (⇑(ContinuousLinearMap.snd ℝ Pos Pos)) z‖ := hb
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (4 * japaneseBracket z ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg B)
    _ = ‖B‖ * (2 ^ j * (4 * japaneseBracket z ^ 2)) := by
        rw [← Finset.sum_mul, hsum]

/-- Polynomial bound of every order for `log f_0`: the position part is `log ρ₀` plus a constant,
the velocity part is a continuous quadratic form. -/
theorem mxr_log0_jet {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (j : ℕ) :
    ∃ (k : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w => Real.log (f 0 w)) z‖ ≤ K * japaneseBracket z ^ k := by
  set K0 := Real.log ((β / (2 * Real.pi)) ^ (3 / 2 : ℝ)) with hK0
  let B : Pos →L[ℝ] Pos →L[ℝ] ℝ := (-(β / 2)) • innerSL ℝ
  have hBq : ∀ w : Phase, B w.2 w.2 = -(β / 2) * ‖w.2‖ ^ 2 := by
    intro w
    have h1 : ((innerSL ℝ) w.2) w.2 = ‖w.2‖ ^ 2 := by
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    show (-(β / 2)) * ((innerSL ℝ) w.2) w.2 = -(β / 2) * ‖w.2‖ ^ 2
    rw [h1]
  have hfun : (fun w : Phase => Real.log (f 0 w)) = fun w : Phase =>
      Real.log (ρ₀ w.1) + K0 + B w.2 w.2 := by
    funext w
    rw [hBq, mxt_log_f0 h w]
    ring
  have hlogC : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => Real.log (ρ₀ y)) :=
    (mxt_rho_contDiff h).log (fun y => (h.density_pos y).ne')
  have hX : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => Real.log (ρ₀ y) + K0) :=
    hlogC.add contDiff_const
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun w : Phase => Real.log (ρ₀ w.1) + K0) :=
    hX.comp contDiff_fst
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun w : Phase => B w.2 w.2) :=
    ((B.contDiff).comp contDiff_snd).clm_apply contDiff_snd
  rw [hfun]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · -- the value
    obtain ⟨kv, Cv, hCv, hv⟩ := mxr_log_rho_value h
    refine ⟨kv + 2, Cv * 2 ^ kv + ‖K0‖ + ‖B‖ * 4, by positivity, fun z => ?_⟩
    have hb := one_le_japaneseBracket z
    have hP1 : japaneseBracket z ^ kv ≤ japaneseBracket z ^ (kv + 2) :=
      pow_le_pow_right₀ hb (by omega)
    have hP2 : japaneseBracket z ^ 2 ≤ japaneseBracket z ^ (kv + 2) :=
      pow_le_pow_right₀ hb (by omega)
    have hP0 : (1 : ℝ) ≤ japaneseBracket z ^ (kv + 2) := one_le_pow₀ hb
    have hA0 : ‖Real.log (ρ₀ z.1) + K0‖ ≤ Cv * 2 ^ kv * japaneseBracket z ^ kv + ‖K0‖ := by
      have hz1 : (1 + ‖z.1‖) ^ kv ≤ (2 * japaneseBracket z) ^ kv :=
        pow_le_pow_left₀ (by positivity) (mxr_brk_fst z) kv
      rw [mul_pow] at hz1
      have hv1 := hv z.1
      have hc : 0 ≤ Cv := hCv
      calc ‖Real.log (ρ₀ z.1) + K0‖ ≤ ‖Real.log (ρ₀ z.1)‖ + ‖K0‖ := norm_add_le _ _
        _ ≤ Cv * (1 + ‖z.1‖) ^ kv + ‖K0‖ := by linarith
        _ ≤ Cv * (2 ^ kv * japaneseBracket z ^ kv) + ‖K0‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hz1 hc) le_rfl
        _ = Cv * 2 ^ kv * japaneseBracket z ^ kv + ‖K0‖ := by ring
    have hQz : ‖B z.2 z.2‖ ≤ ‖B‖ * (4 * japaneseBracket z ^ 2) := by
      have := mxr_quad_iter B 0 z
      rw [norm_iteratedFDeriv_zero] at this
      simpa using this
    rw [norm_iteratedFDeriv_zero]
    calc ‖Real.log (ρ₀ z.1) + K0 + B z.2 z.2‖
        ≤ ‖Real.log (ρ₀ z.1) + K0‖ + ‖B z.2 z.2‖ := norm_add_le _ _
      _ ≤ (Cv * 2 ^ kv * japaneseBracket z ^ kv + ‖K0‖) + ‖B‖ * (4 * japaneseBracket z ^ 2) :=
          add_le_add hA0 hQz
      _ ≤ Cv * 2 ^ kv * japaneseBracket z ^ (kv + 2) + ‖K0‖ * japaneseBracket z ^ (kv + 2) +
          ‖B‖ * 4 * japaneseBracket z ^ (kv + 2) := by
          have e1 : Cv * 2 ^ kv * japaneseBracket z ^ kv ≤ Cv * 2 ^ kv * japaneseBracket z ^ (kv + 2) :=
            mul_le_mul_of_nonneg_left hP1 (by positivity)
          have e2 : ‖K0‖ ≤ ‖K0‖ * japaneseBracket z ^ (kv + 2) :=
            le_mul_of_one_le_right (norm_nonneg _) hP0
          have e3 : ‖B‖ * (4 * japaneseBracket z ^ 2) ≤ ‖B‖ * 4 * japaneseBracket z ^ (kv + 2) := by
            have : ‖B‖ * (4 * japaneseBracket z ^ 2) = ‖B‖ * 4 * japaneseBracket z ^ 2 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hP2 (by positivity)
          linarith
      _ = (Cv * 2 ^ kv + ‖K0‖ + ‖B‖ * 4) * japaneseBracket z ^ (kv + 2) := by ring
  · -- positive order
    obtain ⟨kf, Cf, hCf, hf⟩ := h.log_density j hj
    have hjle : ((j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    refine ⟨kf + 2, Cf * 2 ^ kf + ‖B‖ * (2 ^ j * 4), by positivity, fun z => ?_⟩
    have hb := one_le_japaneseBracket z
    have hpos : ‖iteratedFDeriv ℝ j (fun w : Phase => Real.log (ρ₀ w.1) + K0) z‖ ≤
        Cf * (2 ^ kf * japaneseBracket z ^ kf) := by
      have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
        (ContinuousLinearMap.fst ℝ Pos Pos) hX z hjle
      have hprod : ∏ _i : Fin j, ‖ContinuousLinearMap.fst ℝ Pos Pos‖ ≤ 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Pos Pos)
      have hc1 : ‖iteratedFDeriv ℝ j (fun w : Phase => Real.log (ρ₀ w.1) + K0) z‖ ≤
          ‖iteratedFDeriv ℝ j (fun y : Pos => Real.log (ρ₀ y) + K0) z.1‖ := by
        change ‖iteratedFDeriv ℝ j ((fun y : Pos => Real.log (ρ₀ y) + K0) ∘
          ⇑(ContinuousLinearMap.fst ℝ Pos Pos)) z‖ ≤ _
        rw [hcomp]
        have hp : ‖iteratedFDeriv ℝ j (fun y : Pos => Real.log (ρ₀ y) + K0) z.1‖ *
            ∏ _i : Fin j, ‖ContinuousLinearMap.fst ℝ Pos Pos‖ ≤
            ‖iteratedFDeriv ℝ j (fun y : Pos => Real.log (ρ₀ y) + K0) z.1‖ := by
          have := mul_le_mul_of_nonneg_left hprod (norm_nonneg
            (iteratedFDeriv ℝ j (fun y : Pos => Real.log (ρ₀ y) + K0) z.1))
          simp only [mul_one] at this
          exact this
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans hp
      have hc2 : ‖iteratedFDeriv ℝ j (fun y : Pos => Real.log (ρ₀ y) + K0) z.1‖ =
          ‖iteratedFDeriv ℝ j (fun y : Pos => Real.log (ρ₀ y)) z.1‖ :=
        mxr_const_add_norm (fun y => Real.log (ρ₀ y)) hlogC K0 hj.ne' z.1
      have hz1 : (1 + ‖z.1‖) ^ kf ≤ (2 * japaneseBracket z) ^ kf :=
        pow_le_pow_left₀ (by positivity) (mxr_brk_fst z) kf
      rw [mul_pow] at hz1
      calc _ ≤ _ := hc1
        _ = _ := hc2
        _ ≤ Cf * (1 + ‖z.1‖) ^ kf := hf z.1
        _ ≤ Cf * (2 ^ kf * japaneseBracket z ^ kf) := mul_le_mul_of_nonneg_left hz1 hCf
    have hq := mxr_quad_iter B j z
    have hAc : ContDiffAt ℝ (j : WithTop ℕ∞) (fun w : Phase => Real.log (ρ₀ w.1) + K0) z :=
      (hA.of_le hjle).contDiffAt
    have hQc : ContDiffAt ℝ (j : WithTop ℕ∞) (fun w : Phase => B w.2 w.2) z :=
      (hQ.of_le hjle).contDiffAt
    have hsum : iteratedFDeriv ℝ j (fun w : Phase => Real.log (ρ₀ w.1) + K0 + B w.2 w.2) z =
        iteratedFDeriv ℝ j (fun w : Phase => Real.log (ρ₀ w.1) + K0) z +
          iteratedFDeriv ℝ j (fun w : Phase => B w.2 w.2) z :=
      iteratedFDeriv_add_apply hAc hQc
    rw [hsum]
    have hP1 : japaneseBracket z ^ kf ≤ japaneseBracket z ^ (kf + 2) :=
      pow_le_pow_right₀ hb (by omega)
    have hP2 : japaneseBracket z ^ 2 ≤ japaneseBracket z ^ (kf + 2) :=
      pow_le_pow_right₀ hb (by omega)
    refine le_trans (norm_add_le _ _) ?_
    refine le_trans (add_le_add hpos hq) ?_
    have e1 : Cf * (2 ^ kf * japaneseBracket z ^ kf) ≤
        Cf * 2 ^ kf * japaneseBracket z ^ (kf + 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hP1 (by positivity)
    have e2 : ‖B‖ * (2 ^ j * (4 * japaneseBracket z ^ 2)) ≤
        ‖B‖ * (2 ^ j * 4) * japaneseBracket z ^ (kf + 2) := by
      have : ‖B‖ * (2 ^ j * (4 * japaneseBracket z ^ 2)) =
          ‖B‖ * (2 ^ j * 4) * japaneseBracket z ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hP2 (by positivity)
    calc _ ≤ Cf * 2 ^ kf * japaneseBracket z ^ (kf + 2) +
          ‖B‖ * (2 ^ j * 4) * japaneseBracket z ^ (kf + 2) := add_le_add e1 e2
      _ = _ := by ring

end ProofsB.Mxw

end RieszChaos
