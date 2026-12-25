module

public import ChaosF.Section4.Proofs.SttLb
public import ChaosF.Section4.Proofs.SttFc
public import ChaosF.Section4.Proofs.SttFe

/-! # `signed_to_triple`, P2c (third part): the far pairs, the scalings, and `stt_LinPiece` -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset Classical
open ChaosF ChaosF.S4

/-- `C_+ ≤ 7 p N^{8400 η}`. -/
lemma stt_CPlus_le {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 1 ≤ N) :
    CPlus (coreRadius β N) (scH N) (scd N) N ≤ 7 * likelihoodScale N * powScale 8400 N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hmono {a b : ℝ} (h : a ≤ b) : (N:ℝ) ^ a ≤ (N:ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hn1 h
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hP1 : 1 ≤ powScale 8400 N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hH : scH N = (N:ℝ) ^ ((-260880) * eta) := by unfold scH powScale; norm_num
  have hd : scd N = (N:ℝ) ^ ((-370559) * eta) := by unfold scd powScale; norm_num
  have hl : likelihoodScale N = (N:ℝ) ^ (100315 * eta) := rfl
  have hq : charge N = (N:ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; rfl
  have h1 : Real.sqrt (N * scH N ^ 3) ≤ likelihoodScale N * powScale 8400 N := by
    have h2 : (N:ℝ) * scH N ^ 3 = (N:ℝ) ^ (1 + 3 * ((-260880) * eta)) := by
      rw [hH, ← Real.rpow_natCast, ← Real.rpow_mul hn.le, Real.rpow_add hn, Real.rpow_one]
      congr 2
      push_cast
      ring
    rw [h2, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, hl]
    unfold powScale
    rw [← Real.rpow_add hn]
    exact hmono (by norm_num [eta])
  have hOm : Omega (coreRadius β N) (scH N) N ≤ 2 * (N:ℝ) ^ (258 / 1000 : ℝ) := by
    unfold Omega
    have h2 : (scH N ^ 5 * charge N ^ 2 / (likelihoodScale N * coreRadius β N ^ 6)) ^ (1 / 4 : ℝ) ≤ (N:ℝ) ^ (258 / 1000 : ℝ) := by
      have he : coreRadius β N = (N:ℝ) ^ (-β) := rfl
      rw [hq, he, hl, hH]
      simp only [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
      rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_sub hn, ← Real.rpow_mul hn.le]
      refine hmono ?_
      norm_num [eta]
      linarith [hβ.2]
    have h3 : 1 ≤ (N:ℝ) ^ (258 / 1000 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    linarith
  have ha : a0 (scd N) N + scH N ≤ 3 * (N:ℝ) ^ (-(2588 / 10000) : ℝ) := by
    unfold a0
    have h2 : scD N * likelihoodScale N ^ (1 / 3 : ℝ) ≤ (N:ℝ) ^ (-(2588 / 10000) : ℝ) := by
      unfold scD
      rw [hl, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
      exact hmono (by norm_num [eta])
    have h3 : charge N / scd N ^ 2 ≤ (N:ℝ) ^ (-(2588 / 10000) : ℝ) := by
      rw [hq, hd, ← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_sub hn]
      exact hmono (by norm_num [eta])
    have h4 : scH N ≤ (N:ℝ) ^ (-(2588 / 10000) : ℝ) := by rw [hH]; exact hmono (by norm_num [eta])
    linarith
  have hsum0 : 0 ≤ a0 (scd N) N + scH N := by
    refine add_nonneg ?_ (by rw [hH]; positivity)
    unfold a0 scD
    refine add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) ?_
    exact div_nonneg (by rw [hq]; positivity) (sq_nonneg _)
  have h2 : likelihoodScale N * Omega (coreRadius β N) (scH N) N * (a0 (scd N) N + scH N) ≤
      6 * likelihoodScale N * powScale 8400 N := by
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hOm (show 0 ≤ likelihoodScale N by linarith)) ha hsum0
      (mul_nonneg (by linarith) (by positivity))
    refine h3.trans ?_
    have h4 : (N:ℝ) ^ (258 / 1000 : ℝ) * (N:ℝ) ^ (-(2588 / 10000) : ℝ) ≤ powScale 8400 N := by
      unfold powScale
      rw [← Real.rpow_add hn]
      exact hmono (by norm_num [eta])
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 6 * likelihoodScale N by linarith)
    exact le_trans (le_of_eq (by ring)) h5
  unfold CPlus
  linarith

/-- `h^{5/2} N^{1/2} ≤ p h N^{8400 η}`. -/
lemma stt_far_scale {N : ℕ} (hN : 1 ≤ N) (A : ℝ) (hA : 0 ≤ A) (B : ℝ) (hB : 0 ≤ B) :
    scH N ^ 2 * (Real.sqrt (A * scH N) * Real.sqrt (B * N)) ≤
      Real.sqrt (A * B) * (likelihoodScale N * scH N * powScale 8400 N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hH : scH N = (N:ℝ) ^ ((-260880) * eta) := by unfold scH powScale; norm_num
  have hH0 : 0 < scH N := by rw [hH]; positivity
  have h1 : Real.sqrt (A * scH N) * Real.sqrt (B * N) = Real.sqrt (A * B) * Real.sqrt (N * scH N) := by
    rw [← Real.sqrt_mul (mul_nonneg hA hH0.le), ← Real.sqrt_mul (mul_nonneg hA hB)]
    congr 1
    ring
  have h2 : scH N * Real.sqrt (N * scH N) ≤ likelihoodScale N * powScale 8400 N := by
    have h3 : (N:ℝ) * scH N = (N:ℝ) ^ (1 + (-260880) * eta) := by
      rw [hH, Real.rpow_add hn, Real.rpow_one]
    rw [h3, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, hH, ← Real.rpow_add hn]
    unfold likelihoodScale powScale
    rw [← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  rw [h1]
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.sqrt_nonneg (A * B)) hH0.le)
  exact le_trans (le_of_eq (by ring)) (h4.trans_eq (by ring))

/-- **A far pair**: the integrated remainder. -/
theorem stt_far_rem {N : ℕ} {I : Step N} {E : Env} {Z : ℝ → Config N} {pad Cf cf : ℝ} {χ : ℝ → ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0 < I.h) (hN : 2 ≤ N) (back : Bool)
    (hε0 : 0 < E.ε N) (hε : E.ε N ≤ dPlus I.h N / 4)
    {CT : ℝ} (hCT : 0 ≤ CT)
    (hTay : ∀ x y : Pos, y ≠ 0 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ powScale (-20000) N → ‖x - y‖ ≤ δ * max (E.ε N) ‖y‖ →
      ‖stt_rem E χ N x y‖ ≤ CT * δ * (δ * E.ε N / stt_r E N * stt_env (E.ε N) y +
        (if ‖y‖ < 2 * stt_r E N then (E.ε N)⁻¹ ^ 2 * (E.ε N / ‖y‖) ^ sigmaStar else 0)))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hΛs : Λ * powScale (-20700) N ≤ powScale (-20000) N)
    (hZ : E.Solution Z) (s : Fin N → ℝ) (i j : Fin N)
    (hsi : ∀ t ∈ Icc I.a I.b, ‖I.dev E Z back t i‖ ≤ s i) (hsj : ∀ t ∈ Icc I.a I.b, ‖I.dev E Z back t j‖ ≤ s j)
    (hfar : ¬ I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
    (hrel : ∀ t ∈ Icc I.a I.b, ‖((Z t i).1 - (Z t j).1) - ((I.ref E Z back t i).1 - (I.ref E Z back t j).1)‖ ≤
      Λ * powScale (-20700) N * max (E.ε N) ‖(I.ref E Z back t i).1 - (I.ref E Z back t j).1‖) :
    (∫ t in I.a..I.b, charge N * ‖stt_rem E χ N ((Z t i).1 - (Z t j).1) ((I.ref E Z back t i).1 - (I.ref E Z back t j).1)‖) ≤
      CT * Λ * powScale (-10350) N * I.h ^ 2 *
        (I.Bker E back (dPlus I.h N) (Z (I.from' back) i) (Z (I.from' back) j) * (s i + s j)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 ≤ charge N := inv_nonneg.2 hn.le
  set z := Z (I.from' back) i with hz
  set z' := Z (I.from' back) j with hz'
  set δ := Λ * powScale (-20700) N with hδd
  have hp0 (k : ℤ) : 0 < powScale k N := Real.rpow_pos_of_pos hn _
  have hδ : 0 ≤ δ := mul_nonneg hΛ (hp0 _).le
  have hr : E.ε N / stt_r E N = powScale 10350 N := by
    have h1 : powScale 10350 N * powScale (-10350) N = 1 := by
      unfold powScale
      rw [← Real.rpow_add hn]
      norm_num
    unfold stt_r
    rw [div_eq_iff (mul_pos hε0 (hp0 _)).ne']
    linear_combination (-(E.ε N)) * h1
  have hrle : stt_r E N ≤ E.ε N := by
    unfold stt_r
    refine mul_le_of_le_one_right hε0.le ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hδP : δ * powScale 10350 N = Λ * powScale (-10350) N := by
    have h1 : powScale (-20700) N * powScale 10350 N = powScale (-10350) N := by
      unfold powScale
      rw [← Real.rpow_add hn]
      congr 1
      push_cast
      ring
    rw [hδd, mul_assoc, h1]
  set w := fun t => (I.path E back t z).1 - (I.path E back t z').1 with hw
  have hdp0 : 0 < dPlus I.h N := by linarith
  have hwc : ContinuousOn w (Icc I.a I.b) := by
    have h1 := (ratio_path_cont I E hE ht back z).fst
    have h2 := (ratio_path_cont I E hE ht back z').fst
    exact h1.sub h2
  have hgc : ContinuousOn (fun t => (max (dPlus I.h N) ‖w t‖ ^ 3)⁻¹) (Icc I.a I.b) :=
    ((continuousOn_const.sup hwc.norm).pow 3).inv₀ fun t _ => pow_ne_zero _ (lt_of_lt_of_le hdp0 (le_max_left _ _)).ne'
  have hs0 : 0 ≤ s i + s j := by
    have := (norm_nonneg _).trans (hsi I.a ⟨le_rfl, ht.order⟩)
    have := (norm_nonneg _).trans (hsj I.a ⟨le_rfl, ht.order⟩)
    linarith
  have hsub : uIcc I.a I.b = Icc I.a I.b := uIcc_of_le ht.order
  have hpt (t : ℝ) (htm : t ∈ Icc I.a I.b) :
      charge N * ‖stt_rem E χ N ((Z t i).1 - (Z t j).1) (w t)‖ ≤
        CT * Λ * powScale (-10350) N * I.h * (s i + s j) * (charge N * (max (dPlus I.h N) ‖w t‖ ^ 3)⁻¹) := by
    have hf := stt_far_rho (I := I) (back := back) (show E.ε N ≤ dPlus I.h N by linarith) hfar htm
    have hrho : dPlus I.h N < ‖w t‖ := lt_of_lt_of_le (not_le.1 hfar) hf.1
    have hmax : max (dPlus I.h N) ‖w t‖ = ‖w t‖ := max_eq_right hrho.le
    have hw0 : 0 < ‖w t‖ := hdp0.trans hrho
    have hwε : max (E.ε N) ‖w t‖ = ‖w t‖ := max_eq_right (by linarith)
    set x := (Z t i).1 - (Z t j).1 with hx
    have hxw : ‖x - w t‖ ≤ δ * ‖w t‖ := by
      have := hrel t htm
      change ‖x - w t‖ ≤ δ * max (E.ε N) ‖w t‖ at this
      rwa [hwε] at this
    set ρ := ‖x - w t‖ / ‖w t‖ with hρ
    have hρ0 : 0 ≤ ρ := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hρδ : ρ ≤ δ := (div_le_iff₀ hw0).2 hxw
    have h1 := hTay x (w t) (norm_pos_iff.1 hw0) ρ hρ0 (hρδ.trans hΛs)
      (by rw [hwε, hρ, div_mul_cancel₀ _ hw0.ne'])
    have henv : stt_env (E.ε N) (w t) = (‖w t‖ ^ 2)⁻¹ := by
      unfold stt_env
      rw [if_neg (not_le.2 (by linarith))]
    have hind : ¬ ‖w t‖ < 2 * stt_r E N := not_lt.2 (by linarith)
    rw [henv, if_neg hind, add_zero, mul_div_assoc, hr] at h1
    have h2 : CT * ρ * (ρ * powScale 10350 N * (‖w t‖ ^ 2)⁻¹) ≤
        CT * Λ * powScale (-10350) N * ‖x - w t‖ * (‖w t‖ ^ 3)⁻¹ := by
      have e : CT * ρ * (ρ * powScale 10350 N * (‖w t‖ ^ 2)⁻¹) =
          (ρ * powScale 10350 N) * (CT * ‖x - w t‖ * (‖w t‖ ^ 3)⁻¹) := by
        rw [hρ]; field_simp
      rw [e]
      have h3 : ρ * powScale 10350 N ≤ Λ * powScale (-10350) N :=
        (mul_le_mul_of_nonneg_right hρδ (hp0 _).le).trans hδP.le
      refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg (mul_nonneg hCT (norm_nonneg _))
        (inv_nonneg.2 (pow_nonneg hw0.le _)))).trans_eq (by ring)
    have hdev (k : Fin N) (hk : ‖I.dev E Z back t k‖ ≤ s k) : ‖(Z t k).1 - (I.ref E Z back t k).1‖ ≤ I.h * s k := by
      have h1 : ‖I.h⁻¹ • ((Z t k).1 - (I.ref E Z back t k).1)‖ ≤ s k := (norm_fst_le _).trans hk
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hh.le
      rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at h2
    have hxs : ‖x - w t‖ ≤ I.h * (s i + s j) := by
      have e : x - w t = ((Z t i).1 - (I.ref E Z back t i).1) - ((Z t j).1 - (I.ref E Z back t j).1) := by
        change ((Z t i).1 - (Z t j).1) - ((I.ref E Z back t i).1 - (I.ref E Z back t j).1) = _
        abel
      rw [e, mul_add]
      exact (norm_sub_le _ _).trans (add_le_add (hdev i (hsi t htm)) (hdev j (hsj t htm)))
    rw [hmax]
    have h4 := h1.trans h2
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxs
      (show 0 ≤ CT * Λ * powScale (-10350) N from mul_nonneg (mul_nonneg hCT hΛ) (hp0 _).le))
      (inv_nonneg.2 (pow_nonneg hw0.le 3))) hq
    exact (mul_le_mul_of_nonneg_left h4 hq).trans (h5.trans_eq (by ring))
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ.2 t).continuousAt
  have hxc : ContinuousOn (fun t => (Z t i).1 - (Z t j).1) (Icc I.a I.b) :=
    (((continuous_apply i).comp hZc).fst.sub ((continuous_apply j).comp hZc).fst).continuousOn
  have hfi : IntervalIntegrable (fun t => charge N * ‖stt_rem E χ N ((Z t i).1 - (Z t j).1) (w t)‖) volume I.a I.b ∨ True :=
    Or.inr trivial
  have hgi : IntervalIntegrable (fun t => CT * Λ * powScale (-10350) N * I.h * (s i + s j) *
      (charge N * (max (dPlus I.h N) ‖w t‖ ^ 3)⁻¹)) volume I.a I.b :=
    (continuousOn_const.mul (continuousOn_const.mul hgc)).intervalIntegrable_of_Icc ht.order
  change (∫ t in I.a..I.b, charge N * ‖stt_rem E χ N ((Z t i).1 - (Z t j).1) (w t)‖) ≤ _
  have h1 : (∫ t in I.a..I.b, charge N * ‖stt_rem E χ N ((Z t i).1 - (Z t j).1) (w t)‖) ≤
      ∫ t in I.a..I.b, CT * Λ * powScale (-10350) N * I.h * (s i + s j) *
        (charge N * (max (dPlus I.h N) ‖w t‖ ^ 3)⁻¹) := by
    have h0 := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => charge N * ‖stt_rem E χ N ((Z t i).1 - (Z t j).1) (w t)‖)
      ht.order (Filter.Eventually.of_forall fun t htm => by
        rw [Real.norm_of_nonneg (mul_nonneg hq (norm_nonneg _))]
        exact hpt t (Ioc_subset_Icc_self htm)) hgi
    exact (le_abs_self _).trans h0
  refine h1.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold Step.Bker
  change _ = CT * Λ * powScale (-10350) N * I.h ^ 2 *
    (charge N / I.h * (∫ t in I.a..I.b, (max (dPlus I.h N) ‖w t‖ ^ 3)⁻¹) * (s i + s j))
  field_simp

end ChaosF.Proofs
