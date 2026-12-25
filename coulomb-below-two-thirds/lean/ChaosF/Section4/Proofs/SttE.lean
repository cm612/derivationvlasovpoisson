module

public import ChaosF.Section4.Proofs.SttC

/-! # `signed_to_triple`, P2a: proof of `stt_Taylor` -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Filter ChaosF.S4
open scoped Topology ContDiff

/-- **P2a**. -/
theorem stt_taylor (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (pad Cf cf : ℝ) : stt_Taylor χ pad Cf cf := by
  obtain ⟨C, hC, hcoef⟩ := stt_radial_coeff hχ Cf
  obtain ⟨hσ0, hσ⟩ := stt_sigma
  obtain ⟨n₁, hcore⟩ := miss_core_small
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (show (0:ℝ) < 9650 * eta by norm_num [eta])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4)
  refine ⟨96 * C + 4, by positivity, n₁ + n₂ + 2, fun E hE N hN x y hy δ hδ hδ1 hxy => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  set ε := E.ε N with hεd
  have hε : 0 < ε := by
    rw [hεd]; unfold Env.ε coreRadius; exact Real.rpow_pos_of_pos hn _
  set τ := scTau N with hτd
  have hτ : 16 * ε ≤ τ := by
    have h := hcore N (by omega) hN2 E.β hE.beta ⟨0, 0, scH N, scd N, ∅, 0⟩ (Or.inl ⟨rfl, rfl⟩)
    change ε ≤ scd N / 16 at h
    have h2 : scd N ≤ τ := by
      rw [hτd]; unfold scd scTau powScale
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    linarith
  set ρ := powScale (-10350) N with hρd
  have hρ0 : 0 < ρ := by rw [hρd]; unfold powScale; exact Real.rpow_pos_of_pos hn _
  have h4 : (4:ℝ) ≤ (N:ℝ) ^ (9650 * eta) := hn₂ N (by omega)
  have hsplit : powScale (-20000) N * (N:ℝ) ^ (9650 * eta) = ρ := by
    rw [hρd]; unfold powScale; rw [← Real.rpow_add hn]; congr 1; push_cast; ring
  have hp2 : 0 ≤ powScale (-20000) N := by unfold powScale; positivity
  have hδρ : 4 * δ ≤ ρ := by
    have := mul_le_mul hδ1 h4 (by norm_num) hp2
    rw [hsplit] at this
    linarith
  have hρ4 : ρ ≤ 1 / 4 := by
    have h1 : (4:ℝ) ≤ (N:ℝ) ^ (10350 * eta) :=
      h4.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta]))
    have h2 : ρ * (N:ℝ) ^ (10350 * eta) = 1 := by
      rw [hρd]; unfold powScale; rw [← Real.rpow_add hn]
      norm_num
    have h3 := mul_le_mul_of_nonneg_left h1 hρ0.le
    linarith
  have hr : stt_r E N = ε * ρ := rfl
  set r := stt_r E N with hrd
  have hr0 : 0 < r := by rw [hr]; positivity
  have hδε : 4 * δ * ε ≤ r := by
    rw [hr]; have := mul_le_mul_of_nonneg_left hδρ hε.le; linarith
  have hrε : r ≤ ε / 4 := by
    rw [hr]; have := mul_le_mul_of_nonneg_left hρ4 hε.le; linarith
  have hεr : 1 ≤ ε / r := by rw [le_div_iff₀ hr0]; linarith
  have hδ16 : δ ≤ 1 / 16 := by linarith
  have ha : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set a := ‖y‖ with had
  have hh := norm_nonneg (x - y)
  have hKr := stt_nearK_radial (E := E) (χ := χ) (N := N) (hεd ▸ hε)
  rw [← hεd, ← hτd] at hKr
  have henv0 : 0 ≤ stt_env ε y := by
    unfold stt_env; split_ifs
    · positivity
    · positivity
  have hfirst0 : 0 ≤ δ * ε / r * stt_env ε y := mul_nonneg (div_nonneg (mul_nonneg hδ hε.le) hr0.le) henv0
  have hcoreterm0 : 0 ≤ (if a < 2 * r then ε⁻¹ ^ 2 * (ε / a) ^ sigmaStar else 0) := by
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (div_nonneg hε.le ha.le) _)
    · exact le_rfl
  -- the second order remainder outside `2 r`
  have hsecond (hθ : 2 * r ≤ a) (hhalf : ‖x - y‖ ≤ a / 2) (A : ℝ)
      (hA : ∀ s ∈ Icc (a / 2) (3 * a / 2), C * (ε ^ (-4 : ℝ) * stt_w (s / ε)) ≤ A) :
      ‖stt_rem E χ N x y‖ ≤ 6 * A * ‖x - y‖ ^ 2 := by
    obtain ⟨φ', φ'', hφ⟩ := hcoef E.ζ hE.cut hE.core ε τ hε (by linarith)
    have hpos (s : ℝ) (hs : s ∈ Icc (a / 2) (3 * a / 2)) : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    have h := stt_radial_taylor (fun s => χ (s / τ) * (ε ^ (-3 : ℝ) * stt_m E.ζ (s / ε))) φ' φ'' x y hy hhalf A
      (fun s hs => (hφ s (hpos s hs)).1) (fun s hs => (hφ s (hpos s hs)).2.1)
      (fun s hs => (hφ s (hpos s hs)).2.2.1.trans (hA s hs)) (fun s hs => (hφ s (hpos s hs)).2.2.2.trans (hA s hs))
    have hθ1 : 1 - χ (‖y‖ / r) = 1 := by
      rw [hχ.outer _ ((le_div_iff₀ hr0).2 (by rw [← had]; linarith)), sub_zero]
    unfold stt_rem
    rw [← hrd, hθ1, one_smul, hKr]
    exact h.2
  by_cases hfar : 2 * ε < a
  · have hmax : max ε a = a := max_eq_right (by linarith)
    rw [hmax] at hxy
    have hhalf : ‖x - y‖ ≤ a / 2 := hxy.trans (by
      have := mul_le_mul_of_nonneg_right hδ16 ha.le; linarith)
    have hb : ∀ s ∈ Icc (a / 2) (3 * a / 2), C * (ε ^ (-4 : ℝ) * stt_w (s / ε)) ≤ C * (16 * (a ^ 4)⁻¹) := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
      have hs1 : 1 < s / ε := by rw [lt_div_iff₀ hε]; linarith [hs.1]
      have e : ε ^ (-4 : ℝ) * stt_w (s / ε) = (s ^ 4)⁻¹ := by
        rw [show stt_w (s / ε) = (s / ε) ^ (-4 : ℝ) from if_neg (not_le.2 hs1), Real.rpow_neg hε.le,
          Real.rpow_neg (div_pos hs0 hε).le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast, div_pow]
        field_simp [hε.ne', hs0.ne']
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      have h := inv_anti₀ (show 0 < (a / 2) ^ 4 by positivity) (pow_le_pow_left₀ (by positivity) hs.1 4)
      refine h.trans_eq ?_
      field_simp
      ring
    have h := hsecond (by linarith) hhalf _ hb
    have henv : stt_env ε y = (a ^ 2)⁻¹ := by
      unfold stt_env; rw [if_neg (by rw [← had]; linarith), ← had]
    have hx2 : ‖x - y‖ ^ 2 ≤ (δ * a) ^ 2 := pow_le_pow_left₀ hh hxy 2
    have h5 : 6 * (C * (16 * (a ^ 4)⁻¹)) * ‖x - y‖ ^ 2 ≤ 96 * C * δ * (δ * (a ^ 2)⁻¹) := by
      refine (mul_le_mul_of_nonneg_left hx2 (by positivity)).trans_eq ?_
      field_simp
      ring
    have h6 : δ * (a ^ 2)⁻¹ ≤ δ * ε / r * stt_env ε y := by
      rw [henv, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hδ hεr) (by positivity)
    refine h.trans (h5.trans ?_)
    refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hδ) (h6.trans (le_add_of_nonneg_right hcoreterm0))
      (mul_nonneg hδ (by positivity)) (mul_nonneg (by positivity) hδ)
  have hnear : a ≤ 2 * ε := le_of_not_gt hfar
  have hxy2 : ‖x - y‖ ≤ δ * (2 * ε) := hxy.trans (mul_le_mul_of_nonneg_left (max_le (by linarith) hnear) hδ)
  have henv : stt_env ε y = ε⁻¹ ^ 2 * Real.sqrt (ε / a) := by
    unfold stt_env; rw [if_pos (by rw [← had]; exact hnear), ← had]
  by_cases hmid : 2 * r ≤ a
  · have hhalf : ‖x - y‖ ≤ a / 2 := by linarith
    have hea : 0 < ε / a := div_pos hε ha
    have hb : ∀ s ∈ Icc (a / 2) (3 * a / 2), C * (ε ^ (-4 : ℝ) * stt_w (s / ε)) ≤
        C * (4 * (ε ^ (-4 : ℝ) * (ε / a) ^ (1 + sigmaStar))) := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
      have hse := div_pos hs0 hε
      have hw : stt_w (s / ε) ≤ (s / ε) ^ (-sigmaStar - 1) := by
        unfold stt_w
        split_ifs with h1
        · exact le_rfl
        · exact Real.rpow_le_rpow_of_exponent_le (le_of_lt (not_le.1 h1)) (by linarith)
      have h2 : (s / ε) ^ (-sigmaStar - 1) ≤ 4 * (ε / a) ^ (1 + sigmaStar) := by
        have h3 : (s / ε) ^ (-sigmaStar - 1) = (ε / s) ^ (1 + sigmaStar) := by
          rw [show -sigmaStar - 1 = -(1 + sigmaStar) by ring, Real.rpow_neg hse.le, ← Real.inv_rpow hse.le, inv_div]
        have h5 : ε / s ≤ 2 * (ε / a) := by
          rw [show 2 * (ε / a) = ε / (a / 2) by ring]
          exact div_le_div_of_nonneg_left hε.le (by positivity) hs.1
        have h6 : (2:ℝ) ^ (1 + sigmaStar) ≤ 4 := by
          have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) (show 1 + sigmaStar ≤ 2 by linarith)
          norm_num at this ⊢; exact this
        rw [h3]
        refine (Real.rpow_le_rpow (div_pos hε hs0).le h5 (by linarith)).trans ?_
        rw [Real.mul_rpow (by norm_num) hea.le]
        exact mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hea.le _)
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      exact (mul_le_mul_of_nonneg_left (hw.trans h2) (Real.rpow_nonneg hε.le _)).trans_eq (by ring)
    have h := hsecond hmid hhalf _ hb
    have hσs : (ε / a) ^ sigmaStar ≤ 2 * Real.sqrt (ε / a) := by
      rcases le_total 1 (ε / a) with h1 | h1
      · rw [Real.sqrt_eq_rpow]
        have := Real.rpow_le_rpow_of_exponent_le h1 (show sigmaStar ≤ 1 / 2 by linarith)
        linarith [Real.rpow_nonneg hea.le (1/2 : ℝ)]
      · have h2 : (1/2 : ℝ) ≤ Real.sqrt (ε / a) := by
          refine (Real.le_sqrt (by norm_num) hea.le).2 ?_
          rw [le_div_iff₀ ha]; linarith
        have h3 : (ε / a) ^ sigmaStar ≤ 1 := Real.rpow_le_one hea.le h1 hσ0.le
        linarith
    have hpow : (ε / a) ^ (1 + sigmaStar) ≤ (ε / r) * Real.sqrt (ε / a) := by
      rw [Real.rpow_add hea, Real.rpow_one]
      have h1 : ε / a ≤ ε / r / 2 := by
        rw [show ε / r / 2 = ε / (2 * r) by ring]
        exact div_le_div_of_nonneg_left hε.le (by positivity) hmid
      refine (mul_le_mul h1 hσs (Real.rpow_nonneg hea.le _) (by positivity)).trans_eq (by ring)
    have hx2 : ‖x - y‖ ^ 2 ≤ (δ * (2 * ε)) ^ 2 := pow_le_pow_left₀ hh hxy2 2
    have e4 : ε ^ (-4 : ℝ) * ε ^ 2 = ε⁻¹ ^ 2 := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε, inv_pow, ← Real.rpow_natCast ε 2, ← Real.rpow_neg hε.le]
      norm_num
    have h5 : 6 * (C * (4 * (ε ^ (-4 : ℝ) * (ε / a) ^ (1 + sigmaStar)))) * ‖x - y‖ ^ 2 ≤
        96 * C * δ * (δ * ε / r * stt_env ε y) := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hε.le _)) (by norm_num : (0:ℝ) ≤ 4)) hC.le) (by norm_num : (0:ℝ) ≤ 6))
        hx2 (sq_nonneg _) (by positivity)).trans_eq ?_
      rw [henv, ← e4]
      ring
    refine h.trans (h5.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hδ) (le_add_of_nonneg_right hcoreterm0) hfirst0
      (mul_nonneg (by positivity) hδ)
  · have hlow : a < 2 * r := lt_of_not_ge hmid
    have hmax : max ε a = ε := max_eq_left (by linarith)
    rw [hmax] at hxy
    have hδε' : δ * ε ≤ ε / 16 := by
      have := mul_le_mul_of_nonneg_right hδ16 hε.le; linarith
    have hyR : a < 3 * ε / 4 := by linarith
    have hxR : ‖x‖ ≤ 3 * ε / 4 := by
      have := norm_sub_norm_le x y
      rw [← had] at this
      linarith
    set c := ε ^ (-3 + sigmaStar : ℝ) with hc
    have hc0 : 0 ≤ c := Real.rpow_nonneg hε.le _
    have hK (z : Pos) (hz : ‖z‖ ≤ 3 * ε / 4) : nearK E χ N z = c • (‖z‖ ^ (-sigmaStar) • z) := by
      rw [hKr]
      change (χ (‖z‖ / τ) * (ε ^ (-3 : ℝ) * stt_m E.ζ (‖z‖ / ε))) • z = _
      rcases eq_or_ne z 0 with h0 | h0
      · subst h0; simp
      have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr h0
      have h1 : χ (‖z‖ / τ) = 1 := hχ.inner _ ((div_le_one (by linarith)).2 (by linarith))
      have h2 : E.ζ (‖z‖ / ε) = 1 := hE.cut.one_of_le _ (div_pos hz0 hε).le ((div_le_iff₀ hε).2 (by linarith))
      have h3 : ε ^ (-3 : ℝ) * (‖z‖ / ε) ^ (-sigmaStar) = c * ‖z‖ ^ (-sigmaStar) := by
        rw [hc, Real.div_rpow hz0.le hε.le, Real.rpow_add hε, Real.rpow_neg hε.le sigmaStar, div_inv_eq_mul]
        ring
      rw [h1, one_mul, smul_smul]
      unfold stt_m
      rw [h2, one_mul, sub_self, zero_mul, add_zero, h3]
    have hfd : ‖fderiv ℝ (nearK E χ N) y‖ ≤ c * ((1 + sigmaStar) * a ^ (-sigmaStar)) := by
      have he : nearK E χ N =ᶠ[𝓝 y] fun z => c • (‖z‖ ^ (-sigmaStar) • z) := by
        filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖y‖ < 3 * ε / 4 from hyR))] with z hz
        exact hK z hz.le
      have hd : DifferentiableAt ℝ (fun z : Pos => ‖z‖ ^ (-sigmaStar) • z) y :=
        (((contDiffAt_norm ℝ hy (n := 1)).differentiableAt (by simp)).rpow_const (Or.inl (by rw [← had]; exact ha.ne'))).smul
          differentiableAt_id
      rw [he.fderiv_eq]
      rw [show fderiv ℝ (fun z : Pos => c • (‖z‖ ^ (-sigmaStar) • z)) y =
        c • fderiv ℝ (fun z : Pos => ‖z‖ ^ (-sigmaStar) • z) y from fderiv_const_smul hd c]
      rw [norm_smul, Real.norm_of_nonneg hc0]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      have h := ChaosF.S6.restore_radial_deriv_norm y hy (-sigmaStar)
      rwa [abs_neg, abs_of_pos hσ0, ← had] at h
    have hsec : ‖nearK E χ N x - nearK E χ N y‖ ≤ c * (2 * a ^ (-sigmaStar) * ‖x - y‖) := by
      rw [hK x hxR, hK y (by rw [← had]; linarith), ← smul_sub, norm_smul, Real.norm_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_left (stt_power_secant hσ0.le (by linarith) x y hy) hc0
    have hθ : ‖1 - χ (‖y‖ / r)‖ ≤ 1 := by
      have h := hχ.range (‖y‖ / r)
      rw [Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
    have hA : 0 ≤ a ^ (-sigmaStar) := Real.rpow_nonneg ha.le _
    have hrem : ‖stt_rem E χ N x y‖ ≤ c * (4 * a ^ (-sigmaStar) * ‖x - y‖) := by
      unfold stt_rem
      rw [← hrd]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(1 - χ (‖y‖ / r)) • fderiv ℝ (nearK E χ N) y (x - y)‖ ≤
          c * ((1 + sigmaStar) * a ^ (-sigmaStar)) * ‖x - y‖ := by
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) hθ).trans ?_
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hfd hh)
      refine (add_le_add hsec h1).trans ?_
      have : 0 ≤ c * a ^ (-sigmaStar) * ‖x - y‖ := mul_nonneg (mul_nonneg hc0 hA) hh
      have h2 := mul_le_mul_of_nonneg_right (show sigmaStar ≤ 1 by linarith) this
      nlinarith only [h2]
    have h5 : c * (4 * a ^ (-sigmaStar) * ‖x - y‖) ≤ 4 * δ * (ε⁻¹ ^ 2 * (ε / a) ^ sigmaStar) := by
      have e : c * a ^ (-sigmaStar) * ε = ε⁻¹ ^ 2 * (ε / a) ^ sigmaStar := by
        rw [hc, Real.div_rpow hε.le ha.le, Real.rpow_add hε, Real.rpow_neg ha.le, inv_pow,
          show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hε.le, Real.rpow_natCast]
        field_simp
      have h := mul_le_mul_of_nonneg_left hxy (show 0 ≤ c * (4 * a ^ (-sigmaStar)) from
        mul_nonneg hc0 (mul_nonneg (by norm_num) hA))
      rw [← e]
      exact (le_of_eq (by ring)).trans (h.trans_eq (by ring))
    refine hrem.trans (h5.trans ?_)
    rw [if_pos hlow]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hδ) (le_add_of_nonneg_left hfirst0)
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (div_nonneg hε.le ha.le) _)) (mul_nonneg (by positivity) hδ)

end ChaosF.Proofs
