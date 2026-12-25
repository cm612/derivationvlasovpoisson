module

public import ChaosF.Section4.Proofs.SttA
public import ChaosF.Section4.Proofs.SttE

/-! # `signed_to_triple`: the shared bound of the form `H` (used by P3-P6)

`stt_Hbound`: `|H_{ij}(t)·w| ≤ C q N^η |w| / max(ε, |\bar x_{ij}|)^3`, and `stt_Hbound_int`, the same integrated over the step. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Filter ChaosF.S4
open scoped Topology ContDiff RealInnerProductSpace

/-- The derivative of a radial field `φ(|x|) x` away from `0`. -/
theorem stt_radial_fderiv_le (φ : ℝ → ℝ) (d : ℝ) (y w : Pos) (hy : y ≠ 0) (hφ : HasDerivAt φ d ‖y‖) :
    ‖fderiv ℝ (fun z : Pos => φ ‖z‖ • z) y w‖ ≤ (|φ ‖y‖| + ‖y‖ * |d|) * ‖w‖ := by
  have ha : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hn : HasFDerivAt (fun z : Pos => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).sqrt (pow_ne_zero 2 ha.ne')
    have he : (fun z : Pos => Real.sqrt (‖z‖ ^ 2)) = fun z => ‖z‖ := by
      funext z; exact Real.sqrt_sq (norm_nonneg _)
    rw [he, Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    ext v
    simp
    field_simp [ha.ne']
  have h := (hφ.comp_hasFDerivAt y hn).smul (hasFDerivAt_id y)
  have h' : HasFDerivAt (fun z : Pos => φ ‖z‖ • z)
      (φ ‖y‖ • ContinuousLinearMap.id ℝ Pos + ((d / ‖y‖) • innerSL ℝ y).smulRight y) y := by
    refine h.congr_fderiv ?_
    ext1 v
    simp [div_eq_mul_inv, mul_assoc, smul_smul]
  rw [h'.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ha]
  have hi : |⟪y, w⟫| ≤ ‖y‖ * ‖w‖ := abs_real_inner_le_norm y w
  have h1 : |d| / ‖y‖ * |⟪y, w⟫| * ‖y‖ ≤ ‖y‖ * |d| * ‖w‖ := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) ha.le).trans_eq ?_
    field_simp
  linarith

/-- The derivative of `K^R` at distance at least `r_*`. -/
theorem stt_Dbound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → ∀ N ≥ N₀, ∀ y w : Pos, stt_r E N < ‖y‖ →
      ‖fderiv ℝ (nearK E χ N) y w‖ ≤ C * powScale 1 N * ‖w‖ / max (E.ε N) ‖y‖ ^ 3 := by
  obtain ⟨C, hC, hcoef⟩ := stt_radial_coeff hχ Cf
  obtain ⟨hσ0, hσ⟩ := stt_sigma
  obtain ⟨n₁, hcore⟩ := miss_core_small
  refine ⟨C + 4, by positivity, n₁ + 2, fun E hE N hN y w hry => ?_⟩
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
  have hr : stt_r E N = ε * powScale (-10350) N := rfl
  set r := stt_r E N with hrd
  have hr0 : 0 < r := by rw [hr]; unfold powScale; positivity
  have hrε : ε / r = (N:ℝ) ^ (10350 * eta) := by
    rw [hr, div_mul_cancel_left₀ hε.ne']
    unfold powScale
    rw [← Real.rpow_neg hn.le]; congr 1; push_cast; ring
  have h1εr : 1 ≤ ε / r := by
    rw [hrε]; exact Real.one_le_rpow hn1 (by norm_num [eta])
  set G := (ε / r) ^ sigmaStar with hG
  have hG1 : 1 ≤ G := Real.one_le_rpow h1εr hσ0.le
  have hG0 : 0 ≤ G := le_trans zero_le_one hG1
  have hGN : G ≤ powScale 1 N := by
    rw [hG, hrε]
    unfold powScale
    rw [← Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta, sigmaStar])
  have ha : 0 < ‖y‖ := hr0.trans hry
  have hy : y ≠ 0 := norm_pos_iff.mp ha
  set a := ‖y‖ with had
  have hm : 0 < max ε a := lt_of_lt_of_le hε (le_max_left _ _)
  set u := a / ε with hu
  have hu0 : 0 < u := div_pos ha hε
  obtain ⟨φ', φ'', hφ⟩ := hcoef E.ζ hE.cut hE.core ε τ hε (by linarith)
  have h := hφ a ha
  have hKr := stt_nearK_radial (E := E) (χ := χ) (N := N) (hεd ▸ hε)
  rw [← hεd, ← hτd] at hKr
  have hmain := stt_radial_fderiv_le (fun s => χ (s / τ) * (ε ^ (-3 : ℝ) * stt_m E.ζ (s / ε))) (φ' a) y w hy h.1
  rw [← hKr, ← had] at hmain
  have e3 : ε ^ (-3 : ℝ) = (ε ^ 3)⁻¹ := by
    rw [Real.rpow_neg hε.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  -- both radial quantities are at most `(const) G / max^3`
  have key : ε ^ (-3 : ℝ) * stt_m E.ζ u ≤ 4 * G / max ε a ^ 3 ∧
      a * (ε ^ (-4 : ℝ) * stt_w u) ≤ G / max ε a ^ 3 ∧ 0 ≤ stt_m E.ζ u := by
    have hz := hE.cut.mem_Icc u hu0.le
    have hm0 : 0 ≤ stt_m E.ζ u := by
      unfold stt_m
      exact add_nonneg (mul_nonneg hz.1 (Real.rpow_nonneg hu0.le _))
        (mul_nonneg (by linarith [hz.2]) (Real.rpow_nonneg hu0.le _))
    have e4 : a * (ε ^ (-4 : ℝ) * stt_w u) = ε ^ (-3 : ℝ) * (u * stt_w u) := by
      rw [show (-3:ℝ) = 1 + -4 by norm_num, Real.rpow_add hε, Real.rpow_one, hu]
      field_simp
    have hmul (e : ℝ) : u * u ^ (e - 1) = u ^ e := by
      have h := Real.rpow_add hu0 1 (e - 1)
      rw [Real.rpow_one, show (1:ℝ) + (e - 1) = e by ring] at h
      exact h.symm
    rcases le_or_gt u 1 with h1 | h1
    · have haε : a ≤ ε := by
        rw [hu, div_le_one hε] at h1; exact h1
      have hmax : max ε a = ε := max_eq_left haε
      have huG : u ^ (-sigmaStar) ≤ G := by
        have h2 : u ^ (-sigmaStar) = (ε / a) ^ sigmaStar := by
          rw [Real.rpow_neg hu0.le, ← Real.inv_rpow hu0.le, hu, inv_div]
        rw [h2, hG]
        exact Real.rpow_le_rpow (div_pos hε ha).le (div_le_div_of_nonneg_left hε.le hr0 hry.le) hσ0.le
      have hu1 : 1 ≤ u ^ (-sigmaStar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 h1 (by linarith)
      have hsecond : (1 - E.ζ u) * u ^ (-3 : ℝ) ≤ 3 * u ^ (-sigmaStar) := by
        rcases le_or_gt u (3/4) with h34 | h34
        · rw [hE.cut.one_of_le u hu0.le h34, sub_self, zero_mul]; positivity
        · have h3 : u ^ (-3 : ℝ) ≤ 3 := by
            have h4 : u ^ (-3 : ℝ) ≤ (3/4 : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) h34.le (by norm_num)
            refine h4.trans ?_
            rw [Real.rpow_neg (by norm_num), show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
            norm_num
          have h5 := mul_le_mul (show 1 - E.ζ u ≤ 1 by linarith [hz.1]) h3 (Real.rpow_nonneg hu0.le _) zero_le_one
          linarith
      have hmG : stt_m E.ζ u ≤ 4 * G := by
        unfold stt_m
        have h6 := mul_le_mul_of_nonneg_right hz.2 (Real.rpow_nonneg hu0.le (-sigmaStar))
        linarith
      refine ⟨?_, ?_, hm0⟩
      · rw [hmax, e3, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hmG (by positivity)
      · have h7 : u * stt_w u = u ^ (-sigmaStar) := by
          rw [show stt_w u = u ^ (-sigmaStar - 1) from if_pos h1]; exact hmul _
        rw [hmax, e4, h7, e3, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left huG (by positivity)
    · have haε : ε ≤ a := by
        rw [hu, one_lt_div hε] at h1; exact h1.le
      have hmax : max ε a = a := max_eq_right haε
      have h8 : ε ^ (-3 : ℝ) * u ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by
        rw [← Real.mul_rpow hε.le hu0.le, hu, mul_div_cancel₀ _ hε.ne', Real.rpow_neg ha.le,
          show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      have hmG : stt_m E.ζ u = u ^ (-3 : ℝ) := by
        unfold stt_m
        rw [hE.cut.zero_of_ge u h1.le]; ring
      refine ⟨?_, ?_, hm0⟩
      · rw [hmax, hmG, h8, div_eq_mul_inv]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      · have h7 : u * stt_w u = u ^ (-3 : ℝ) := by
          rw [show stt_w u = u ^ (-4 : ℝ) from if_neg (not_le.2 h1), show (-4:ℝ) = -3 - 1 by norm_num]; exact hmul _
        rw [hmax, e4, h7, h8, div_eq_mul_inv]
        exact le_mul_of_one_le_left (by positivity) hG1
  obtain ⟨k1, k2, hm0⟩ := key
  have hX := hχ.range (a / τ)
  have bX : |χ (a / τ)| ≤ 1 := abs_le.2 ⟨by linarith [hX.1], hX.2⟩
  have b1 : |χ (a / τ) * (ε ^ (-3 : ℝ) * stt_m E.ζ u)| ≤ 4 * G / max ε a ^ 3 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hε.le (-3 : ℝ)) hm0)]
    exact (mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hε.le _) hm0) bX).trans k1
  have b2 : a * |φ' a| ≤ C * (G / max ε a ^ 3) := by
    refine (mul_le_mul_of_nonneg_left h.2.2.1 ha.le).trans ?_
    have := mul_le_mul_of_nonneg_left k2 hC.le
    exact le_of_eq_of_le (by ring) this
  have hsum : |χ (a / τ) * (ε ^ (-3 : ℝ) * stt_m E.ζ u)| + a * |φ' a| ≤ (C + 4) * (G / max ε a ^ 3) := by
    refine (add_le_add b1 b2).trans_eq (by ring)
  refine hmain.trans ((mul_le_mul_of_nonneg_right hsum (norm_nonneg _)).trans ?_)
  have h9 : (C + 4) * (G / max ε a ^ 3) ≤ (C + 4) * (powScale 1 N / max ε a ^ 3) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hGN (by positivity)) (by positivity)
  exact (mul_le_mul_of_nonneg_right h9 (norm_nonneg _)).trans_eq (by ring)

/-- **The shared bound of `H`**, for all marks and all times of the window. -/
theorem stt_Hbound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → ∀ N ≥ N₀, ∀ t ∈ paddedWindow E.T pad, ∀ (z z' : Phase) (w : Pos),
      |Step.Hform N E χ (nearK E χ N) (stt_r E N) t z z' w| ≤
        C * charge N * powScale 1 N * ‖w‖ / max (E.ε N) ‖z.1 - z'.1‖ ^ 3 := by
  obtain ⟨C, hC, n₀, hD⟩ := stt_Dbound χ hχ pad Cf cf
  refine ⟨2 * (|Cf| + 1) * C, by positivity, n₀ + 2, fun E hE N hN t ht z z' w => ?_⟩
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 ≤ charge N := inv_nonneg.2 hn.le
  have hε : 0 < E.ε N := by
    unfold Env.ε coreRadius; exact Real.rpow_pos_of_pos hn _
  have hr0 : 0 < stt_r E N := by unfold stt_r powScale; positivity
  have hp1 : 0 ≤ powScale 1 N := by unfold powScale; positivity
  have hrhs : 0 ≤ 2 * (|Cf| + 1) * C * charge N * powScale 1 N * ‖w‖ / max (E.ε N) ‖z.1 - z'.1‖ ^ 3 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hq) hp1) (norm_nonneg _))
      (pow_nonneg (hε.le.trans (le_max_left _ _)) 3)
  have hsb (z : Phase) : ‖score E.f t z‖ ≤ |Cf| + 1 := by
    have h := hE.data.field_score_derivatives t ht z 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h
    linarith [norm_nonneg (RepulsiveChaos.E E.f t z.1), le_abs_self Cf]
  unfold Step.Hform
  by_cases h : ‖z.1 - z'.1‖ / stt_r E N ≤ 1
  · rw [hχ.inner _ h, sub_self, zero_mul, mul_zero, abs_zero]
    exact hrhs
  have hry : stt_r E N < ‖z.1 - z'.1‖ := by
    rw [not_le, one_lt_div hr0] at h; exact h
  have hθ := hχ.range (‖z.1 - z'.1‖ / stt_r E N)
  have hθ1 : |1 - χ (‖z.1 - z'.1‖ / stt_r E N)| ≤ 1 := abs_le.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [abs_mul, abs_mul, abs_of_nonneg hq]
  have hin : |⟪score E.f t z - score E.f t z', fderiv ℝ (nearK E χ N) (z.1 - z'.1) w⟫| ≤
      2 * (|Cf| + 1) * (C * powScale 1 N * ‖w‖ / max (E.ε N) ‖z.1 - z'.1‖ ^ 3) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ (hD E hE N (by omega) _ w hry) (norm_nonneg _) (by positivity))
    refine (norm_sub_le _ _).trans ?_
    linarith [hsb z, hsb z']
  refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hθ1).trans hin) hq).trans_eq (by ring)

/-- The reference distance of a pair is continuous on the step. -/
theorem stt_dist_cont {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (Z : ℝ → Config N) (back : Bool) (i j : Fin N) (r : ℝ) :
    ContinuousOn (fun t => max r ‖(I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1‖)
      (Icc I.a I.b) := by
  have hi : ContinuousOn (fun t => (I.path E back t (Z (I.from' back) i)).1) (Icc I.a I.b) :=
    (stt_ref_cont hE Z I ht back i).fst
  have hj : ContinuousOn (fun t => (I.path E back t (Z (I.from' back) j)).1) (Icc I.a I.b) :=
    (stt_ref_cont hE Z I ht back j).fst
  exact continuousOn_const.sup (hi.sub hj).norm

/-- **The integrated form**: `|∫_I H_{ij} w| ≤ C N^η ∫_I B q / max(ε,|\bar x_{ij}|)^3` when `|w| ≤ B` on the step. -/
theorem stt_Hbound_int (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → ∀ N ≥ N₀, ∀ I : Step N, I.InTime E.T →
      ∀ (Z : ℝ → Config N) (back : Bool) (i j : Fin N) (w : ℝ → Pos), ContinuousOn w (Icc I.a I.b) →
      ∀ B : ℝ → ℝ, ContinuousOn B (Icc I.a I.b) → (∀ t ∈ Icc I.a I.b, ‖w t‖ ≤ B t) →
      |∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t
          (I.path E back t (Z (I.from' back) i)) (I.path E back t (Z (I.from' back) j)) (w t)| ≤
        C * powScale 1 N * ∫ t in I.a..I.b, B t *
          (charge N / max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1‖ ^ 3) := by
  obtain ⟨C, hC, n₀, hH⟩ := stt_Hbound χ hχ pad Cf cf
  refine ⟨C, hC, n₀ + 2, fun E hE N hN I ht Z back i j w hw B hB hwB => ?_⟩
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 ≤ charge N := inv_nonneg.2 hn.le
  have hε : 0 < E.ε N := by
    unfold Env.ε coreRadius; exact Real.rpow_pos_of_pos hn _
  have hp1 : 0 ≤ powScale 1 N := by unfold powScale; positivity
  have hu : uIcc I.a I.b = Icc I.a I.b := uIcc_of_le ht.order
  have hHc := stt_H_cont hE hχ hε (by omega) Z I ht back i j w hw
  have hRc : ContinuousOn (fun t => B t * (charge N / max (E.ε N)
      ‖(I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1‖ ^ 3)) (Icc I.a I.b) := by
    refine hB.mul (continuousOn_const.div ((stt_dist_cont hE I ht Z back i j (E.ε N)).pow 3) fun t _ => ?_)
    exact pow_ne_zero 3 (lt_of_lt_of_le hε (le_max_left _ _)).ne'
  rw [← intervalIntegral.integral_const_mul]
  have hHc' := (hu.symm ▸ hHc : ContinuousOn _ (uIcc I.a I.b)).intervalIntegrable (μ := volume)
  have hRc' := (hu.symm ▸ hRc : ContinuousOn _ (uIcc I.a I.b)).intervalIntegrable (μ := volume)
  refine (intervalIntegral.abs_integral_le_integral_abs ht.order).trans
    (intervalIntegral.integral_mono_on ht.order hHc'.abs (hRc'.const_mul (C * powScale 1 N)) fun t htm => ?_)
  refine (hH E hE N (by omega) t (stt_sub_window hE I ht htm) _ _ _).trans ?_
  have hm : 0 < max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1‖ ^ 3 :=
    pow_pos (lt_of_lt_of_le hε (le_max_left _ _)) 3
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hm]
  have h := mul_le_mul_of_nonneg_left (hwB t htm) (mul_nonneg (mul_nonneg hC.le hq) hp1)
  exact h.trans_eq (by ring)

end ChaosF.Proofs
