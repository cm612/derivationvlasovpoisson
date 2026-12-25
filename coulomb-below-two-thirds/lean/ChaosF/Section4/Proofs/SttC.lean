module

public import ChaosF.Section4.Proofs.SttB

/-! # `signed_to_triple`, P2a: the radial coefficient of `K^R` (for `stt_Taylor`, `SttE.lean`) -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Filter ChaosF.S4
open scoped Topology ContDiff

/-- The first two derivatives of the outer cutoff are bounded and vanish outside `[1,2]`. -/
theorem stt_chi_bounds {χ : ℝ → ℝ} (hχ : RadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, HasDerivAt χ (deriv χ t) t ∧ HasDerivAt (deriv χ) (deriv (deriv χ) t) t ∧
      |deriv χ t| ≤ D ∧ |deriv (deriv χ) t| ≤ D ∧ (t < 1 ∨ 2 < t → deriv χ t = 0 ∧ deriv (deriv χ) t = 0) := by
  have hs : ContDiff ℝ 2 χ := hχ.smooth.of_le (WithTop.coe_le_coe.2 le_top)
  have h2 : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) χ by exact hs)).2.2
  have hc1 : Continuous (deriv χ) := h2.continuous
  have hc2 : Continuous (deriv (deriv χ)) := h2.continuous_deriv le_rfl
  have hz (t : ℝ) (ht : t < 1 ∨ 2 < t) : deriv χ t = 0 ∧ deriv (deriv χ) t = 0 := by
    have hflat (c : ℝ) (U : Set ℝ) (hU : IsOpen U) (htU : t ∈ U) (h : ∀ s ∈ U, χ s = c) :
        deriv χ t = 0 ∧ deriv (deriv χ) t = 0 := by
      have h1 : ∀ s ∈ U, deriv χ s = 0 := by
        intro s hs
        have he : χ =ᶠ[𝓝 s] fun _ => c := Filter.eventually_of_mem (hU.mem_nhds hs) h
        rw [he.deriv_eq, deriv_const]
      refine ⟨h1 t htU, ?_⟩
      have he : deriv χ =ᶠ[𝓝 t] fun _ => (0:ℝ) := Filter.eventually_of_mem (hU.mem_nhds htU) h1
      rw [he.deriv_eq, deriv_const]
    rcases ht with ht | ht
    · exact hflat 1 (Iio 1) isOpen_Iio ht (fun s hs => hχ.inner s (le_of_lt hs))
    · exact hflat 0 (Ioi 2) isOpen_Ioi ht (fun s hs => hχ.outer s (le_of_lt hs))
  obtain ⟨D1, hD1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 3)).exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨D2, hD2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 3)).exists_bound_of_continuousOn hc2.continuousOn
  refine ⟨1 + |D1| + |D2|, by positivity, fun t => ?_⟩
  have hb : |deriv χ t| ≤ 1 + |D1| + |D2| ∧ |deriv (deriv χ) t| ≤ 1 + |D1| + |D2| := by
    by_cases ht : t ∈ Icc (0:ℝ) 3
    · have a := hD1 t ht
      have b := hD2 t ht
      rw [Real.norm_eq_abs] at a b
      constructor
      · linarith [le_abs_self D1, abs_nonneg D2]
      · linarith [le_abs_self D2, abs_nonneg D1]
    · have h : t < 1 ∨ 2 < t := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rw [(hz t h).1, (hz t h).2, abs_zero]
      exact ⟨by positivity, by positivity⟩
  exact ⟨(hs.differentiable (by norm_num) t).hasDerivAt, (h2.differentiable (by norm_num) t).hasDerivAt, hb.1, hb.2, hz t⟩

/-- The radial coefficient of `K^R` and its derivatives. -/
theorem stt_radial_coeff {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (Cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cf ζ → ∀ ε τ : ℝ, 0 < ε → 4 * ε ≤ τ →
      ∃ φ' φ'' : ℝ → ℝ, ∀ r : ℝ, 0 < r →
        HasDerivAt (fun r => χ (r / τ) * (ε ^ (-3 : ℝ) * stt_m ζ (r / ε))) (φ' r) r ∧ HasDerivAt φ' (φ'' r) r ∧
        |φ' r| ≤ C * (ε ^ (-4 : ℝ) * stt_w (r / ε)) ∧ |φ' r + r * φ'' r| ≤ C * (ε ^ (-4 : ℝ) * stt_w (r / ε)) := by
  obtain ⟨D, hD, hb⟩ := stt_chi_bounds hχ
  set C0 := 100 * (1 + |Cf|) with hC0
  have hC0p : 0 < C0 := by positivity
  refine ⟨2 * D + C0 + 4 * D + 4 * D * C0 + C0, by positivity, fun ζ hζ hζC ε τ hε hτ => ?_⟩
  have hτ0 : 0 < τ := by linarith
  set M := fun r : ℝ => ε ^ (-3 : ℝ) * stt_m ζ (r / ε) with hM
  set M1 := fun r : ℝ => ε ^ (-4 : ℝ) * stt_m1 ζ (r / ε) with hM1
  set M2 := fun r : ℝ => ε ^ (-5 : ℝ) * stt_m2 ζ (r / ε) with hM2
  have he4 : ε ^ (-3 : ℝ) * ε⁻¹ = ε ^ (-4 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hε]; norm_num
  have he5 : ε ^ (-4 : ℝ) * ε⁻¹ = ε ^ (-5 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hε]; norm_num
  have hdiv (c r : ℝ) : HasDerivAt (fun r : ℝ => r / c) c⁻¹ r := by
    have h := (hasDerivAt_id' r).div_const c
    rwa [one_div] at h
  have dM (r : ℝ) (hr : 0 < r) : HasDerivAt M (M1 r) r ∧ HasDerivAt M1 (M2 r) r := by
    have h := stt_m_deriv hζ (div_pos hr hε)
    constructor
    · refine ((h.1.comp r (hdiv ε r)).const_mul (ε ^ (-3 : ℝ))).congr_deriv ?_
      simp only [hM1]; rw [← he4]; ring
    · refine ((h.2.comp r (hdiv ε r)).const_mul (ε ^ (-4 : ℝ))).congr_deriv ?_
      simp only [hM2]; rw [← he5]; ring
  have dX (r : ℝ) : HasDerivAt (fun r => χ (r / τ)) (deriv χ (r / τ) * τ⁻¹) r ∧
      HasDerivAt (fun r => deriv χ (r / τ) * τ⁻¹) (deriv (deriv χ) (r / τ) * τ⁻¹ * τ⁻¹) r :=
    ⟨(hb (r / τ)).1.comp r (hdiv τ r),
      (show HasDerivAt (fun r => deriv χ (r / τ)) (deriv (deriv χ) (r / τ) * τ⁻¹) r from
        HasDerivAt.comp (h₂ := deriv χ) (h := fun r => r / τ) r (hb (r / τ)).2.1 (hdiv τ r)).mul_const τ⁻¹⟩
  refine ⟨fun r => deriv χ (r / τ) * τ⁻¹ * M r + χ (r / τ) * M1 r,
    fun r => deriv (deriv χ) (r / τ) * τ⁻¹ * τ⁻¹ * M r + deriv χ (r / τ) * τ⁻¹ * M1 r +
      (deriv χ (r / τ) * τ⁻¹ * M1 r + χ (r / τ) * M2 r), fun r hr => ?_⟩
  refine ⟨(dX r).1.mul (dM r hr).1, ((dX r).2.mul (dM r hr).1).add ((dX r).1.mul (dM r hr).2), ?_⟩
  set B := ε ^ (-4 : ℝ) * stt_w (r / ε) with hB
  have hs := div_pos hr hε
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hε.le _) (stt_w_nonneg hs.le)
  have hm := stt_m_bounds hζ hζC hs
  have bM1 : |M1 r| ≤ C0 * B := by
    simp only [hM1]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.le _), hB]
    exact (mul_le_mul_of_nonneg_left hm.1 (Real.rpow_nonneg hε.le _)).trans_eq (by ring)
  have bM2 : |r * M2 r| ≤ C0 * B := by
    have h : r * M2 r = ε ^ (-4 : ℝ) * ((r / ε) * stt_m2 ζ (r / ε)) := by
      simp only [hM2]; rw [← he5]; ring
    rw [h, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.le _), hB]
    exact (mul_le_mul_of_nonneg_left hm.2 (Real.rpow_nonneg hε.le _)).trans_eq (by ring)
  have hX := hχ.range (r / τ)
  have bX : |χ (r / τ)| ≤ 1 := abs_le.2 ⟨by linarith [hX.1], hX.2⟩
  have hmul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  -- the terms carrying a derivative of the cutoff
  have hcut : |deriv χ (r / τ) * τ⁻¹ * M r| ≤ 2 * D * B ∧ |r * (deriv (deriv χ) (r / τ) * τ⁻¹ * τ⁻¹ * M r)| ≤ 4 * D * B ∧
      |r * (deriv χ (r / τ) * τ⁻¹ * M1 r)| ≤ 2 * D * (C0 * B) := by
    by_cases h : r / τ < 1 ∨ 2 < r / τ
    · rw [((hb (r / τ)).2.2.2.2 h).1, ((hb (r / τ)).2.2.2.2 h).2]
      simp only [zero_mul, mul_zero, abs_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
    rw [not_or, not_lt, not_lt] at h
    have h1 : τ ≤ r := by
      have := (le_div_iff₀ hτ0).1 h.1
      linarith
    have h2 : r ≤ 2 * τ := (div_le_iff₀ hτ0).1 h.2
    have hs1 : 1 < r / ε := by
      rw [lt_div_iff₀ hε]; linarith
    have hMr : M r = r ^ (-3 : ℝ) := by
      simp only [hM, stt_m]
      rw [hζ.zero_of_ge _ hs1.le, zero_mul, zero_add, sub_zero, one_mul, Real.div_rpow hr.le hε.le]
      field_simp [(Real.rpow_pos_of_pos hε (-3 : ℝ)).ne']
    have hBr : B = r ^ (-4 : ℝ) := by
      rw [hB, show stt_w (r / ε) = (r / ε) ^ (-4 : ℝ) from if_neg (not_le.2 hs1), Real.div_rpow hr.le hε.le]
      field_simp [(Real.rpow_pos_of_pos hε (-4 : ℝ)).ne']
    have hr4 : r⁻¹ * r ^ (-3 : ℝ) = B := by
      rw [hBr, ← Real.rpow_neg_one, ← Real.rpow_add hr]; norm_num
    have hτr : τ⁻¹ ≤ 2 * r⁻¹ := by
      rw [show 2 * r⁻¹ = (r / 2)⁻¹ by rw [inv_div, div_eq_mul_inv]]
      exact inv_anti₀ (by positivity) (by linarith)
    have hrτ : r * τ⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hτ0]; exact h2
    have hτ0' : 0 ≤ τ⁻¹ := (inv_pos.2 hτ0).le
    have h3 : 0 ≤ r ^ (-3 : ℝ) := Real.rpow_nonneg hr.le _
    have d1 := (hb (r / τ)).2.2.1
    have d2 := (hb (r / τ)).2.2.2.1
    have aτ : |τ⁻¹| ≤ τ⁻¹ := (abs_of_nonneg hτ0').le
    have arτ : |r * τ⁻¹| ≤ 2 := by rw [abs_of_nonneg (mul_nonneg hr.le hτ0')]; exact hrτ
    have a3 : |r ^ (-3 : ℝ)| ≤ r ^ (-3 : ℝ) := (abs_of_nonneg h3).le
    refine ⟨?_, ?_, ?_⟩
    · rw [hMr]
      refine (hmul (hmul d1 aτ) a3).trans ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτr hD.le) h3
      exact this.trans_eq (by rw [← hr4]; ring)
    · have e : r * (deriv (deriv χ) (r / τ) * τ⁻¹ * τ⁻¹ * M r) =
          deriv (deriv χ) (r / τ) * (r * τ⁻¹) * τ⁻¹ * r ^ (-3 : ℝ) := by rw [hMr]; ring
      rw [e]
      refine (hmul (hmul (hmul d2 arτ) aτ) a3).trans ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτr (show 0 ≤ D * 2 by positivity)) h3
      exact this.trans_eq (by rw [← hr4]; ring)
    · have e : r * (deriv χ (r / τ) * τ⁻¹ * M1 r) = deriv χ (r / τ) * (r * τ⁻¹) * M1 r := by ring
      rw [e]
      exact (hmul (hmul d1 arτ) bM1).trans_eq (by ring)
  have hXM1 : |χ (r / τ) * M1 r| ≤ C0 * B := (hmul bX bM1).trans_eq (one_mul _)
  have hXM2 : |r * (χ (r / τ) * M2 r)| ≤ C0 * B := by
    rw [show r * (χ (r / τ) * M2 r) = χ (r / τ) * (r * M2 r) by ring]
    exact (hmul bX bM2).trans_eq (one_mul _)
  obtain ⟨c1, c2, c3⟩ := hcut
  have n1 : 0 ≤ D * B := mul_nonneg hD.le hB0
  have n2 : 0 ≤ D * (C0 * B) := mul_nonneg hD.le (mul_nonneg hC0p.le hB0)
  have n3 : 0 ≤ C0 * B := mul_nonneg hC0p.le hB0
  constructor
  · refine (abs_add_le _ _).trans ((add_le_add c1 hXM1).trans ?_)
    nlinarith only [n1, n2, n3]
  · have e : (deriv χ (r / τ) * τ⁻¹ * M r + χ (r / τ) * M1 r) +
        r * (deriv (deriv χ) (r / τ) * τ⁻¹ * τ⁻¹ * M r + deriv χ (r / τ) * τ⁻¹ * M1 r +
          (deriv χ (r / τ) * τ⁻¹ * M1 r + χ (r / τ) * M2 r)) =
        deriv χ (r / τ) * τ⁻¹ * M r + χ (r / τ) * M1 r + r * (deriv (deriv χ) (r / τ) * τ⁻¹ * τ⁻¹ * M r)
          + r * (deriv χ (r / τ) * τ⁻¹ * M1 r) + r * (deriv χ (r / τ) * τ⁻¹ * M1 r) + r * (χ (r / τ) * M2 r) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add c1 hXM1)) c2)) c3)) c3)) hXM2).trans ?_)
    exact le_of_eq (by ring)

theorem stt_nearK_radial {E : Env} {χ : ℝ → ℝ} {N : ℕ} (hε : 0 < E.ε N) :
    nearK E χ N = fun z : Pos => (χ (‖z‖ / scTau N) * (E.ε N ^ (-3 : ℝ) * stt_m E.ζ (‖z‖ / E.ε N))) • z := by
  funext z
  unfold nearK radialForce Env.K coreForce
  change χ (‖z‖ / scTau N) • (if z = 0 then 0 else _) = _
  split_ifs with hz
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  have hs := div_pos hn hε
  rw [smul_smul, smul_smul]
  congr 1
  rw [mul_assoc]
  congr 1
  change E.ε N ^ (-2 : ℝ) * coreProfile E.ζ (‖z‖ / E.ε N) * ‖z‖⁻¹ = _
  have h1 : ‖z‖⁻¹ = E.ε N ^ (-1 : ℝ) * (‖z‖ / E.ε N) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one, ← mul_inv, mul_div_cancel₀ _ hε.ne']
  have h3 : E.ε N ^ (-3 : ℝ) = E.ε N ^ (-2 : ℝ) * E.ε N ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hε]; norm_num
  have h4 : coreProfile E.ζ (‖z‖ / E.ε N) * (‖z‖ / E.ε N) ^ (-1 : ℝ) = stt_m E.ζ (‖z‖ / E.ε N) := by
    unfold coreProfile stt_m
    rw [add_mul, mul_assoc, mul_assoc, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 3 <;> ring
  rw [h1, h3, ← h4]
  ring

/-- `| |x|^{-σ} x - |y|^{-σ} y | ≤ 2 |y|^{-σ} |x-y|`. -/
theorem stt_power_secant {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (x y : Pos) (hy : y ≠ 0) :
    ‖‖x‖ ^ (-p) • x - ‖y‖ ^ (-p) • y‖ ≤ 2 * ‖y‖ ^ (-p) * ‖x - y‖ := by
  have hb : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hB : 0 ≤ ‖y‖ ^ (-p) := Real.rpow_nonneg hb.le _
  have he : ‖x‖ ^ (-p) • x - ‖y‖ ^ (-p) • y = ‖y‖ ^ (-p) • (x - y) + (‖x‖ ^ (-p) - ‖y‖ ^ (-p)) • x := by
    rw [smul_sub, sub_smul]; abel
  have h2 : |‖x‖ ^ (-p) - ‖y‖ ^ (-p)| * ‖x‖ ≤ ‖y‖ ^ (-p) * ‖x - y‖ := by
    rcases eq_or_ne x 0 with hx | hx
    · rw [hx, norm_zero, mul_zero]
      exact mul_nonneg hB (norm_nonneg _)
    have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set t := ‖x‖ / ‖y‖ with ht
    have ht0 : 0 < t := div_pos ha hb
    have hat : ‖x‖ = t * ‖y‖ := by rw [ht, div_mul_cancel₀ _ hb.ne']
    have h3 : |‖x‖ ^ (-p) - ‖y‖ ^ (-p)| * ‖x‖ = ‖y‖ ^ (-p) * ‖y‖ * (|t ^ (-p) - 1| * t) := by
      rw [show ‖x‖ ^ (-p) - ‖y‖ ^ (-p) = (t ^ (-p) - 1) * ‖y‖ ^ (-p) by
        rw [hat, Real.mul_rpow ht0.le hb.le]; ring, abs_mul, abs_of_nonneg hB, hat]
      ring
    have h4 : |t ^ (-p) - 1| * t ≤ |t - 1| := by
      have e : t ^ (-p) * t = t ^ (1 - p) := by
        conv_lhs => arg 2; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht0]; congr 1; ring
      rw [← abs_of_pos ht0, ← abs_mul, abs_of_pos ht0, sub_mul, one_mul, e]
      rcases le_total t 1 with h | h
      · have h5 : t ≤ t ^ (1 - p) := by
          conv_lhs => rw [← Real.rpow_one t]
          exact Real.rpow_le_rpow_of_exponent_ge ht0 h (by linarith)
        have h6 : t ^ (1 - p) ≤ 1 := Real.rpow_le_one ht0.le h (by linarith)
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · have h5 : t ^ (1 - p) ≤ t := by
          conv_rhs => rw [← Real.rpow_one t]
          exact Real.rpow_le_rpow_of_exponent_le h (by linarith)
        have h6 : 1 ≤ t ^ (1 - p) := Real.one_le_rpow h (by linarith)
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        linarith
    have h5 : ‖y‖ * |t - 1| ≤ ‖x - y‖ := by
      have : ‖y‖ * |t - 1| = |‖x‖ - ‖y‖| := by
        rw [show ‖x‖ - ‖y‖ = ‖y‖ * (t - 1) by rw [hat]; ring, abs_mul, abs_of_pos hb]
      rw [this]
      exact abs_norm_sub_norm_le x y
    rw [h3, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h4 hb.le).trans h5) hB
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hB, Real.norm_eq_abs]
  linarith

end ChaosF.Proofs
