module

public import ChaosF.Section4.Proofs.SttDefs
public import ChaosF.Section4.Proofs.MissPath
public import ChaosF.Section6.Proofs.RestoreRadialDeriv
public import ChaosF.Section6.Proofs.RestoreCoreRegular
public import ChaosF.Section4.Proofs.PairRadial

/-! # `signed_to_triple`, P2a: the pointwise Taylor bound of the kernel `K^R` (`stt_Taylor`) -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Filter ChaosF.S4
open scoped Topology ContDiff RealInnerProductSpace

/-! ## The radial coefficient `m(s) = g(s)/s` -/

noncomputable def stt_m (ζ : ℝ → ℝ) (s : ℝ) : ℝ := ζ s * s ^ (-sigmaStar) + (1 - ζ s) * s ^ (-3 : ℝ)
noncomputable def stt_m1 (ζ : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv ζ s * (s ^ (-sigmaStar) - s ^ (-3 : ℝ)) + ζ s * (-sigmaStar * s ^ (-sigmaStar - 1)) + (1 - ζ s) * (-3 * s ^ (-4 : ℝ))
noncomputable def stt_m2 (ζ : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (deriv ζ) s * (s ^ (-sigmaStar) - s ^ (-3 : ℝ)) + 2 * deriv ζ s * (-sigmaStar * s ^ (-sigmaStar - 1) + 3 * s ^ (-4 : ℝ))
    + ζ s * (sigmaStar * (sigmaStar + 1) * s ^ (-sigmaStar - 2)) + (1 - ζ s) * (12 * s ^ (-5 : ℝ))
/-- The weight of the derivatives. -/
noncomputable def stt_w (s : ℝ) : ℝ := if s ≤ 1 then s ^ (-sigmaStar - 1) else s ^ (-4 : ℝ)

theorem stt_sigma : 0 < sigmaStar ∧ sigmaStar < 1 / 2 := by norm_num [sigmaStar, eta]

theorem stt_w_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stt_w s := by
  unfold stt_w; split_ifs <;> exact Real.rpow_nonneg hs _

theorem stt_zeta_diff {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ ∞ ζ s :=
  hζ.smooth.contDiffAt (Ici_mem_nhds hs)

theorem stt_m_deriv {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (stt_m ζ) (stt_m1 ζ s) s ∧ HasDerivAt (stt_m1 ζ) (stt_m2 ζ s) s := by
  have hz : HasDerivAt ζ (deriv ζ s) s := ((stt_zeta_diff hζ hs).differentiableAt (by simp)).hasDerivAt
  have hz' : HasDerivAt (deriv ζ) (deriv (deriv ζ) s) s := by
    have h : ContDiffAt ℝ 1 (deriv ζ) s :=
      (stt_zeta_diff hζ hs).derivWithin (m := 1) (by exact WithTop.coe_le_coe.2 le_top)
        |> fun h => by simpa only [derivWithin_univ] using h
    exact (h.differentiableAt (by simp)).hasDerivAt
  have hp (e : ℝ) : HasDerivAt (fun t => t ^ e) (e * s ^ (e - 1)) s := Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have h1 := hp (-sigmaStar)
  have h3 : HasDerivAt (fun t => t ^ (-3 : ℝ)) (-3 * s ^ (-4 : ℝ)) s := by
    have := hp (-3); norm_num only at this ⊢; exact this
  have h4 : HasDerivAt (fun t => t ^ (-4 : ℝ)) (-4 * s ^ (-5 : ℝ)) s := by
    have := hp (-4); norm_num only at this ⊢; exact this
  have h5 : HasDerivAt (fun t => t ^ (-sigmaStar - 1)) ((-sigmaStar - 1) * s ^ (-sigmaStar - 2)) s := by
    have := hp (-sigmaStar - 1)
    rwa [show -sigmaStar - 1 - 1 = -sigmaStar - 2 by ring] at this
  have hone : HasDerivAt (fun t => 1 - ζ t) (-deriv ζ s) s := hz.const_sub 1
  constructor
  · refine ((hz.mul h1).add (hone.mul h3)).congr_deriv ?_
    unfold stt_m1; ring
  · refine (((hz'.mul (h1.sub h3)).add (hz.mul (h5.const_mul (-sigmaStar)))).add (hone.mul (h4.const_mul (-3)))).congr_deriv ?_
    unfold stt_m2
    simp only [Pi.sub_apply]
    ring

theorem stt_zeta_bounds {ζ : ℝ → ℝ} {Cf : ℝ} (hC : CutoffBound Cf ζ) {s : ℝ} (hs : 0 < s) :
    |deriv ζ s| ≤ |Cf| ∧ |deriv (deriv ζ) s| ≤ |Cf| := by
  have hev : ∀ j : ℕ, iteratedDerivWithin j ζ (Ici 0) s = iteratedDeriv j ζ s := by
    intro j
    have h : (Ici (0:ℝ)) =ᶠ[𝓝 s] univ := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact iff_of_true (le_of_lt ht) trivial
    rw [← iteratedDerivWithin_univ]
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_congr_set h]
  have h1 := hC 1 (by norm_num) s hs.le
  have h2 := hC 2 (by norm_num) s hs.le
  rw [hev, iteratedDeriv_one, Real.norm_eq_abs] at h1
  rw [hev, iteratedDeriv_succ, iteratedDeriv_one, Real.norm_eq_abs] at h2
  exact ⟨h1.trans (le_abs_self _), h2.trans (le_abs_self _)⟩

theorem stt_m_bounds {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {Cf : ℝ} (hC : CutoffBound Cf ζ) {s : ℝ} (hs : 0 < s) :
    |stt_m1 ζ s| ≤ 100 * (1 + |Cf|) * stt_w s ∧ |s * stt_m2 ζ s| ≤ 100 * (1 + |Cf|) * stt_w s := by
  obtain ⟨hσ0, hσ⟩ := stt_sigma
  have hCf := abs_nonneg Cf
  have hflat (c : ℝ) (U : Set ℝ) (hU : IsOpen U) (hsU : s ∈ U) (h : ∀ t ∈ U, ζ t = c) :
      deriv ζ s = 0 ∧ deriv (deriv ζ) s = 0 := by
    have h1 : ∀ t ∈ U, deriv ζ t = 0 := by
      intro t ht
      have he : ζ =ᶠ[𝓝 t] fun _ => c := Filter.eventually_of_mem (hU.mem_nhds ht) h
      rw [he.deriv_eq, deriv_const]
    refine ⟨h1 s hsU, ?_⟩
    have he : deriv ζ =ᶠ[𝓝 s] fun _ => (0:ℝ) := Filter.eventually_of_mem (hU.mem_nhds hsU) h1
    rw [he.deriv_eq, deriv_const]
  have hpow (e : ℝ) : s * s ^ (e - 1) = s ^ e := by
    have h := Real.rpow_add hs 1 (e - 1)
    rw [Real.rpow_one, show (1:ℝ) + (e - 1) = e by ring] at h
    exact h.symm
  have e2 : s * s ^ (-sigmaStar - 2) = s ^ (-sigmaStar - 1) := by
    rw [show -sigmaStar - 2 = (-sigmaStar - 1) - 1 by ring]; exact hpow _
  have e5 : s * s ^ (-5 : ℝ) = s ^ (-4 : ℝ) := by
    rw [show (-5 : ℝ) = (-4) - 1 by norm_num]; exact hpow _
  by_cases h34 : s < 3 / 4
  · have hz : ζ s = 1 := hζ.one_of_le s hs.le h34.le
    obtain ⟨d1, d2⟩ := hflat 1 (Ioo 0 (3/4)) isOpen_Ioo ⟨hs, h34⟩ (fun t ht => hζ.one_of_le t ht.1.le ht.2.le)
    have hw : stt_w s = s ^ (-sigmaStar - 1) := if_pos (by linarith)
    have h0 : 0 ≤ s ^ (-sigmaStar - 1) := Real.rpow_nonneg hs.le _
    have m1 : stt_m1 ζ s = -(sigmaStar * s ^ (-sigmaStar - 1)) := by
      unfold stt_m1; rw [hz, d1]; ring
    have m2 : s * stt_m2 ζ s = sigmaStar * (sigmaStar + 1) * s ^ (-sigmaStar - 1) := by
      rw [← e2]; unfold stt_m2; rw [hz, d1, d2]; ring
    rw [m1, m2, hw, abs_neg, abs_of_nonneg (mul_nonneg hσ0.le h0), abs_of_nonneg (mul_nonneg (by positivity) h0)]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) h0, mul_le_mul_of_nonneg_right (by nlinarith) h0⟩
  by_cases h1 : 1 < s
  · have hz : ζ s = 0 := hζ.zero_of_ge s h1.le
    obtain ⟨d1, d2⟩ := hflat 0 (Ioi 1) isOpen_Ioi h1 (fun t ht => hζ.zero_of_ge t (le_of_lt ht))
    have hw : stt_w s = s ^ (-4 : ℝ) := if_neg (by linarith)
    have h0 : 0 ≤ s ^ (-4 : ℝ) := Real.rpow_nonneg hs.le _
    have m1 : stt_m1 ζ s = -(3 * s ^ (-4 : ℝ)) := by
      unfold stt_m1; rw [hz, d1]; ring
    have m2 : s * stt_m2 ζ s = 12 * s ^ (-4 : ℝ) := by
      rw [← e5]; unfold stt_m2; rw [hz, d1, d2]; ring
    rw [m1, m2, hw, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) h0), abs_of_nonneg (mul_nonneg (by norm_num) h0)]
    exact ⟨mul_le_mul_of_nonneg_right (by nlinarith only [hCf]) h0, mul_le_mul_of_nonneg_right (by nlinarith only [hCf]) h0⟩
  have hlo : 3 / 4 ≤ s := le_of_not_gt h34
  have hhi : s ≤ 1 := le_of_not_gt h1
  have hw : 1 ≤ stt_w s := by
    rw [show stt_w s = s ^ (-sigmaStar - 1) from if_pos hhi]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hhi (by linarith)
  have hb (e : ℝ) (he : -5 ≤ e) (he0 : e ≤ 0) : |s ^ e| ≤ 5 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hs.le _)]
    have h1 : s ^ e ≤ (3/4 : ℝ) ^ e := Real.rpow_le_rpow_of_nonpos (by norm_num) hlo he0
    have h2 : (3/4 : ℝ) ^ e ≤ (3/4 : ℝ) ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he
    have h3 : (3/4 : ℝ) ^ (-5 : ℝ) ≤ 5 := by
      rw [Real.rpow_neg (by norm_num), show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact h1.trans (h2.trans h3)
  have hz := hζ.mem_Icc s hs.le
  have hz1 : |ζ s| ≤ 1 := abs_le.2 ⟨by linarith [hz.1], hz.2⟩
  have hz2 : |1 - ζ s| ≤ 1 := abs_le.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩
  obtain ⟨d1, d2⟩ := stt_zeta_bounds hC hs
  have p0 := hb (-sigmaStar) (by linarith) (by linarith)
  have p1 := hb (-sigmaStar - 1) (by linarith) (by linarith)
  have p2 := hb (-sigmaStar - 2) (by linarith) (by linarith)
  have p3 := hb (-3) (by norm_num) (by norm_num)
  have p4 := hb (-4) (by norm_num) (by norm_num)
  have p5 := hb (-5) (by norm_num) (by norm_num)
  have hmul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hsub : |s ^ (-sigmaStar) - s ^ (-3 : ℝ)| ≤ 10 := (abs_sub _ _).trans (by linarith)
  have hσa : |sigmaStar| ≤ 1 := by rw [abs_of_pos hσ0]; linarith
  have hσn : |-sigmaStar| ≤ 1 := by rwa [abs_neg]
  have t1 : |-sigmaStar * s ^ (-sigmaStar - 1)| ≤ 5 := (hmul hσn p1).trans (by norm_num)
  have m1 : |stt_m1 ζ s| ≤ 100 * (1 + |Cf|) := by
    unfold stt_m1
    have a1 := hmul d1 hsub
    have a2 := hmul hz1 t1
    have a3 := hmul hz2 (hmul (show |(-3:ℝ)| ≤ 3 by norm_num) p4)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3).trans ?_)
    linarith
  have m2 : |stt_m2 ζ s| ≤ 100 * (1 + |Cf|) := by
    unfold stt_m2
    have a1 := hmul d2 hsub
    have t2 : |-sigmaStar * s ^ (-sigmaStar - 1) + 3 * s ^ (-4 : ℝ)| ≤ 20 := by
      refine (abs_add_le _ _).trans ?_
      have := hmul (show |(3:ℝ)| ≤ 3 by norm_num) p4
      linarith
    have a2 := hmul (hmul (show |(2:ℝ)| ≤ 2 by norm_num) d1) t2
    have hσσ : |sigmaStar * (sigmaStar + 1)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have a3 := hmul hz1 (hmul hσσ p2)
    have a4 := hmul hz2 (hmul (show |(12:ℝ)| ≤ 12 by norm_num) p5)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add a1 a2)) a3)) a4).trans ?_)
    linarith
  have h100 : 0 ≤ 100 * (1 + |Cf|) := by positivity
  refine ⟨m1.trans (le_mul_of_one_le_right h100 hw), ?_⟩
  have : |s * stt_m2 ζ s| ≤ 100 * (1 + |Cf|) := by
    rw [abs_mul, abs_of_pos hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hhi).trans m2
  exact this.trans (le_mul_of_one_le_right h100 hw)

/-! ## The Taylor remainder of a radial field -/

/-- If `φ'` and `(r φ')'` are at most `A` on `[a/2, 3a/2]`, the field `φ(|x|) x` has a second order remainder `6 A |x-y|²` at `|y| = a`. -/
theorem stt_radial_taylor (φ φ' φ'' : ℝ → ℝ) (x y : Pos) (hy : y ≠ 0) (hxy : ‖x - y‖ ≤ ‖y‖ / 2) (A : ℝ)
    (h1 : ∀ r ∈ Icc (‖y‖ / 2) (3 * ‖y‖ / 2), HasDerivAt φ (φ' r) r) (h2 : ∀ r ∈ Icc (‖y‖ / 2) (3 * ‖y‖ / 2), HasDerivAt φ' (φ'' r) r)
    (b1 : ∀ r ∈ Icc (‖y‖ / 2) (3 * ‖y‖ / 2), |φ' r| ≤ A) (b2 : ∀ r ∈ Icc (‖y‖ / 2) (3 * ‖y‖ / 2), |φ' r + r * φ'' r| ≤ A) :
    DifferentiableAt ℝ (fun z : Pos => φ ‖z‖ • z) y ∧
      ‖φ ‖x‖ • x - φ ‖y‖ • y - fderiv ℝ (fun z : Pos => φ ‖z‖ • z) y (x - y)‖ ≤ 6 * A * ‖x - y‖ ^ 2 := by
  have ha : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hamem : ‖y‖ ∈ Icc (‖y‖ / 2) (3 * ‖y‖ / 2) := ⟨by linarith, by linarith⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (b1 _ hamem)
  let B := Metric.closedBall y ‖x - y‖
  have hB (z : Pos) (hz : z ∈ B) : ‖z - y‖ ≤ ‖x - y‖ ∧ ‖z‖ ∈ Icc (‖y‖ / 2) (3 * ‖y‖ / 2) := by
    have h : ‖z - y‖ ≤ ‖x - y‖ := by simpa [B, dist_eq_norm] using hz
    have h3 := abs_norm_sub_norm_le z y
    rw [abs_le] at h3
    exact ⟨h, by linarith [h3.1], by linarith [h3.2]⟩
  have hz0 (z : Pos) (hz : z ∈ B) : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) (hB z hz).2.1
  let D : Pos → (Pos →L[ℝ] Pos) := fun z => φ ‖z‖ • ContinuousLinearMap.id ℝ Pos + ((φ' ‖z‖ / ‖z‖) • innerSL ℝ z).smulRight z
  have hD (z : Pos) (hz : z ∈ B) : HasFDerivAt (fun z : Pos => φ ‖z‖ • z) (D z) z := by
    have hn : HasFDerivAt (fun w : Pos => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
      have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).sqrt (pow_ne_zero 2 (hz0 z hz).ne')
      have he : (fun w : Pos => Real.sqrt (‖w‖ ^ 2)) = fun w => ‖w‖ := by
        funext w; exact Real.sqrt_sq (norm_nonneg _)
      rw [he, Real.sqrt_sq (norm_nonneg _)] at h
      refine h.congr_fderiv ?_
      ext v
      simp
      field_simp [(hz0 z hz).ne']
    have h := ((h1 _ (hB z hz).2).comp_hasFDerivAt z hn).smul (hasFDerivAt_id z)
    refine h.congr_fderiv ?_
    unfold D
    ext1 v
    simp [div_eq_mul_inv, mul_assoc, smul_smul]
  have hyB : y ∈ B := Metric.mem_closedBall_self (norm_nonneg _)
  have hxB : x ∈ B := by simp [B, dist_eq_norm]
  have hlip (f f' : ℝ → ℝ) (hf : ∀ r ∈ Icc (‖y‖ / 2) (3 * ‖y‖ / 2), HasDerivAt f (f' r) r)
      (hb : ∀ r ∈ Icc (‖y‖ / 2) (3 * ‖y‖ / 2), |f' r| ≤ A) (z : Pos) (hz : z ∈ B) : |f ‖z‖ - f ‖y‖| ≤ A * ‖z - y‖ := by
    have h := (convex_Icc (‖y‖ / 2) (3 * ‖y‖ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hf r hr).hasDerivWithinAt) (fun r hr => by rw [Real.norm_eq_abs]; exact hb r hr) hamem (hB z hz).2
    simp only [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z y) hA)
  have hDD (z : Pos) (hz : z ∈ B) : ‖D z - D y‖ ≤ 6 * A * ‖x - y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg _)) fun v => ?_
    set u := ‖z‖⁻¹ • z with hu
    set u₀ := ‖y‖⁻¹ • y with hu0
    have hun : ‖u‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp (hz0 z hz))
    have hu0n : ‖u₀‖ = 1 := norm_smul_inv_norm hy
    have hrank (w : Pos) (hw : 0 < ‖w‖) : ((φ' ‖w‖ / ‖w‖) • innerSL ℝ w).smulRight w v =
        (‖w‖ * φ' ‖w‖) • (⟪‖w‖⁻¹ • w, v⟫ • (‖w‖⁻¹ • w)) := by
      rw [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, innerSL_apply_apply, real_inner_smul_left,
        smul_eq_mul, smul_smul, smul_smul]
      congr 1
      field_simp [hw.ne']
    have huu : ‖u - u₀‖ ≤ 2 * ‖z - y‖ / ‖y‖ := by
      have he : u - u₀ = ‖y‖⁻¹ • ((z - y) + (‖y‖ - ‖z‖) • u) := by
        have h : (‖y‖ - ‖z‖) • u = ‖y‖ • u - z := by
          rw [sub_smul, hu, smul_smul ‖z‖, mul_inv_cancel₀ (hz0 z hz).ne', one_smul]
        rw [h, show z - y + (‖y‖ • u - z) = ‖y‖ • u - y by abel, smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ ha.le
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hun, mul_one, Real.norm_eq_abs, abs_sub_comm, two_mul]
      exact add_le_add le_rfl (abs_norm_sub_norm_le z y)
    have hproj : ‖⟪u, v⟫ • u - ⟪u₀, v⟫ • u₀‖ ≤ 2 * ‖u - u₀‖ * ‖v‖ := by
      rw [show ⟪u, v⟫ • u - ⟪u₀, v⟫ • u₀ = ⟪u - u₀, v⟫ • u + ⟪u₀, v⟫ • (u - u₀) by
        rw [inner_sub_left, sub_smul, smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul ⟪u - u₀, v⟫ u, norm_smul ⟪u₀, v⟫ (u - u₀), hun, mul_one]
      have e1 := norm_inner_le_norm (𝕜 := ℝ) (u - u₀) v
      have e2 := norm_inner_le_norm (𝕜 := ℝ) u₀ v
      rw [hu0n, one_mul] at e2
      exact (add_le_add e1 (mul_le_mul_of_nonneg_right e2 (norm_nonneg _))).trans_eq (by ring)
    have hΦ := hlip (fun r => r * φ' r) (fun r => φ' r + r * φ'' r)
      (fun r hr => by
        have h := (hasDerivAt_id r).mul (h2 r hr)
        simpa only [one_mul, id_eq, Pi.mul_def] using h) b2 z hz
    have hφ := hlip φ φ' h1 b1 z hz
    have hΦy : |‖y‖ * φ' ‖y‖| ≤ ‖y‖ * A := by
      rw [abs_mul, abs_norm]; exact mul_le_mul_of_nonneg_left (b1 _ hamem) ha.le
    have hsplit : (D z - D y) v = (φ ‖z‖ - φ ‖y‖) • v + ((‖z‖ * φ' ‖z‖ - ‖y‖ * φ' ‖y‖) • (⟪u, v⟫ • u)
        + (‖y‖ * φ' ‖y‖) • (⟪u, v⟫ • u - ⟪u₀, v⟫ • u₀)) := by
      change (φ ‖z‖ • v + ((φ' ‖z‖ / ‖z‖) • innerSL ℝ z).smulRight z v)
        - (φ ‖y‖ • v + ((φ' ‖y‖ / ‖y‖) • innerSL ℝ y).smulRight y v) = _
      rw [hrank z (hz0 z hz), hrank y ha, ← hu, ← hu0, sub_smul (φ ‖z‖), sub_smul (‖z‖ * φ' ‖z‖), smul_sub (‖y‖ * φ' ‖y‖)]
      abel
    have hzy := (hB z hz).1
    have hv := norm_nonneg v
    have n1 : ‖(φ ‖z‖ - φ ‖y‖) • v‖ ≤ A * ‖x - y‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hφ.trans (mul_le_mul_of_nonneg_left hzy hA)) hv
    have n2 : ‖(‖z‖ * φ' ‖z‖ - ‖y‖ * φ' ‖y‖) • (⟪u, v⟫ • u)‖ ≤ A * ‖x - y‖ * ‖v‖ := by
      rw [norm_smul (‖z‖ * φ' ‖z‖ - ‖y‖ * φ' ‖y‖) (⟪u, v⟫ • u), Real.norm_eq_abs, norm_smul ⟪u, v⟫ u, hun, mul_one]
      have e1 := norm_inner_le_norm (𝕜 := ℝ) u v
      rw [hun, one_mul] at e1
      exact mul_le_mul (hΦ.trans (mul_le_mul_of_nonneg_left hzy hA)) e1 (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))
    have n3 : ‖(‖y‖ * φ' ‖y‖) • (⟪u, v⟫ • u - ⟪u₀, v⟫ • u₀)‖ ≤ 4 * A * ‖x - y‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have e1 := hproj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (huu.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzy (by norm_num : (0:ℝ) ≤ 2)) ha.le))
        (by norm_num : (0:ℝ) ≤ 2)) hv)
      refine (mul_le_mul hΦy e1 (norm_nonneg _) (mul_nonneg ha.le hA)).trans_eq ?_
      field_simp
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add n1 ((norm_add_le _ _).trans (add_le_add n2 n3))).trans_eq (by ring))
  refine ⟨(hD y hyB).differentiableAt, ?_⟩
  rw [(hD y hyB).fderiv]
  have h := (convex_closedBall y ‖x - y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' (C := 6 * A * ‖x - y‖)
    (fun z hz => (hD z hz).hasFDerivWithinAt) (fun z hz => hDD z hz) hyB hxB
  exact h.trans_eq (by ring)

end ChaosF.Proofs
