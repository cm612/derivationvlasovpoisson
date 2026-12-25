module

public import ChaosF.Section3.Proofs.MxInt
public import ChaosF.Section3.Proofs.MxG1D
public import ChaosF.Section3.Proofs.RegBasic
public import ChaosF.Section3.Proofs.MxNum

/-! # Part F, Section 3: the permanent test, first half (FILE MxPermA1, prefix `mxa_`)

Pointwise lower bound of the `∂_x`-integrand (`mxa_pt`), the scales (`mxa_logbig`, `mxa_hh_le`,
`mxa_Lg`), the window (`mxa_pad`) and the speed bound (`mxa_speed`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The test vanishes for `2 pw < ‖x‖`, hence so does its `x`-derivative there. -/
lemma mxa_gs_fderiv_zero (vs W : ℝ) (M : ℕ) (hh A0 bb ε s2 : ℝ) (hW : 0 < W) (hA : 0 ≤ A0)
    (hb : 0 < bb) (hh0 : 0 < hh) (v x : Pos) (hx : 2 * mx_pw hh A0 bb W v < ‖x‖) :
    fderiv ℝ (fun x' => mx_gs vs W M hh A0 bb ε s2 x' v) x = 0 := by
  have hev : (fun x' => mx_gs vs W M hh A0 bb ε s2 x' v) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact mx_gs_zero vs W M hh A0 bb ε s2 hW hA hb hh0 y v (le_of_lt hy)
  rw [hev.fderiv_eq]
  simp

/-- The pointwise lower bound of the `∂_x`-integrand of `mx_b3` for one source, with the
velocity shift `e = X'_j - V_j` (the provision `C Lg |e| ≤ |v|` is assumed when `|x| ≤ 2 pw`). -/
def mxa_PtStmt (c₁ C : ℝ) : Prop :=
  ∀ (M : ℕ) (vs W hh A0 bb ε s2 : ℝ) (xr vr e : Pos),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    (‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr → C * (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖ ≤ ‖vr‖) →
    c₁ * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
        (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0))
      - C * (1 + Real.log (1 + 8 * hh / ε)) *
        (s2 * mx_Gam vs W M vr / mx_pw hh A0 bb W vr *
          (if mx_pw hh A0 bb W vr ≤ ‖xr‖ ∧ ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0))
      ≤ fderiv ℝ (fun x' => mx_gs vs W M hh A0 bb ε s2 x' vr) xr (vr - e)

/-- The pointwise bound, from `mx_gs_a3` (with the constant replaced by its nonnegative part). -/
lemma mxa_pt : ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ mxa_PtStmt c₁ C := by
  obtain ⟨c₁, C₀, hc, hG⟩ := mx_gs_a3
  refine ⟨c₁, max C₀ 0, hc, le_max_right _ _, ?_⟩
  intro M vs W hh A0 bb ε s2 xr vr e hW hW1 hvs hA0 hb hh0 hε hs2 hprov
  have hK0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have : 0 ≤ Real.log (1 + 8 * hh / ε) := Real.log_nonneg (by
      have : 0 ≤ 8 * hh / ε := by positivity
      linarith)
    linarith
  have hpw0 : 0 < mx_pw hh A0 bb W vr := mx_pw_pos hh A0 bb W hh0 hA0 hb hW vr
  have hGam0 : 0 ≤ mx_Gam vs W M vr := by
    unfold mx_Gam
    apply inv_nonneg.mpr
    apply pow_nonneg
    have : 0 ≤ vs ^ 2 * (W ^ 2 + ‖vr‖ ^ 2) := by positivity
    linarith
  have ha0 : 0 ≤ ‖vr‖ ^ 2 * mx_c W vr := by unfold mx_c; positivity
  have ha1 : ‖vr‖ ^ 2 * mx_c W vr ≤ 1 := by
    have hpos : 0 < W ^ 2 + ‖vr‖ ^ 2 := by positivity
    unfold mx_c
    rw [mul_inv_le_iff₀ hpos]; nlinarith
  by_cases hx : ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr
  · have hC : (max C₀ 0) * (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖ ≥
        C₀ * (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg e)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hK0
    have hg := hG M vs W hh A0 bb ε s2 xr vr e hW hW1 hvs hA0 hb hh0 hε hs2 (hC.trans (hprov hx))
    obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr /
        mx_pw hh A0 bb W vr * (if mx_pw hh A0 bb W vr ≤ ‖xr‖ ∧ ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) :=
      ⟨_, rfl⟩
    obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = ‖vr‖ ^ 2 * mx_c W vr := ⟨_, rfl⟩
    rw [← hadef] at ha0 ha1
    have hZ0 : 0 ≤ Z := by
      rw [hZdef]
      apply mul_nonneg hK0
      apply mul_nonneg (div_nonneg (mul_nonneg (by positivity) hGam0) hpw0.le)
      split_ifs <;> norm_num
    have hCa : C₀ * a ≤ max C₀ 0 := by
      rcases le_total 0 C₀ with h | h
      · nlinarith [le_max_left C₀ 0]
      · nlinarith [le_max_right C₀ 0]
    have hmul : C₀ * a * Z ≤ max C₀ 0 * Z := mul_le_mul_of_nonneg_right hCa hZ0
    have e1 : c₁ * (s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr / (ε + ‖xr‖) *
        (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0)) = c₁ * s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 *
        mx_c W vr * (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) / (ε + ‖xr‖) := by ring
    have e2 : C₀ * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr * ‖vr‖ ^ 2 * mx_c W vr /
        mx_pw hh A0 bb W vr * (if mx_pw hh A0 bb W vr ≤ ‖xr‖ ∧ ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)
        = C₀ * a * Z := by rw [hadef, hZdef]; ring
    have e3 : max C₀ 0 * (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr / mx_pw hh A0 bb W vr *
        (if mx_pw hh A0 bb W vr ≤ ‖xr‖ ∧ ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)) = max C₀ 0 * Z := by
      rw [hZdef]; ring
    rw [e1, e3]
    linarith [hg, e2, hmul]
  · have hI1 : (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then (1 : ℝ) else 0) = 0 :=
      if_neg (fun h => by linarith [not_le.mp hx])
    have hI2 : (if mx_pw hh A0 bb W vr ≤ ‖xr‖ ∧ ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then (1 : ℝ) else 0) = 0 :=
      if_neg (fun h => hx h.2)
    have hd := mxa_gs_fderiv_zero vs W M hh A0 bb ε s2 hW hA0 hb hh0 vr xr (not_le.mp hx)
    rw [hd, hI1, hI2]
    simp

/-- `logScale N ≥ 1` for `N ≥ 2`. -/
lemma mxa_L1 (N : ℕ) (hN : 2 ≤ N) : 1 ≤ logScale N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : logScale N = Real.log (2 * N) := rfl
  rw [hL]
  have he : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have h4 : 1 ≤ Real.log (4 : ℝ) := (Real.le_log_iff_exp_le (by norm_num)).mpr he
  exact h4.trans (Real.log_le_log (by norm_num) (by linarith))

/-- `logScale` eventually exceeds any constant. -/
lemma mxa_logbig (A : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → A ≤ logScale N := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp A)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNe : Real.exp A < N := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := lt_trans (Real.exp_pos A) hNe
  have hlog : A ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).mpr hNe.le
  have hL : logScale N = Real.log (2 * N) := rfl
  rw [hL]
  exact hlog.trans (Real.log_le_log hNpos (by linarith))

/-- The mean-field strength `hh` is at most one for large `N`. -/
lemma mxa_hh_le : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ κ : Cls, mx_hh N κ ≤ 1 := by
  refine ⟨0, fun N _ hN2 κ => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  cases κ <;> simp only [mx_hh, sc] <;>
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1 <;> norm_num [eh0, eP, eta, cStar, aStar]

/-- The `L`-power in `logScale` absorbs constants (for large `N`). -/
lemma mxa_Lg : ∃ C : ℝ, ∃ p : ℕ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ hh ε : ℝ, 0 < hh → hh ≤ 1 →
    (N : ℝ) ^ (-3 : ℝ) ≤ ε → 0 < ε →
    1 + Real.log (1 + 8 * hh / ε) ≤ C * logScale N ^ p := by
  refine ⟨8, 1, by norm_num, fun N hN2 hh ε hh0 hh1 hε hε0 => ?_⟩
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNp : (0 : ℝ) < N := by linarith
  have hpow : (N : ℝ) ^ (-3 : ℝ) = ((N : ℝ) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNp.le, Real.rpow_natCast]
  rw [hpow] at hε
  have hN3 : 0 < (N : ℝ) ^ 3 := by positivity
  have hεN : 1 ≤ ε * (N : ℝ) ^ 3 := by
    have h1 : (N : ℝ) ^ 3 * ((N : ℝ) ^ 3)⁻¹ = 1 := mul_inv_cancel₀ hN3.ne'
    nlinarith
  have h8 : 8 * hh / ε ≤ 8 * (N : ℝ) ^ 3 := by
    rw [div_le_iff₀ hε0]; nlinarith
  have hN4 : (2 : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hN 4
  have h7 : 1 + 8 * hh / ε ≤ (N : ℝ) ^ 7 := by
    have e7 : (N : ℝ) ^ 7 = (N : ℝ) ^ 4 * (N : ℝ) ^ 3 := by ring
    have hN31 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    rw [e7]; norm_num at hN4; nlinarith [mul_le_mul_of_nonneg_right hN4 hN3.le]
  have hL1 : 1 ≤ logScale N := by
    have hL : logScale N = Real.log (2 * N) := rfl
    rw [hL]
    have he : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have h4 : 1 ≤ Real.log (4 : ℝ) := (Real.le_log_iff_exp_le (by norm_num)).mpr he
    exact h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlogN : Real.log (N : ℝ) ≤ logScale N := by
    have hL : logScale N = Real.log (2 * N) := rfl
    rw [hL]; exact Real.log_le_log hNp (by linarith)
  have hlog1 : Real.log (1 + 8 * hh / ε) ≤ Real.log ((N : ℝ) ^ 7) :=
    Real.log_le_log (by positivity) h7
  rw [Real.log_pow] at hlog1
  rw [pow_one]
  push_cast at hlog1
  nlinarith

/-- `‖P‖` of the reference position is bounded by the reference velocities. -/
lemma mxa_pad (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ x : mx_Par N,
      mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x → x.D.tf < pad ∧ x.t ≤ x.D.tf := by
  by_cases h : 0 < pad
  · obtain ⟨N₀, hN₀⟩ := mk_pad pad h
    refine ⟨N₀, fun f N hN hN2 x hx => ?_⟩
    have hpad2 := hN₀ N hN hN2
    exact ⟨lt_of_le_of_lt hx.ready.physical.range.2 hpad2, hx.pref.1.2.2.1⟩
  · exact ⟨0, fun f N _ _ x hx => absurd hx.ready.data.pad_pos h⟩

/-- Velocity bound of the reference path from `vel` at time `0` and `acc_ref`. -/
lemma mxa_speed (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ x : mx_Par N,
      mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      ∀ j ∈ x.J, ∀ u ∈ Icc 0 x.t, ‖(x.D.bar u j).2‖ ≤ (N : ℝ) ^ 4 / 2 := by
  obtain ⟨Np, hNp⟩ := mxa_pad ζ T pad Cf cf m₀ m₁ K CR CE C₀
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (2 * |CE| + 4)
  refine ⟨max Np M₁, fun f N hN hN2 x hx j hj u hu => ?_⟩
  have hN' := (le_max_left _ _).trans hN
  have hNM := (le_max_right _ _).trans hN
  have hpad := (hNp f N hN' hN2 x hx).1
  have htf := (hNp f N hN' hN2 x hx).2
  have hD := hx.ready.physical
  have hNr : (2 * |CE| + 4 : ℝ) ≤ N := by
    have : (M₁ : ℝ) ≤ N := by exact_mod_cast hNM
    linarith
  have hNp0 : (0 : ℝ) < N := by linarith [abs_nonneg CE]
  have hN1 : (1 : ℝ) ≤ N := by linarith [abs_nonneg CE]
  have hbar0 : x.D.bar 0 j = x.D.γ 0 j := rg_bar_zero x.D hD hpad j
  -- the reference velocity is `CE`-Lipschitz on `[0, t]`
  have hVd : ‖(x.D.bar u j).2 - (x.D.bar 0 j).2‖ ≤ CE * u := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => (x.D.bar r j).2)
      (f' := fun r => E f (x.D.t₀ + r) (x.D.bar r j).1) (a := 0) (b := u) (C := CE)
      (fun r hr => (mx_bar_snd_hasDeriv x.D hD hpad j ⟨hr.1, hr.2.trans (hu.2.trans htf)⟩).hasDerivWithinAt)
      (fun r hr => hx.acc_ref j r ⟨hr.1, hr.2.le.trans hu.2⟩) u ⟨hu.1, le_rfl⟩
    simpa using h
  -- the initial velocity is bounded by `N^3` (the box bound at time `0`)
  have hγ0 : ‖(x.D.γ 0 j).2‖ ≤ (N : ℝ) ^ 3 := by
    have h := hx.data.box j 0 ⟨le_rfl, hx.tpos.le⟩
    rw [Real.rpow_natCast] at h
    exact (norm_snd_le _).trans h
  have hH1 : sc eH N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eH, eta])
  have hu2 : u ≤ 2 := by
    have h1 := hD.range.2
    have h2 : x.D.tf ≤ 2 * sc eH N := h1
    linarith [hu.2, htf]
  have hut : CE * u ≤ 2 * |CE| := by
    nlinarith [le_abs_self CE, abs_nonneg CE, hu.1]
  have hN4' : (4 : ℝ) ≤ N := by linarith [abs_nonneg CE]
  have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    have e : (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) ^ 2 := by ring
    have := mul_le_mul_of_nonneg_left h2 hNp0.le
    rw [e]; linarith
  have hpow4 : 2 * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 / 2 := by
    have e : (N : ℝ) ^ 4 = (N : ℝ) * (N : ℝ) ^ 3 := by ring
    rw [e]; nlinarith [pow_pos hNp0 3]
  have hlast : (N : ℝ) ^ 3 + 2 * |CE| ≤ (N : ℝ) ^ 4 / 2 := by
    linarith [abs_nonneg CE]
  have hdist : ‖(x.D.bar u j).2‖ ≤ ‖(x.D.bar u j).2 - (x.D.bar 0 j).2‖ + ‖(x.D.bar 0 j).2‖ := by
    have := norm_add_le ((x.D.bar u j).2 - (x.D.bar 0 j).2) (x.D.bar 0 j).2
    simpa using this
  rw [hbar0] at hVd hdist
  linarith

end ChaosF.Proofs
