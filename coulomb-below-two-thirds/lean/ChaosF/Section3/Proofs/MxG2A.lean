module

public import ChaosF.Section3.Proofs.MxG1EA

/-! # Part F, Section 3: the additional test, part A (FILE MxG2A, prefix `mx_`)

Cutoff `χ(v) = h(‖v‖²/W²)`, the velocity field `E2 = χΓ(J_{Wr} − J_W) = F2 • v`, and the
test function `ge` with its bounds k0, k1, k2, b0, b1, smoothness and support. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The velocity cutoff `χ(v) = h(‖v‖²/W²)`: one on `‖v‖ ≤ W`, zero on `‖v‖ ≥ 2W`. -/
noncomputable def mx_chi (W : ℝ) (v : Pos) : ℝ := mx_h (‖v‖ ^ 2 / W ^ 2)

/-- `F2 = χ Γ (c_{Wr} − c_W)`. -/
noncomputable def mx_Fe (vs W Wr : ℝ) (M : ℕ) (v : Pos) : ℝ :=
  mx_chi W v * mx_Gam vs W M v * (mx_c Wr v - mx_c W v)

/-- `E2 = χΓ (J_{Wr} − J_W)`. -/
noncomputable def mx_E2 (vs W Wr : ℝ) (M : ℕ) (v : Pos) : Pos :=
  (mx_chi W v * mx_Gam vs W M v) • (mx_J Wr v - mx_J W v)

/-- The additional test function. -/
noncomputable def mx_ge (vs W Wr : ℝ) (M : ℕ) (hh A0 bb ε s2 : ℝ) (x v : Pos) : ℝ :=
  s2 * mx_om hh A0 bb W x v *
    (inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
      2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v)))

lemma mx_Fchi_iter (W : ℝ) (hW : 0 < W) (i : ℕ) (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (v : Pos) :
    ‖iteratedFDeriv ℝ i (fun y : Pos => (W ^ 2)⁻¹ * (W ^ 2 + ‖y‖ ^ 2) - 1) v‖ ≤
      (2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1) * (W ^ 2)⁻¹ * (W ^ 2 + ‖v‖ ^ 2) *
        (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹ := by
  have hS := mx_Sym_base hW
  have e : (fun y : Pos => (W ^ 2)⁻¹ * (W ^ 2 + ‖y‖ ^ 2) - 1) =
      fun y => (fun y : Pos => (W ^ 2)⁻¹ * (W ^ 2 + ‖y‖ ^ 2)) y + (-1 : ℝ) := by
    funext y; ring
  rw [e, iteratedFDeriv_add_const_apply hi1]
  have e2 : (fun y : Pos => (W ^ 2)⁻¹ * (W ^ 2 + ‖y‖ ^ 2)) =
      (W ^ 2)⁻¹ • (fun y : Pos => W ^ 2 + ‖y‖ ^ 2) := rfl
  rw [e2, iteratedFDeriv_const_smul_apply (mx_contDiffAt_nat hS.2.1 i v), norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (W ^ 2)⁻¹)]
  have hb := hS.2.2.2 v i (by omega)
  calc (W ^ 2)⁻¹ * ‖iteratedFDeriv ℝ i (fun y : Pos => W ^ 2 + ‖y‖ ^ 2) v‖
      ≤ (W ^ 2)⁻¹ * ((2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1) * (W ^ 2 + ‖v‖ ^ 2) *
          (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

lemma mx_chi_zero_near {W : ℝ} (hW : 0 < W) {v : Pos} (hc : 2 * W < ‖v‖) :
    (mx_chi W) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
  have hgt : (4 : ℝ) < ‖v‖ ^ 2 / W ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hcont : Continuous (fun y : Pos => ‖y‖ ^ 2 / W ^ 2) := (continuous_norm.pow 2).div_const _
  have hev : ∀ᶠ y in 𝓝 v, (4 : ℝ) < ‖y‖ ^ 2 / W ^ 2 :=
    continuousAt_const.eventually_lt hcont.continuousAt hgt
  exact hev.mono fun y hy => by unfold mx_chi; exact mx_h_zero hy.le

theorem mx_chi_iter : ∃ K : ℝ, 0 ≤ K ∧ ∀ (W : ℝ) (v : Pos) (m : ℕ), 0 < W → 1 ≤ m → m ≤ 3 →
    ‖iteratedFDeriv ℝ m (mx_chi W) v‖ ≤ K * (√(W ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by
  obtain ⟨Kh, hKh⟩ := mx_h_bound
  have hKh0 : 0 ≤ Kh := le_trans (norm_nonneg _) (hKh 0 (by norm_num) 0)
  set A : ℝ := 5 * (2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hD1 : 1 ≤ max 1 A := le_max_left _ _
  refine ⟨6 * Kh * (max 1 A) ^ 3, mul_nonneg (mul_nonneg (by norm_num) hKh0)
    (pow_nonneg (le_trans zero_le_one hD1) _), fun W v m hW hm1 hm3 => ?_⟩
  have hs : 0 < √(W ^ 2 + ‖v‖ ^ 2) := mx_scale_pos hW v
  by_cases hc : ‖v‖ ≤ 2 * W
  · have hFc : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => (W ^ 2)⁻¹ * (W ^ 2 + ‖y‖ ^ 2) - 1) :=
      ((contDiff_const.mul (contDiff_const.add (contDiff_norm_sq ℝ)))).sub contDiff_const
    have hD : ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
        ‖iteratedFDeriv ℝ i (fun y : Pos => (W ^ 2)⁻¹ * (W ^ 2 + ‖y‖ ^ 2) - 1) v‖ *
          √(W ^ 2 + ‖v‖ ^ 2) ^ i ≤ A := by
      intro i hi1 hi3
      have h1 := mx_Fchi_iter W hW i hi1 hi3 v
      have hsi : 0 < √(W ^ 2 + ‖v‖ ^ 2) ^ i := pow_pos hs i
      have h5 : (W ^ 2)⁻¹ * (W ^ 2 + ‖v‖ ^ 2) ≤ 5 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul hc hc (norm_nonneg _) (by positivity)]
      calc _ ≤ (2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1) * (W ^ 2)⁻¹ * (W ^ 2 + ‖v‖ ^ 2) *
            (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹ * √(W ^ 2 + ‖v‖ ^ 2) ^ i :=
            mul_le_mul_of_nonneg_right h1 hsi.le
        _ = (2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1) * ((W ^ 2)⁻¹ * (W ^ 2 + ‖v‖ ^ 2)) := by
            field_simp
        _ ≤ (2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1) * 5 :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = A := by rw [hA]; ring
    have hfun : mx_chi W = fun y : Pos => mx_h ((W ^ 2)⁻¹ * (W ^ 2 + ‖y‖ ^ 2) - 1) := by
      funext y
      unfold mx_chi
      congr 1
      field_simp
      ring
    have hcomp := mx_comp_bound (g := mx_h) (F := fun y : Pos => (W ^ 2)⁻¹ * (W ^ 2 + ‖y‖ ^ 2) - 1)
      (Kg := Kh) (A := A) (a := W) mx_h_contDiff hFc hW hKh v hD m hm3
    rw [hfun]
    have hfac : (m.factorial : ℝ) ≤ 6 := by
      interval_cases m <;> norm_num [Nat.factorial]
    have hDm : (max 1 A) ^ m ≤ (max 1 A) ^ 3 := pow_le_pow_right₀ hD1 hm3
    have hK' : 0 ≤ Kh * (max 1 A) ^ m := mul_nonneg hKh0 (by positivity)
    have hmain : ‖iteratedFDeriv ℝ m (fun y : Pos => mx_h ((W ^ 2)⁻¹ * (W ^ 2 + ‖y‖ ^ 2) - 1)) v‖ *
        √(W ^ 2 + ‖v‖ ^ 2) ^ m ≤ 6 * Kh * (max 1 A) ^ 3 := by
      refine le_trans hcomp ?_
      nlinarith [mul_le_mul_of_nonneg_right hfac hK', mul_le_mul_of_nonneg_left hDm hKh0]
    have := (le_div_iff₀ (pow_pos hs m)).2 hmain
    rw [div_eq_mul_inv] at this
    exact this
  · have hc' : 2 * W < ‖v‖ := not_le.1 hc
    have hEq := mx_chi_zero_near hW hc'
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · omega
    · rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEq m).eq_of_nhds,
        iteratedFDeriv_const_of_ne (by omega)]
      refine le_trans (le_of_eq norm_zero) ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKh0)
        (pow_nonneg (le_trans zero_le_one hD1) _)) (inv_nonneg.2 (pow_nonneg hs.le _))

theorem mx_chiG_bound (M : ℕ) : ∃ C : ℝ, ∀ (vs W Wr : ℝ) (v : Pos), 0 < W → 0 < Wr → Wr ≤ W →
    0 ≤ vs → ∀ m : ℕ, m ≤ 3 →
    ‖iteratedFDeriv ℝ m (fun y => mx_chi W y * mx_Gam vs W M y) v‖ ≤
      C * mx_Gam vs W M v * √(mx_c Wr v) ^ m * (if ‖v‖ ≤ 2 * W then 1 else 0) := by
  obtain ⟨Kc, hKc0, hKc⟩ := mx_chi_iter
  obtain ⟨CΓ, hΓs⟩ := mx_Gam_sym M
  have hCΓ0 : 0 ≤ CΓ := (hΓs 0 1 one_pos le_rfl).1
  refine ⟨8 * max 1 Kc * CΓ, fun vs W Wr v hW hWr hWWr hvs m hm => ?_⟩
  have hchi : ContDiff ℝ (⊤ : ℕ∞) (mx_chi W) :=
    mx_h_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)
  have hΓc : ContDiff ℝ (⊤ : ℕ∞) (mx_Gam vs W M) := (hΓs vs W hW hvs).2.1
  have hΓ0 : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hs : 0 < √(W ^ 2 + ‖v‖ ^ 2) := mx_scale_pos hW v
  have hcr0 : 0 < mx_c Wr v := by unfold mx_c; positivity
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = √(mx_c Wr v) := ⟨_, rfl⟩
  rw [← hr_def]
  have hr0 : 0 < r := by rw [hr_def]; exact Real.sqrt_pos.2 hcr0
  have hle : (√(W ^ 2 + ‖v‖ ^ 2))⁻¹ ≤ r := by
    have hr : √(mx_c Wr v) = (√(Wr ^ 2 + ‖v‖ ^ 2))⁻¹ := by unfold mx_c; rw [Real.sqrt_inv]
    rw [hr_def, hr]
    exact inv_anti₀ (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [mul_le_mul hWWr hWWr hWr.le hW.le]))
  have hfb : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i (mx_chi W) v‖ ≤ max 1 Kc * r ^ i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
      have h01 : 0 ≤ mx_chi W v ∧ mx_chi W v ≤ 1 := ⟨mx_h_nonneg _, mx_h_le_one _⟩
      rw [Real.norm_of_nonneg h01.1]
      exact h01.2.trans (le_max_left _ _)
    · have h1 := hKc W v i hW hi1 hi
      have h2 : (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹ ≤ r ^ i := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.2 hs.le) hle i
      calc _ ≤ Kc * (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹ := h1
        _ ≤ Kc * r ^ i := mul_le_mul_of_nonneg_left h2 hKc0
        _ ≤ max 1 Kc * r ^ i := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hgb : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (mx_Gam vs W M) v‖ ≤
      (CΓ * mx_Gam vs W M v / r) * r ^ (j + 1) := by
    intro j hj
    have h1 := (hΓs vs W hW hvs).2.2.2 v j hj
    have h2 : (√(W ^ 2 + ‖v‖ ^ 2) ^ j)⁻¹ ≤ r ^ j := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.2 hs.le) hle j
    calc _ ≤ CΓ * mx_Gam vs W M v * (√(W ^ 2 + ‖v‖ ^ 2) ^ j)⁻¹ := h1
      _ ≤ CΓ * mx_Gam vs W M v * r ^ j :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hCΓ0 hΓ0.le)
      _ = (CΓ * mx_Gam vs W M v / r) * r ^ (j + 1) := by field_simp; ring
  by_cases hc : ‖v‖ ≤ 2 * W
  · rw [if_pos hc, mul_one]
    have hL := mx_leib_bound (f := mx_chi W) (g := mx_Gam vs W M) (v := v) hchi hΓc
      (r := r) (A := max 1 Kc) (B := CΓ * mx_Gam vs W M v / r) hr0.le hfb hgb m hm
    calc _ ≤ 8 * |max 1 Kc| * |CΓ * mx_Gam vs W M v / r| * r ^ (m + 1) := hL
      _ = 8 * max 1 Kc * CΓ * mx_Gam vs W M v * r ^ m := by
          rw [abs_of_nonneg (le_trans zero_le_one (le_max_left _ _)),
            abs_of_nonneg (div_nonneg (mul_nonneg hCΓ0 hΓ0.le) hr0.le)]
          field_simp
          ring
  · have hc' : 2 * W < ‖v‖ := not_le.1 hc
    rw [if_neg hc, mul_zero]
    have hEq := mx_chi_zero_near hW hc'
    have hEqp : (fun y : Pos => mx_chi W y * mx_Gam vs W M y) =ᶠ[𝓝 v] fun _ => (0 : ℝ) :=
      hEq.mono fun y hy => by simp [hy]
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have h0 : mx_chi W v = 0 := by
        unfold mx_chi
        apply mx_h_zero
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      rw [norm_iteratedFDeriv_zero]
      simp [h0]
    · rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEqp m).eq_of_nhds,
        iteratedFDeriv_const_of_ne (by omega)]
      simp

lemma mx_Fe_nonneg (vs W Wr : ℝ) (M : ℕ) (v : Pos) (hW : 0 < W) (hWr : 0 < Wr) (hWWr : Wr ≤ W)
    (hvs : 0 ≤ vs) : 0 ≤ mx_Fe vs W Wr M v := by
  unfold mx_Fe mx_chi
  have hχ : 0 ≤ mx_h (‖v‖ ^ 2 / W ^ 2) := mx_h_nonneg _
  have hΓ : 0 ≤ mx_Gam vs W M v := (mx_Gam_pos hW hvs M v).le
  have hcc : mx_c W v ≤ mx_c Wr v := by
    unfold mx_c
    exact inv_anti₀ (by positivity) (by nlinarith)
  exact mul_nonneg (mul_nonneg hχ hΓ) (by linarith)

lemma mx_E2_eq_smul (vs W Wr : ℝ) (M : ℕ) (v : Pos) :
    mx_E2 vs W Wr M v = mx_Fe vs W Wr M v • v := by
  unfold mx_E2 mx_Fe mx_J
  rw [← sub_smul, smul_smul]

theorem mx_ge_nonpos : ∀ (vs W Wr : ℝ) (M : ℕ) (hh A0 bb ε s2 : ℝ) (x v : Pos),
    0 < W → 0 < Wr → Wr ≤ W → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    mx_ge vs W Wr M hh A0 bb ε s2 x v ≤ 0 := by
  intro vs W Wr M hh A0 bb ε s2 x v hW hWr hWWr hvs hA hb hh0 hε hs2
  by_cases hx : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v
  swap
  · have hgt : 4 ≤ ‖x‖ ^ 2 * mx_q hh A0 bb W v :=
      mx_q_sq_ge (mx_pw_pos hh A0 bb W hh0 hA hb hW v) x (le_of_lt (not_le.1 hx))
    have h0 : mx_om hh A0 bb W x v = 0 := mx_h_zero hgt
    unfold mx_ge
    simp [h0]
  unfold mx_ge
  have hpw : mx_pw hh A0 bb W v ≤ 4 * hh := mx_pw_le_hh hh0 hA hb hW v
  have hom0 : 0 ≤ mx_om hh A0 bb W x v := mx_h_nonneg _
  have hL1 : 1 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    linarith [mx_log_nonneg hε (ρ := 8 * hh) (by positivity)]
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by linarith
  have hGle : ‖mx_G ε x‖ ≤ 1 + Real.log (1 + 8 * hh / ε) :=
    mx_G_le_Lg hh0 hε x (by linarith)
  have hcr0 : 0 < mx_c Wr v := by unfold mx_c; positivity
  have hsq : √(mx_c Wr v) ^ 2 = mx_c Wr v := Real.sq_sqrt hcr0.le
  have h1 : √(mx_c Wr v) * ‖v‖ ≤ 1 := by
    have hcv := mx_c_mul_sq_le hWr v
    nlinarith [Real.sqrt_nonneg (mx_c Wr v), norm_nonneg v, mul_nonneg (Real.sqrt_nonneg (mx_c Wr v)) (norm_nonneg v)]
  have hχΓ : 0 ≤ mx_chi W v * mx_Gam vs W M v :=
    mul_nonneg (mx_h_nonneg _) (mx_Gam_pos hW hvs M v).le
  have hX0 : 0 ≤ mx_chi W v * mx_Gam vs W M v * √(mx_c Wr v) :=
    mul_nonneg hχΓ (Real.sqrt_nonneg _)
  have hE2le : ‖mx_E2 vs W Wr M v‖ ≤ mx_chi W v * mx_Gam vs W M v * √(mx_c Wr v) := by
    rw [mx_E2_eq_smul, norm_smul, Real.norm_of_nonneg (mx_Fe_nonneg vs W Wr M v hW hWr hWWr hvs)]
    have hcc : 0 ≤ mx_c W v := by unfold mx_c; positivity
    calc mx_Fe vs W Wr M v * ‖v‖
        ≤ (mx_chi W v * mx_Gam vs W M v) * mx_c Wr v * ‖v‖ := by
          unfold mx_Fe
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [mul_nonneg hχΓ hcc]) (norm_nonneg _)
      _ = (mx_chi W v * mx_Gam vs W M v) * √(mx_c Wr v) ^ 2 * ‖v‖ := by rw [hsq]
      _ = (mx_chi W v * mx_Gam vs W M v * √(mx_c Wr v)) * (√(mx_c Wr v) * ‖v‖) := by ring
      _ ≤ (mx_chi W v * mx_Gam vs W M v * √(mx_c Wr v)) * 1 :=
          mul_le_mul_of_nonneg_left h1 hX0
      _ = _ := mul_one _
  have hin : inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) ≤
      (1 + Real.log (1 + 8 * hh / ε)) * (mx_chi W v * mx_Gam vs W M v * √(mx_c Wr v)) :=
    (real_inner_le_norm _ _).trans (mul_le_mul hGle hE2le (norm_nonneg _) hLg0)
  have hbr : inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
      2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v)) ≤ 0 := by
    have e : 2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v)) =
        2 * ((1 + Real.log (1 + 8 * hh / ε)) * (mx_chi W v * mx_Gam vs W M v * √(mx_c Wr v))) := by ring
    rw [e]
    linarith [mul_nonneg hLg0 hX0]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs2 hom0) hbr

theorem mx_ge_contDiff (vs W Wr : ℝ) (M : ℕ) (hh A0 bb ε s2 : ℝ) (hW : 0 < W) (hWr : 0 < Wr) (hW1 : W ≤ 1)
    (hvs : 0 ≤ vs) (hA : 0 ≤ A0) (hb : 0 < bb) (hh0 : 0 < hh) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => mx_ge vs W Wr M hh A0 bb ε s2 p.1 p.2) := by
  obtain ⟨Kq, hKq⟩ := mx_q_sym
  have hq : ContDiff ℝ (⊤ : ℕ∞) (mx_q hh A0 bb W) := (hKq hh A0 bb W hW hW1 hA hb hh0).2.1
  obtain ⟨CΓ, hΓs⟩ := mx_Gam_sym M
  have hΓ : ContDiff ℝ (⊤ : ℕ∞) (mx_Gam vs W M) := (hΓs vs W hW hvs).2.1
  have hn : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => ‖p.1‖ ^ 2 * mx_q hh A0 bb W p.2) :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).mul (hq.comp contDiff_snd)
  have hom : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => mx_om hh A0 bb W p.1 p.2) :=
    mx_h_contDiff.comp hn
  have hG : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => mx_G ε p.1) :=
    (mx_G_contDiff hε).comp contDiff_fst
  have hchi : ContDiff ℝ (⊤ : ℕ∞) (mx_chi W) :=
    mx_h_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)
  have hsc : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => √(mx_c Wr v)) :=
    (mx_c_contDiff hWr.ne').sqrt (fun v => inv_ne_zero (mx_c_ne hWr.ne' v))
  have hE2 : ContDiff ℝ (⊤ : ℕ∞) (mx_E2 vs W Wr M) :=
    ((hchi.mul hΓ).smul ((mx_J_contDiff hWr.ne').sub (mx_J_contDiff hW.ne')))
  have hE2p : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => mx_E2 vs W Wr M p.2) :=
    hE2.comp contDiff_snd
  have hin : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => inner ℝ (mx_G ε p.1) (mx_E2 vs W Wr M p.2)) :=
    hG.inner ℝ hE2p
  have hψ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Pos × Pos => √(mx_c Wr p.2) * (mx_chi W p.2 * mx_Gam vs W M p.2)) :=
    (hsc.comp contDiff_snd).mul ((hchi.comp contDiff_snd).mul (hΓ.comp contDiff_snd))
  unfold mx_ge
  exact (contDiff_const.mul hom).mul (hin.sub (contDiff_const.mul hψ))

theorem mx_ge_zero (vs W Wr : ℝ) (M : ℕ) (hh A0 bb ε s2 : ℝ) (hW : 0 < W) (hA : 0 ≤ A0)
    (hb : 0 < bb) (hh0 : 0 < hh) (x v : Pos)
    (hx : 2 * mx_pw hh A0 bb W v ≤ ‖x‖ ∨ 2 * W ≤ ‖v‖) :
    mx_ge vs W Wr M hh A0 bb ε s2 x v = 0 := by
  unfold mx_ge
  rcases hx with hx | hx
  · have hgt : 4 ≤ ‖x‖ ^ 2 * mx_q hh A0 bb W v :=
      mx_q_sq_ge (mx_pw_pos hh A0 bb W hh0 hA hb hW v) x hx
    have h0 : mx_om hh A0 bb W x v = 0 := mx_h_zero hgt
    simp [h0]
  · have hc : mx_chi W v = 0 := by
      unfold mx_chi
      apply mx_h_zero
      rw [le_div_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    simp [mx_E2, hc]

end ChaosF.Proofs
