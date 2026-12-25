module

public import ChaosF.Section3.Proofs.MxG1C

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma mx_c_fderiv_norm {W : ℝ} (hW : 0 < W) (v : Pos) :
    ‖fderiv ℝ (mx_c W) v‖ ≤ 2 * mx_c W v ^ 2 * ‖v‖ := by
  rw [(mx_c_hasFDeriv hW.ne' v).fderiv]
  have h1 : ‖-(mx_c W v) ^ 2‖ = mx_c W v ^ 2 := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : ‖(2 : ℕ) • innerSL ℝ v‖ ≤ 2 * ‖v‖ :=
    (norm_nsmul_le).trans (by rw [innerSL_apply_norm]; norm_num)
  rw [norm_smul, h1]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))

lemma mx_smulRight_norm_le (L : Pos →L[ℝ] ℝ) (v : Pos) : ‖L.smulRight v‖ ≤ ‖L‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul]
  calc ‖L k‖ * ‖v‖ ≤ (‖L‖ * ‖k‖) * ‖v‖ := mul_le_mul_of_nonneg_right (L.le_opNorm k) (norm_nonneg _)
    _ = ‖L‖ * ‖v‖ * ‖k‖ := by ring

lemma mx_F_diff (M : ℕ) {vs W : ℝ} (hW : 0 < W) (hvs : 0 ≤ vs) (v : Pos) :
    DifferentiableAt ℝ (fun y => mx_Gam vs W M y * mx_c W y) v := by
  obtain ⟨Cf, hCf⟩ := mx_Ef_sym M
  exact ((hCf vs W hW hvs).2.1.differentiable (by simp)) v

lemma mx_F_fderiv_bound (M : ℕ) {vs W : ℝ} (hW : 0 < W) (hvs : 0 ≤ vs) (v : Pos) :
    ‖fderiv ℝ (fun y => mx_Gam vs W M y * mx_c W y) v‖ ≤
      (2 * M + 2) * mx_Gam vs W M v * ‖v‖ * mx_c W v ^ 2 := by
  obtain ⟨CΓ, hΓ⟩ := mx_Gam_sym M
  have hΓd : DifferentiableAt ℝ (mx_Gam vs W M) v :=
    ((hΓ vs W hW hvs).2.1.differentiable (by simp)) v
  have hcd : DifferentiableAt ℝ (mx_c W) v :=
    ((mx_c_contDiff hW.ne').differentiable (by simp)) v
  have hF : fderiv ℝ (fun y => mx_Gam vs W M y * mx_c W y) v =
      mx_Gam vs W M v • fderiv ℝ (mx_c W) v + mx_c W v • fderiv ℝ (mx_Gam vs W M) v :=
    fderiv_mul hΓd hcd
  rw [hF]
  have hg0 : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hc0 : 0 ≤ mx_c W v := by unfold mx_c; positivity
  have hc := mx_c_fderiv_norm hW v
  have hg := mx_Gam_deriv (M := M) hW hvs v
  have hgc : ‖fderiv ℝ (mx_Gam vs W M) v‖ ≤ 2 * M * mx_Gam vs W M v * ‖v‖ * mx_c W v := by
    refine hg.trans (le_of_eq ?_)
    unfold mx_c
    ring
  calc ‖mx_Gam vs W M v • fderiv ℝ (mx_c W) v + mx_c W v • fderiv ℝ (mx_Gam vs W M) v‖
      ≤ ‖mx_Gam vs W M v • fderiv ℝ (mx_c W) v‖ + ‖mx_c W v • fderiv ℝ (mx_Gam vs W M) v‖ :=
        norm_add_le _ _
    _ = mx_Gam vs W M v * ‖fderiv ℝ (mx_c W) v‖ + mx_c W v * ‖fderiv ℝ (mx_Gam vs W M) v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hg0.le, Real.norm_of_nonneg hc0]
    _ ≤ mx_Gam vs W M v * (2 * mx_c W v ^ 2 * ‖v‖) +
          mx_c W v * (2 * M * mx_Gam vs W M v * ‖v‖ * mx_c W v) :=
        add_le_add (mul_le_mul_of_nonneg_left hc hg0.le)
          (mul_le_mul_of_nonneg_left hgc hc0)
    _ = (2 * M + 2) * mx_Gam vs W M v * ‖v‖ * mx_c W v ^ 2 := by ring

theorem mx_E_fderiv_bound (M : ℕ) : ∃ C : ℝ, ∀ (vs W : ℝ) (v : Pos), 0 < W → 0 ≤ vs →
    ‖fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos‖ ≤
      C * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v ^ 2 := by
  refine ⟨2 * M + 2, fun vs W v hW hvs => ?_⟩
  have hFd := mx_F_diff M hW hvs v
  have hE : fderiv ℝ (fun y : Pos => (mx_Gam vs W M y * mx_c W y) • y) v =
      (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos +
        (fderiv ℝ (fun y => mx_Gam vs W M y * mx_c W y) v).smulRight v :=
    (hFd.hasFDerivAt.smul (hasFDerivAt_id v)).fderiv
  rw [mx_E_eq_smul, hE, add_sub_cancel_left]
  refine (mx_smulRight_norm_le _ v).trans ?_
  have h := mx_F_fderiv_bound M hW hvs v
  calc ‖fderiv ℝ (fun y => mx_Gam vs W M y * mx_c W y) v‖ * ‖v‖
      ≤ ((2 * M + 2) * mx_Gam vs W M v * ‖v‖ * mx_c W v ^ 2) * ‖v‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by ring

theorem mx_E_deriv2_bound (M : ℕ) : ∃ C : ℝ, ∀ (vs W : ℝ) (v : Pos), 0 < W → 0 ≤ vs →
    ‖iteratedFDeriv ℝ 2 (mx_E vs W M) v‖ ≤ C * mx_Gam vs W M v * ‖v‖ * mx_c W v ^ 2 := by
  obtain ⟨Cf, hCf⟩ := mx_Ef_sym M
  refine ⟨Cf + 4 * M + 4, fun vs W v hW hvs => ?_⟩
  have hS := hCf vs W hW hvs
  have hCf0 : 0 ≤ Cf := hS.1
  have hFc : ContDiff ℝ (⊤ : ℕ∞) (fun y => mx_Gam vs W M y * mx_c W y) := hS.2.1
  have hid : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => y) := contDiff_id
  have hg0 : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hc0 : 0 ≤ mx_c W v := by unfold mx_c; positivity
  have hs2 : √(W ^ 2 + ‖v‖ ^ 2) ^ 2 = W ^ 2 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hcv : mx_c W v = (W ^ 2 + ‖v‖ ^ 2)⁻¹ := rfl
  rw [mx_E_eq_smul]
  have hLeib := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) hFc hid v (n := 2) (by simp)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hLeib
  rw [show (2:ℕ) - 0 = 2 from rfl, show (2:ℕ) - 1 = 1 from rfl, show (2:ℕ) - 2 = 0 from rfl] at hLeib
  have t0 : ‖iteratedFDeriv ℝ 2 (fun y : Pos => y) v‖ = 0 := mx_id_norm_two 2 le_rfl v
  have t1 : ‖iteratedFDeriv ℝ 1 (fun y : Pos => y) v‖ ≤ 1 := mx_id_norm_one v
  have t2 : ‖iteratedFDeriv ℝ 0 (fun y : Pos => y) v‖ = ‖v‖ := by
    rw [norm_iteratedFDeriv_zero]
  have hc20 : ((Nat.choose 2 0 : ℕ) : ℝ) = 1 := by norm_num
  have hc21 : ((Nat.choose 2 1 : ℕ) : ℝ) = 2 := by norm_num
  have hc22 : ((Nat.choose 2 2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hc20, hc21, hc22, t0, t2] at hLeib
  have hD1 : ‖iteratedFDeriv ℝ 1 (fun y => mx_Gam vs W M y * mx_c W y) v‖ ≤
      (2 * M + 2) * mx_Gam vs W M v * ‖v‖ * mx_c W v ^ 2 := by
    rw [norm_iteratedFDeriv_one]
    exact mx_F_fderiv_bound M hW hvs v
  have hD2 := hS.2.2.2 v 2 (by norm_num)
  simp only at hD2
  rw [hs2, ← hcv] at hD2
  have hD2c : ‖iteratedFDeriv ℝ 2 (fun y => mx_Gam vs W M y * mx_c W y) v‖ ≤
      Cf * mx_Gam vs W M v * mx_c W v ^ 2 := hD2.trans (le_of_eq (by ring))
  have hA : 2 * ‖iteratedFDeriv ℝ 1 (fun y => mx_Gam vs W M y * mx_c W y) v‖ *
      ‖iteratedFDeriv ℝ 1 (fun y : Pos => y) v‖ ≤
      2 * ((2 * M + 2) * mx_Gam vs W M v * ‖v‖ * mx_c W v ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left t1 (by positivity : (0:ℝ) ≤ 2 * ‖iteratedFDeriv ℝ 1 (fun y => mx_Gam vs W M y * mx_c W y) v‖)
    have h3 := mul_le_mul_of_nonneg_left hD1 (by norm_num : (0:ℝ) ≤ 2)
    linarith
  have hB : ‖iteratedFDeriv ℝ 2 (fun y => mx_Gam vs W M y * mx_c W y) v‖ * ‖v‖ ≤
      Cf * mx_Gam vs W M v * mx_c W v ^ 2 * ‖v‖ :=
    mul_le_mul_of_nonneg_right hD2c (norm_nonneg _)
  have hfin : ‖iteratedFDeriv ℝ 2 (fun y => (mx_Gam vs W M y * mx_c W y) • y) v‖ ≤
      (Cf + 4 * M + 4) * mx_Gam vs W M v * ‖v‖ * mx_c W v ^ 2 := by
    nlinarith [hLeib, hA, hB]
  exact hfin

lemma mx_leib_bound {f g : Pos → ℝ} {v : Pos} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {r A B : ℝ} (hr : 0 ≤ r)
    (hfb : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i f v‖ ≤ A * r ^ i)
    (hgb : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j g v‖ ≤ B * r ^ (j + 1)) (m : ℕ) (hm : m ≤ 3) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) v‖ ≤ 8 * |A| * |B| * r ^ (m + 1) := by
  have hL := norm_iteratedFDeriv_mul_le hf hg v (n := m) (by exact_mod_cast le_top)
  refine hL.trans ?_
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (m - i) g v‖ ≤
        (m.choose i : ℝ) * (|A| * |B| * r ^ (m + 1)) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : ‖iteratedFDeriv ℝ i f v‖ ≤ |A| * r ^ i :=
      (hfb i (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg hr i))
    have h2 : ‖iteratedFDeriv ℝ (m - i) g v‖ ≤ |B| * r ^ (m - i + 1) :=
      (hgb (m - i) (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg hr _))
    have key : ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (m - i) g v‖ ≤
        |A| * |B| * r ^ (m + 1) := by
      calc _ ≤ (|A| * r ^ i) * (|B| * r ^ (m - i + 1)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
        _ = |A| * |B| * r ^ (m + 1) := by
            rw [show (|A| * r ^ i) * (|B| * r ^ (m - i + 1)) =
              |A| * |B| * (r ^ i * r ^ (m - i + 1)) by ring,
              ← pow_add, show i + (m - i + 1) = m + 1 by omega]
    have hch : (0 : ℝ) ≤ m.choose i := Nat.cast_nonneg _
    calc _ = (m.choose i : ℝ) * (‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (m - i) g v‖) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key hch
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hC2 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [hC2]
  have h8 : (2 : ℝ) ^ m ≤ 8 := by
    interval_cases m <;> norm_num
  have hnn : 0 ≤ |A| * |B| * r ^ (m + 1) := by positivity
  calc (2 : ℝ) ^ m * (|A| * |B| * r ^ (m + 1)) ≤ 8 * (|A| * |B| * r ^ (m + 1)) :=
        mul_le_mul_of_nonneg_right h8 hnn
    _ = 8 * |A| * |B| * r ^ (m + 1) := by ring

lemma mx_q_sq_ge {p : ℝ} (hp : 0 < p) (x : Pos) (h : 2 * p ≤ ‖x‖) :
    4 ≤ ‖x‖ ^ 2 * p ^ (-2 : ℝ) := by
  rw [mx_q_eq hp, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [h, hp]

/-- The test function of one source, `gs(x,v) = s² ω(x/pw(v)) ⟪G_ε x, E(v)⟫`. -/
noncomputable def mx_gs (vs W : ℝ) (M : ℕ) (hh A0 bb ε s2 : ℝ) (x v : Pos) : ℝ :=
  s2 * mx_om hh A0 bb W x v * inner ℝ (mx_G ε x) (mx_E vs W M v)

theorem mx_gs_contDiff (vs W : ℝ) (M : ℕ) (hh A0 bb ε s2 : ℝ) (hW : 0 < W) (hW1 : W ≤ 1)
    (hvs : 0 ≤ vs) (hA : 0 ≤ A0) (hb : 0 < bb) (hh0 : 0 < hh) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => mx_gs vs W M hh A0 bb ε s2 p.1 p.2) := by
  obtain ⟨Kq, hKq⟩ := mx_q_sym
  have hq : ContDiff ℝ (⊤ : ℕ∞) (mx_q hh A0 bb W) := (hKq hh A0 bb W hW hW1 hA hb hh0).2.1
  obtain ⟨Cf, hCf⟩ := mx_Ef_sym M
  have hEc : ContDiff ℝ (⊤ : ℕ∞) (mx_E vs W M) := by
    rw [mx_E_eq_smul]
    exact (hCf vs W hW hvs).2.1.smul contDiff_id
  have hn : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => ‖p.1‖ ^ 2 * mx_q hh A0 bb W p.2) :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).mul (hq.comp contDiff_snd)
  have hom : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => mx_om hh A0 bb W p.1 p.2) :=
    mx_h_contDiff.comp hn
  have hG : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => mx_G ε p.1) :=
    (mx_G_contDiff hε).comp contDiff_fst
  have hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => mx_E vs W M p.2) := hEc.comp contDiff_snd
  have hin : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => inner ℝ (mx_G ε p.1) (mx_E vs W M p.2)) :=
    hG.inner ℝ hE
  exact (contDiff_const.mul hom).mul hin

theorem mx_gs_zero (vs W : ℝ) (M : ℕ) (hh A0 bb ε s2 : ℝ) (hW : 0 < W) (hA : 0 ≤ A0)
    (hb : 0 < bb) (hh0 : 0 < hh) (x v : Pos) (hx : 2 * mx_pw hh A0 bb W v ≤ ‖x‖) :
    mx_gs vs W M hh A0 bb ε s2 x v = 0 := by
  have hpw : 0 < mx_pw hh A0 bb W v := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  have hom : mx_om hh A0 bb W x v = 0 := mx_h_zero (mx_q_sq_ge hpw x hx)
  unfold mx_gs
  rw [hom, mul_zero, zero_mul]

theorem mx_gs_a1 (M : ℕ) : ∃ C : ℝ, ∀ (vs W hh A0 bb ε s2 : ℝ) (x v : Pos) (m : ℕ),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 → m ≤ 3 →
    ‖iteratedFDeriv ℝ m (fun v' => mx_gs vs W M hh A0 bb ε s2 x v') v‖ ≤
      C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * √(mx_c W v) ^ (m + 1) *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
  obtain ⟨Com, hCom⟩ := mx_om_bound
  obtain ⟨CE, hCE⟩ := mx_E_bound M
  obtain ⟨Kq, hKq⟩ := mx_q_sym
  refine ⟨8 * |Com| * |CE|, fun vs W hh A0 bb ε s2 x v m hW hW1 hvs hA hb hh0 hε hs2 hm => ?_⟩
  have hqS := hKq hh A0 bb W hW hW1 hA hb hh0
  have hq : ContDiff ℝ (⊤ : ℕ∞) (mx_q hh A0 bb W) := hqS.2.1
  have hg0 : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have := mx_log_nonneg hε (ρ := 8 * hh) (by positivity)
    linarith
  have hr : 0 ≤ √(mx_c W v) := Real.sqrt_nonneg _
  by_cases hx : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v
  · simp only [hx, ↓reduceIte, mul_one]
    have hom : ContDiff ℝ (⊤ : ℕ∞) (fun y => mx_om hh A0 bb W x y) :=
      mx_h_contDiff.comp (contDiff_const.mul hq)
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun y => s2 • mx_om hh A0 bb W x y) :=
      hom.const_smul s2
    have hEc : ContDiff ℝ (⊤ : ℕ∞) (mx_E vs W M) := by
      obtain ⟨Cf, hCf⟩ := mx_Ef_sym M
      rw [mx_E_eq_smul]
      exact (hCf vs W hW hvs).2.1.smul contDiff_id
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun y => inner ℝ (mx_G ε x) (mx_E vs W M y)) :=
      contDiff_const.inner ℝ hEc
    have hGn : ‖mx_G ε x‖ ≤ 1 + Real.log (1 + 8 * hh / ε) := by
      refine (mx_G_norm hε x).trans (mx_log_le hε (by positivity) (by positivity) ?_)
      have h1 := mx_rho_le hε x
      have h2 := mx_pw_le_hh hh0 hA hb hW v
      linarith
    have hfun : (fun v' => mx_gs vs W M hh A0 bb ε s2 x v') =
        fun y => (fun y' => s2 • mx_om hh A0 bb W x y') y *
          (fun y' => inner ℝ (mx_G ε x) (mx_E vs W M y')) y := by
      funext y
      simp only [mx_gs, smul_eq_mul]
    rw [hfun]
    refine (mx_leib_bound (A := s2 * Com) (B := (1 + Real.log (1 + 8 * hh / ε)) * |CE| *
      mx_Gam vs W M v) hf hg hr ?_ ?_ m hm).trans (le_of_eq ?_)
    · intro i hi
      have h1 := hCom hh A0 bb W x v hW hW1 hA hb hh0 i hi
      simp only [hx, ↓reduceIte, mul_one] at h1
      have hsm : (fun y => s2 • mx_om hh A0 bb W x y) =
          s2 • (fun y => mx_om hh A0 bb W x y) := rfl
      rw [hsm, iteratedFDeriv_const_smul_apply (mx_contDiffAt_nat hom i v), norm_smul,
        Real.norm_of_nonneg hs2]
      exact (mul_le_mul_of_nonneg_left h1 hs2).trans (le_of_eq (by ring))
    · intro j hj
      have hcomp : (fun y => inner ℝ (mx_G ε x) (mx_E vs W M y)) =
          (innerSL ℝ (mx_G ε x)) ∘ (mx_E vs W M) := rfl
      rw [hcomp]
      have h1 := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (innerSL ℝ (mx_G ε x))
        (hEc.contDiffAt (x := v)) (n := j) (by exact_mod_cast le_top)
      rw [innerSL_apply_norm] at h1
      have h2 := hCE vs W v hW hvs j hj
      have h2' : ‖iteratedFDeriv ℝ j (mx_E vs W M) v‖ ≤
          |CE| * mx_Gam vs W M v * √(mx_c W v) ^ (j + 1) :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CE) hg0.le)
          (pow_nonneg hr _))
      calc _ ≤ ‖mx_G ε x‖ * (|CE| * mx_Gam vs W M v * √(mx_c W v) ^ (j + 1)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2' (norm_nonneg _))
        _ ≤ (1 + Real.log (1 + 8 * hh / ε)) * (|CE| * mx_Gam vs W M v * √(mx_c W v) ^ (j + 1)) :=
            mul_le_mul_of_nonneg_right hGn (mul_nonneg (mul_nonneg (abs_nonneg _) hg0.le)
              (pow_nonneg hr _))
        _ = (1 + Real.log (1 + 8 * hh / ε)) * |CE| * mx_Gam vs W M v * √(mx_c W v) ^ (j + 1) := by
            ring
    · simp only [abs_mul, abs_abs, abs_of_nonneg hs2, abs_of_nonneg hLg0, abs_of_pos hg0]
      ring
  · simp only [hx, ↓reduceIte, mul_zero]
    have hgt : 4 < ‖x‖ ^ 2 * mx_q hh A0 bb W v :=
      mx_q_sq_gt hh0 hA hb hW x v (not_le.1 hx)
    have hev : (fun v' => mx_gs vs W M hh A0 bb ε s2 x v') =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [mx_om_eq_zero_near hqS hgt] with v' hv'
      simp only [mx_gs, hv', zero_mul, mul_zero]
    have hz : mx_gs vs W M hh A0 bb ε s2 x v = 0 :=
      mx_gs_zero vs W M hh A0 bb ε s2 hW hA hb hh0 x v (le_of_lt (not_le.1 hx))
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · rw [norm_iteratedFDeriv_zero, hz, norm_zero]
    · rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
      simp

end ChaosF.Proofs
