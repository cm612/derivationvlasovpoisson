module

public import ChaosF.Section3.Proofs.MxPermS
public import ChaosF.Section3.Proofs.CpBalB

/-! # Part F, Section 3: elementary facts and standing estimates for the permanent balance terms (FILE MxPermA3, prefix `mxa_`)

The bounds of the test `gs` and its derivatives (`mxa_gs0`, `mxa_gs1`, `mxa_gs1_apply`), the weight inequalities `mxa_invW`, `mxa_invW2`,
the standing facts of one application `mxa_std` and the integrability `mxa_acc_int`. Used by `MxPermA2`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-! ### Elementary facts -/

lemma mxa_c_le_sq {W : ℝ} (hW : 0 < W) (v : Pos) : mx_c W v ≤ (W⁻¹) ^ 2 := by
  unfold mx_c
  rw [inv_pow]
  exact inv_anti₀ (pow_pos hW 2) (le_add_of_nonneg_right (sq_nonneg _))

lemma mxa_sqrtc_le {W : ℝ} (hW : 0 < W) (v : Pos) : √(mx_c W v) ≤ W⁻¹ :=
  calc √(mx_c W v) ≤ √((W⁻¹) ^ 2) := Real.sqrt_le_sqrt (mxa_c_le_sq hW v)
    _ = W⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hW.le)

lemma mxa_gam_nonneg (vs W : ℝ) (M : ℕ) (v : Pos) : 0 ≤ mx_Gam vs W M v := by
  unfold mx_Gam
  apply inv_nonneg.mpr
  apply pow_nonneg
  have : 0 ≤ vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) := by positivity
  linarith

/-- The weighted bound of the `m`-th derivative of the test, `m ≤ 1`. -/
lemma mxa_gs_m (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (vs W hh A0 bb ε s2 : ℝ) (x v : Pos) (m : ℕ),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 → m ≤ 1 →
    ‖iteratedFDeriv ℝ m (fun v' => mx_gs vs W M hh A0 bb ε s2 x v') v‖ ≤
      C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * (W⁻¹) ^ (m + 1) *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
  obtain ⟨C, hC⟩ := mx_gs_a1 M
  refine ⟨|C|, abs_nonneg C, fun vs W hh A0 bb ε s2 x v m hW hW1 hvs hA hb hh0 hε hs2 hm => ?_⟩
  have h := hC vs W hh A0 bb ε s2 x v m hW hW1 hvs hA hb hh0 hε hs2 (hm.trans (by norm_num))
  have hL : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have : 0 ≤ Real.log (1 + 8 * hh / ε) := Real.log_nonneg (by
      have : 0 ≤ 8 * hh / ε := by positivity
      linarith)
    linarith
  have hG := mxa_gam_nonneg vs W M v
  have hind : 0 ≤ (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hP : √(mx_c W v) ^ (m + 1) ≤ (W⁻¹) ^ (m + 1) :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (mxa_sqrtc_le hW v) _
  have hPn : 0 ≤ √(mx_c W v) ^ (m + 1) := pow_nonneg (Real.sqrt_nonneg _) _
  have hY : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v *
      (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1 : ℝ) else 0) :=
    mul_nonneg (mul_nonneg (mul_nonneg hL hs2) hG) hind
  have key : C * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v *
      (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1 : ℝ) else 0)) * √(mx_c W v) ^ (m + 1) ≤
      |C| * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v *
      (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1 : ℝ) else 0)) * (W⁻¹) ^ (m + 1) := by
    calc _ ≤ |C| * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1 : ℝ) else 0)) * √(mx_c W v) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hY) hPn
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (mul_nonneg (abs_nonneg C) hY)
  calc _ ≤ _ := h
    _ = C * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1 : ℝ) else 0)) * √(mx_c W v) ^ (m + 1) := by ring
    _ ≤ _ := key
    _ = _ := by ring

/-- The `m = 0` form of the bound (the test itself). -/
lemma mxa_gs0 (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (vs W hh A0 bb ε s2 : ℝ) (x v : Pos),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    ‖mx_gs vs W M hh A0 bb ε s2 x v‖ ≤
      C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * W⁻¹ *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
  obtain ⟨C, hC0, hC⟩ := mxa_gs_m M
  refine ⟨C, hC0, fun vs W hh A0 bb ε s2 x v hW hW1 hvs hA hb hh0 hε hs2 => ?_⟩
  have h := hC vs W hh A0 bb ε s2 x v 0 hW hW1 hvs hA hb hh0 hε hs2 (by norm_num)
  simpa [norm_iteratedFDeriv_zero] using h

/-- The `m = 1` form of the bound (the velocity derivative of the test). -/
lemma mxa_gs1 (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (vs W hh A0 bb ε s2 : ℝ) (x v : Pos),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    ‖fderiv ℝ (fun v' => mx_gs vs W M hh A0 bb ε s2 x v') v‖ ≤
      C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * (W⁻¹) ^ 2 *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
  obtain ⟨C, hC0, hC⟩ := mxa_gs_m M
  refine ⟨C, hC0, fun vs W hh A0 bb ε s2 x v hW hW1 hvs hA hb hh0 hε hs2 => ?_⟩
  have h := hC vs W hh A0 bb ε s2 x v 1 hW hW1 hvs hA hb hh0 hε hs2 le_rfl
  rw [norm_iteratedFDeriv_one] at h
  simpa using h

/-- The exponent absorption: `C L^p (1/W) hh ≤ H` for all classes (`hh = sc(mx_ehh κ)`). -/
lemma mxa_ehh_le (c : ℝ) (h : ∀ κ : Cls, mx_ehh κ < c) :
    ∃ b : ℝ, b < c ∧ ∀ κ : Cls, mx_ehh κ ≤ b :=
  ⟨max (max (mx_ehh .primary) (mx_ehh .medium)) (mx_ehh .secondary),
    max_lt (max_lt (h _) (h _)) (h _), fun κ => by cases κ <;> simp [le_max_iff]⟩

lemma mxa_invW (C : ℝ) (p : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ κ : Cls,
    C * logScale N ^ p * (sc eW N)⁻¹ * mx_hh N κ ≤ sc eH N := by
  have hlt : ∀ κ : Cls, mx_ehh κ < eH + eW := fun κ => by
    have h1 := (mx_exps κ).2.2.2.1
    have h2 : eWr < eW := by norm_num [eWr, eW, eta]
    linarith
  obtain ⟨b, hb, hbκ⟩ := mxa_ehh_le (eH + eW) hlt
  obtain ⟨N₀, hN₀⟩ := mx_logabs |C| p (b - eW) eH (by linarith)
  refine ⟨N₀, fun N hN hN2 κ => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hLp : 0 ≤ logScale N ^ p := pow_nonneg (by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    exact Real.log_nonneg (by linarith)) p
  have e : (sc eW N)⁻¹ * mx_hh N κ = sc (mx_ehh κ - eW) N := by
    rw [mx_hh_eq]
    unfold sc
    rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_neg hN0.le]
    ring
  have hsc : sc (mx_ehh κ - eW) N ≤ sc (b - eW) N :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hbκ κ])
  have hsc0 : 0 ≤ sc (mx_ehh κ - eW) N := mx_sc_nonneg _ N
  have h1 := hN₀ N hN
  calc C * logScale N ^ p * (sc eW N)⁻¹ * mx_hh N κ
      = C * logScale N ^ p * sc (mx_ehh κ - eW) N := by rw [← e]; ring
    _ ≤ |C| * logScale N ^ p * sc (mx_ehh κ - eW) N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hLp) hsc0
    _ ≤ |C| * logScale N ^ p * sc (b - eW) N :=
        mul_le_mul_of_nonneg_left hsc (mul_nonneg (abs_nonneg C) hLp)
    _ ≤ sc eH N := h1

lemma mxa_invW2 (C : ℝ) (p : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ κ : Cls,
    C * logScale N ^ p * (sc eW N)⁻¹ * (sc eW N)⁻¹ * mx_hh N κ ≤ 1 := by
  have hlt : ∀ κ : Cls, mx_ehh κ < 2 * eW := fun κ => by
    have h1 := (mx_exps κ).2.1
    have h2 : eWr < eW := by norm_num [eWr, eW, eta]
    linarith
  obtain ⟨b, hb, hbκ⟩ := mxa_ehh_le (2 * eW) hlt
  obtain ⟨N₀, hN₀⟩ := mx_logabs |C| p (b - 2 * eW) 0 (by linarith)
  refine ⟨N₀, fun N hN hN2 κ => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hLp : 0 ≤ logScale N ^ p := pow_nonneg (by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    exact Real.log_nonneg (by linarith)) p
  have e : (sc eW N)⁻¹ * (sc eW N)⁻¹ * mx_hh N κ = sc (mx_ehh κ - eW - eW) N := by
    rw [mx_hh_eq]
    unfold sc
    rw [show mx_ehh κ - eW - eW = mx_ehh κ + (-eW) + (-eW) by ring, Real.rpow_add hN0,
      Real.rpow_add hN0, Real.rpow_neg hN0.le]
    ring
  have hsc : sc (mx_ehh κ - eW - eW) N ≤ sc (b - 2 * eW) N :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hbκ κ])
  have hsc0 : 0 ≤ sc (mx_ehh κ - eW - eW) N := mx_sc_nonneg _ N
  have h1 := hN₀ N hN
  have h0 : sc (b - 2 * eW) N ≤ sc 0 N := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h00 : sc (0 : ℝ) N = 1 := by unfold sc; simp
  calc C * logScale N ^ p * (sc eW N)⁻¹ * (sc eW N)⁻¹ * mx_hh N κ
      = C * logScale N ^ p * sc (mx_ehh κ - eW - eW) N := by rw [← e]; ring
    _ ≤ |C| * logScale N ^ p * sc (mx_ehh κ - eW - eW) N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hLp) hsc0
    _ ≤ |C| * logScale N ^ p * sc (b - 2 * eW) N :=
        mul_le_mul_of_nonneg_left hsc (mul_nonneg (abs_nonneg C) hLp)
    _ ≤ sc 0 N := h1
    _ = 1 := h00

/-! ### Standing facts of one application -/

lemma mxa_std {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (hN2 : 2 ≤ N) {x : mx_Par N} (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) (hhb : x.hh ≤ 1) :
    0 < sc eW N ∧ sc eW N ≤ 1 ∧ 0 ≤ x.vs ∧ 0 ≤ x.A0 ∧ 0 < x.bb ∧ 0 < x.hh ∧ 0 < x.D.ε ∧ 0 ≤ x.s2 ∧
      0 ≤ x.D.k ∧ (x.A.card : ℝ) ≤ x.D.k ∧ x.t ≤ 2 * sc eH N ∧ 0 < x.t ∧
      (∀ u ∈ Icc 0 x.t, ∀ i : Fin N, ‖x.D.γ u i‖ ≤ (N : ℝ) ^ 3) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hII := mxi_hh_facts N hN0 x.κ
  have hhpos : 0 < x.hh := hII.1
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hvs : 0 ≤ x.vs := by
    unfold mx_Par.vs
    split_ifs
    · exact inv_nonneg.mpr (by unfold Entries.Uc; exact mx_sc_nonneg _ N)
    · exact le_rfl
  have hWp : 0 < sc eW N := mx_sc_pos _ N hN0
  have hW1 : sc eW N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eW, eta])
  have hs2 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hε.le
  have hk0 : 0 ≤ x.D.k := by linarith [hx.data.pos.2.2.1]
  have htf : x.t ≤ x.D.tf := hx.pref.1.2.2.1
  have hbox : ∀ u ∈ Icc 0 x.t, ∀ i : Fin N, ‖x.D.γ u i‖ ≤ (N : ℝ) ^ 3 := by
    intro u hu i
    have h := hx.data.box i u ⟨hu.1, hu.2⟩
    rw [Real.rpow_natCast] at h
    exact h
  refine ⟨hWp, hW1, hvs, hII.2.1, hII.2.2, hhpos, hε, hs2, hk0, hx.data.card, ?_, hx.tpos, hbox⟩
  exact htf.trans hx.ready.physical.range.2

/-- Integrability of the exterior acceleration sum (`cp_int_acc` with an empty family of slabs). -/
lemma mxa_acc_int {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {x : mx_Par N} (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) :
    IntervalIntegrable (fun u => ∑ i ∈ x.B u, ‖Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i‖) volume 0 x.t := by
  have hζ : Cutoff ζ := hx.zeta ▸ hx.ready.physical.cut
  have hS : cp_Slabs x.D.ε 1 (1 / 100000) (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    ⟨⟨hx.data.pos.2.1, by norm_num, by norm_num, one_pos⟩, by simp, by simp⟩
  exact cp_int_acc ζ hζ x.pars x.A (x.H.entry x.D) x.D.γ x.t 0 (1 / 100000) 1 ∅ (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => ∅) (fun _ _ => fun _ => 0) (fun _ _ => fun _ => 0)
    hx.data.system hS hx.tpos.le (by intro m hm; simp at hm)

/-- The velocity derivative of the test applied to a vector `w`. -/
lemma mxa_gs1_apply (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (vs W hh A0 bb ε s2 : ℝ) (x v w : Pos),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    |fderiv ℝ (fun v' => mx_gs vs W M hh A0 bb ε s2 x v') v w| ≤
      C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * (W⁻¹) ^ 2 *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) * ‖w‖ := by
  obtain ⟨C, hC0, hC⟩ := mxa_gs1 M
  refine ⟨C, hC0, fun vs W hh A0 bb ε s2 x v w hW hW1 hvs hA hb hh0 hε hs2 => ?_⟩
  have h1 := (fderiv ℝ (fun v' => mx_gs vs W M hh A0 bb ε s2 x v') v).le_opNorm w
  have h2 := hC vs W hh A0 bb ε s2 x v hW hW1 hvs hA hb hh0 hε hs2
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg w))

/-- Monotonicity of a product of nonnegative factors. -/
lemma mxa_mul3 {a b P n c : ℝ} (hab : a ≤ b) (hP : 0 ≤ P) (hn : n ≤ c) (hb : 0 ≤ b) (hn0 : 0 ≤ n) :
    a * P * n ≤ b * P * c :=
  mul_le_mul (mul_le_mul_of_nonneg_right hab hP) hn hn0 (mul_nonneg hb hP)

end ChaosF.Proofs
