module

public import ChaosF.Section3.Proofs.MxG2A

/-! # Part F, Section 3: the additional test, part A2a (FILE MxG2A2a, prefix `mx_`)

Helpers for k1 and k2: the Leibniz rule for scalar times vector, derivatives of `√c`, of
`inner a (E ·)`, `Γ ≤ 1`, `c_W ≤ c_{Wr}`, `χ ≤ 1(‖v‖ ≤ 2W)`; the first derivative of `χΓ`
(`mx_chiG_fderiv`); and k1 (`mx_E2_bound`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Leibniz rule for a scalar times a vector, in the form of `mx_leib_bound`. -/
lemma mx_smul_leib {f : Pos → ℝ} {g : Pos → Pos} {v : Pos} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {r A B : ℝ} (hr : 0 ≤ r)
    (hfb : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i f v‖ ≤ A * r ^ i)
    (hgb : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j g v‖ ≤ B * r ^ (j + 1)) (m : ℕ) (hm : m ≤ 3) :
    ‖iteratedFDeriv ℝ m (fun y => f y • g y) v‖ ≤ 8 * |A| * |B| * r ^ (m + 1) := by
  have hL := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) hf hg v (n := m) (by exact_mod_cast le_top)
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

/-- Derivatives of `√(c_W)` of order `≤ 3`: `‖D^m √c_W‖ ≤ K √c_W^{m+1}`. -/
theorem mx_sqrtc_iter : ∃ K : ℝ, ∀ (W : ℝ) (v : Pos) (m : ℕ), 0 < W → m ≤ 3 →
    ‖iteratedFDeriv ℝ m (fun y => √(mx_c W y)) v‖ ≤ K * √(mx_c W v) ^ (m + 1) := by
  obtain ⟨K1, hK1⟩ := mx_Sym_rpow (-1) (2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1)
  obtain ⟨K2, hK2⟩ := mx_Sym_rpow (1 / 2) K1
  refine ⟨K2, fun W v m hW hm => ?_⟩
  have hc : mx_Sym K1 W (mx_c W) := by
    have e : mx_c W = fun v : Pos => (W ^ 2 + ‖v‖ ^ 2) ^ (-1 : ℝ) :=
      funext fun v => by unfold mx_c; rw [Real.rpow_neg_one]
    rw [e]
    exact hK1 W _ hW (mx_Sym_base hW)
  have hc' := hK2 W (mx_c W) hW hc
  have hs : 0 < √(W ^ 2 + ‖v‖ ^ 2) := mx_scale_pos hW v
  have hsq : √(mx_c W v) = (√(W ^ 2 + ‖v‖ ^ 2))⁻¹ := by
    unfold mx_c; rw [Real.sqrt_inv]
  calc ‖iteratedFDeriv ℝ m (fun y => √(mx_c W y)) v‖
      = ‖iteratedFDeriv ℝ m (fun y => mx_c W y ^ (1 / 2 : ℝ)) v‖ := by
        simp only [Real.sqrt_eq_rpow]
    _ ≤ K2 * mx_c W v ^ (1 / 2 : ℝ) * (√(W ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := hc'.2.2.2 v m hm
    _ = K2 * √(mx_c W v) * (√(W ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by rw [← Real.sqrt_eq_rpow]
    _ = K2 * √(mx_c W v) ^ (m + 1) := by
        rw [hsq, pow_succ, inv_pow]; ring

/-- Derivatives of `v ↦ inner a (E v)` through the bound on `E`. -/
lemma mx_ginner_iter {E : Pos → Pos} (a : Pos) (hE : ContDiff ℝ (⊤ : ℕ∞) E) (v : Pos) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => inner ℝ a (E y)) v‖ ≤ ‖a‖ * ‖iteratedFDeriv ℝ j E v‖ := by
  have hcomp : (fun y => inner ℝ a (E y)) = (innerSL ℝ a) ∘ E := rfl
  rw [hcomp]
  have h1 := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (innerSL ℝ a)
    (hE.contDiffAt (x := v)) (n := j) (by exact_mod_cast le_top)
  rwa [innerSL_apply_norm] at h1

lemma mx_Gam_le_one {vs W : ℝ} (hvs : 0 ≤ vs) (M : ℕ) (v : Pos) : mx_Gam vs W M v ≤ 1 := by
  unfold mx_Gam
  have h : (1 : ℝ) ≤ 1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) := by
    have := mul_nonneg (sq_nonneg vs) (by positivity : (0 : ℝ) ≤ W ^ 2 + ‖v‖ ^ 2)
    linarith
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h)

lemma mx_c_le_of {W Wr : ℝ} (hWr : 0 < Wr) (hWWr : Wr ≤ W) (v : Pos) :
    mx_c W v ≤ mx_c Wr v := by
  unfold mx_c
  exact inv_anti₀ (by positivity) (by nlinarith)

lemma mx_chi_le_ind (W : ℝ) (hW : 0 < W) (v : Pos) :
    mx_chi W v ≤ (if ‖v‖ ≤ 2 * W then 1 else 0) := by
  by_cases hc : ‖v‖ ≤ 2 * W
  · rw [if_pos hc]; exact mx_h_le_one _
  · rw [if_neg hc]
    have hgt : (4 : ℝ) ≤ ‖v‖ ^ 2 / W ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [not_le.1 hc, norm_nonneg v]
    exact le_of_eq (mx_h_zero hgt)

/-- The first derivative of `χΓ`: `‖D(χΓ) v‖ ≤ C Γ ‖v‖ c_{Wr}(v) 1(‖v‖ ≤ 2W)`. -/
theorem mx_chiG_fderiv (M : ℕ) : ∃ C : ℝ, ∀ (vs W Wr : ℝ) (v : Pos), 0 < W → 0 < Wr → Wr ≤ W →
    0 ≤ vs → ‖fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v‖ ≤
      C * mx_Gam vs W M v * ‖v‖ * mx_c Wr v * (if ‖v‖ ≤ 2 * W then 1 else 0) := by
  obtain ⟨Kd, hKd⟩ := mx_dh_bound
  obtain ⟨CΓ, hΓs⟩ := mx_Gam_sym M
  refine ⟨2 * M + 10 * |Kd|, fun vs W Wr v hW hWr hWWr hvs => ?_⟩
  have hdh : ∀ y : ℝ, ‖deriv mx_h y‖ ≤ |Kd| := fun y => by
    have h := hKd 0 (by norm_num) y
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (le_abs_self _)
  have hΓc : ContDiff ℝ (⊤ : ℕ∞) (mx_Gam vs W M) := (hΓs vs W hW hvs).2.1
  have hΓd : DifferentiableAt ℝ (mx_Gam vs W M) v := hΓc.differentiable (by simp) v
  have hΓ0 : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hs : HasFDerivAt (fun y : Pos => ‖y‖ ^ 2 / W ^ 2) ((W ^ 2)⁻¹ • (2 • innerSL ℝ v)) v := by
    have h := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul ((W ^ 2)⁻¹)
    convert h using 1
    funext y; ring
  have hχd : HasFDerivAt (mx_chi W)
      (deriv mx_h (‖v‖ ^ 2 / W ^ 2) • ((W ^ 2)⁻¹ • (2 • innerSL ℝ v))) v := by
    have hh : HasDerivAt mx_h (deriv mx_h (‖v‖ ^ 2 / W ^ 2)) (‖v‖ ^ 2 / W ^ 2) :=
      ((mx_h_contDiff.differentiable (by simp)) _).hasDerivAt
    exact hh.comp_hasFDerivAt v hs
  have hχd' : DifferentiableAt ℝ (mx_chi W) v := hχd.differentiableAt
  have hprod : fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v =
      mx_chi W v • fderiv ℝ (mx_Gam vs W M) v + mx_Gam vs W M v • fderiv ℝ (mx_chi W) v :=
    fderiv_mul hχd' hΓd
  rw [hprod, hχd.fderiv]
  by_cases hv : ‖v‖ ≤ 2 * W
  · rw [if_pos hv, mul_one]
    have hχle : mx_chi W v ≤ 1 := mx_h_le_one _
    have hχ0 : 0 ≤ mx_chi W v := mx_h_nonneg _
    have hDΓ : ‖fderiv ℝ (mx_Gam vs W M) v‖ ≤ 2 * M * mx_Gam vs W M v * ‖v‖ * mx_c Wr v := by
      have h := mx_Gam_deriv (M := M) hW hvs v
      have hcr' : (W ^ 2 + ‖v‖ ^ 2)⁻¹ ≤ mx_c Wr v := by
        unfold mx_c
        exact inv_anti₀ (by positivity) (by nlinarith)
      calc ‖fderiv ℝ (mx_Gam vs W M) v‖
          ≤ 2 * M * mx_Gam vs W M v * ‖v‖ / (W ^ 2 + ‖v‖ ^ 2) := h
        _ = 2 * M * mx_Gam vs W M v * ‖v‖ * (W ^ 2 + ‖v‖ ^ 2)⁻¹ := by ring
        _ ≤ 2 * M * mx_Gam vs W M v * ‖v‖ * mx_c Wr v :=
            mul_le_mul_of_nonneg_left hcr' (by positivity)
    have hW5 : (W ^ 2)⁻¹ ≤ 5 * mx_c Wr v := by
      have h5 : Wr ^ 2 + ‖v‖ ^ 2 ≤ 5 * W ^ 2 := by
        nlinarith [norm_nonneg v, mul_le_mul hv hv (norm_nonneg v) (by positivity)]
      have h5' : (5 * W ^ 2)⁻¹ ≤ (Wr ^ 2 + ‖v‖ ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) h5
      unfold mx_c
      calc (W ^ 2)⁻¹ = 5 * (5 * W ^ 2)⁻¹ := by field_simp
        _ ≤ 5 * (Wr ^ 2 + ‖v‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h5' (by norm_num)
    have hDχ : ‖deriv mx_h (‖v‖ ^ 2 / W ^ 2) • ((W ^ 2)⁻¹ • (2 • innerSL ℝ v))‖ ≤
        10 * |Kd| * ‖v‖ * mx_c Wr v := by
      have hL : ‖(2 : ℕ) • innerSL ℝ v‖ = 2 * ‖v‖ := by
        rw [RCLike.norm_nsmul (K := ℝ), innerSL_apply_norm, nsmul_eq_mul]; norm_num
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (W ^ 2)⁻¹), hL]
      have hd := hdh (‖v‖ ^ 2 / W ^ 2)
      calc ‖deriv mx_h (‖v‖ ^ 2 / W ^ 2)‖ * ((W ^ 2)⁻¹ * (2 * ‖v‖))
          ≤ |Kd| * ((5 * mx_c Wr v) * (2 * ‖v‖)) :=
            mul_le_mul hd (mul_le_mul_of_nonneg_right hW5 (by positivity)) (by positivity)
              (abs_nonneg _)
        _ = 10 * |Kd| * ‖v‖ * mx_c Wr v := by ring
    calc ‖mx_chi W v • fderiv ℝ (mx_Gam vs W M) v +
          mx_Gam vs W M v • (deriv mx_h (‖v‖ ^ 2 / W ^ 2) • ((W ^ 2)⁻¹ • (2 • innerSL ℝ v)))‖
        ≤ ‖mx_chi W v • fderiv ℝ (mx_Gam vs W M) v‖ +
          ‖mx_Gam vs W M v • (deriv mx_h (‖v‖ ^ 2 / W ^ 2) • ((W ^ 2)⁻¹ • (2 • innerSL ℝ v)))‖ :=
          norm_add_le _ _
      _ = mx_chi W v * ‖fderiv ℝ (mx_Gam vs W M) v‖ +
          mx_Gam vs W M v * ‖deriv mx_h (‖v‖ ^ 2 / W ^ 2) • ((W ^ 2)⁻¹ • (2 • innerSL ℝ v))‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hχ0, Real.norm_of_nonneg hΓ0.le]
      _ ≤ 2 * M * mx_Gam vs W M v * ‖v‖ * mx_c Wr v +
          mx_Gam vs W M v * (10 * |Kd| * ‖v‖ * mx_c Wr v) :=
          add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hχle).trans hDΓ)
            (mul_le_mul_of_nonneg_left hDχ hΓ0.le)
      _ = (2 * M + 10 * |Kd|) * mx_Gam vs W M v * ‖v‖ * mx_c Wr v := by ring
  · rw [if_neg hv, mul_zero]
    have hχz : mx_chi W v = 0 :=
      le_antisymm (by have h := mx_chi_le_ind W hW v; rw [if_neg hv] at h; exact h)
        (mx_h_nonneg _)
    have hs4 : (4 : ℝ) < ‖v‖ ^ 2 / W ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [not_le.1 hv, norm_nonneg v]
    have hdz : deriv mx_h (‖v‖ ^ 2 / W ^ 2) = 0 := mx_deriv_zero_of (Or.inr hs4)
    rw [hχz, hdz]
    simp

/-- k1: `‖D^m E2 v‖ ≤ C Γ √c_{Wr}^{m+1} 1(‖v‖ ≤ 2W)`. -/
theorem mx_E2_bound (M : ℕ) : ∃ C : ℝ, ∀ (vs W Wr : ℝ) (v : Pos), 0 < W → 0 < Wr → Wr ≤ W →
    0 ≤ vs → ∀ m : ℕ, m ≤ 3 → ‖iteratedFDeriv ℝ m (mx_E2 vs W Wr M) v‖ ≤
      C * mx_Gam vs W M v * √(mx_c Wr v) ^ (m + 1) * (if ‖v‖ ≤ 2 * W then 1 else 0) := by
  obtain ⟨Cχ, hCχ⟩ := mx_chiG_bound M
  obtain ⟨CE, hCE⟩ := mx_E_bound M
  obtain ⟨CΓ, hΓs⟩ := mx_Gam_sym M
  refine ⟨16 * |Cχ| * |CE|, fun vs W Wr v hW hWr hWWr hvs m hm => ?_⟩
  have hΓ0 : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hr : 0 ≤ √(mx_c Wr v) := Real.sqrt_nonneg _
  have hcle : √(mx_c W v) ≤ √(mx_c Wr v) := Real.sqrt_le_sqrt (mx_c_le_of hWr hWWr v)
  have hJ : ∀ a : ℝ, 0 < a → ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (mx_J a) v‖ ≤ |CE| * √(mx_c a v) ^ (j + 1) := by
    intro a ha j hj
    have hE0 : mx_E 0 a M = mx_J a := by
      funext y; simp [mx_E, mx_Gam]
    have h := hCE 0 a v ha le_rfl j hj
    rw [hE0] at h
    have hG : mx_Gam 0 a M v = 1 := by simp [mx_Gam]
    rw [hG, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self CE) (pow_nonneg (Real.sqrt_nonneg _) _))
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun y => mx_chi W y * mx_Gam vs W M y) :=
    (mx_h_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)).mul (hΓs vs W hW hvs).2.1
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun y => mx_J Wr y - mx_J W y) :=
    (mx_J_contDiff hWr.ne').sub (mx_J_contDiff hW.ne')
  have hfb : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i (fun y => mx_chi W y * mx_Gam vs W M y) v‖ ≤
      (Cχ * mx_Gam vs W M v * (if ‖v‖ ≤ 2 * W then 1 else 0)) * √(mx_c Wr v) ^ i := by
    intro i hi
    exact le_of_le_of_eq (hCχ vs W Wr v hW hWr hWWr hvs i hi) (by ring)
  have hgb : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => mx_J Wr y - mx_J W y) v‖ ≤
      (2 * |CE|) * √(mx_c Wr v) ^ (j + 1) := by
    intro j hj
    have hsub : (fun y => mx_J Wr y - mx_J W y) = mx_J Wr - mx_J W := rfl
    have hsd := iteratedFDeriv_sub_apply (i := j) (f := mx_J Wr) (g := mx_J W)
      (x := v) (((mx_J_contDiff hWr.ne').contDiffAt (x := v)).of_le (by exact_mod_cast le_top))
      (((mx_J_contDiff hW.ne').contDiffAt (x := v)).of_le (by exact_mod_cast le_top))
    rw [hsub, hsd]
    have h1 := norm_sub_le (iteratedFDeriv ℝ j (mx_J Wr) v) (iteratedFDeriv ℝ j (mx_J W) v)
    have h2 := hJ Wr hWr j hj
    have h3 := hJ W hW j hj
    have h4 : |CE| * √(mx_c W v) ^ (j + 1) ≤ |CE| * √(mx_c Wr v) ^ (j + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hcle _) (abs_nonneg _)
    calc _ ≤ _ := h1
      _ ≤ _ := add_le_add h2 (h3.trans h4)
      _ = _ := by ring
  have hmain := mx_smul_leib (f := fun y => mx_chi W y * mx_Gam vs W M y)
    (g := fun y => mx_J Wr y - mx_J W y) (v := v) hf hg hr hfb hgb m hm
  have ht0 : (0 : ℝ) ≤ (if ‖v‖ ≤ 2 * W then 1 else 0) := by split_ifs <;> norm_num
  have hA : |Cχ * mx_Gam vs W M v * (if ‖v‖ ≤ 2 * W then 1 else 0)| =
      |Cχ| * mx_Gam vs W M v * (if ‖v‖ ≤ 2 * W then 1 else 0) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hΓ0.le, abs_of_nonneg ht0]
  have hB : abs (2 * |CE|) = 2 * |CE| := abs_of_nonneg (by positivity)
  show ‖iteratedFDeriv ℝ m (fun y => (mx_chi W y * mx_Gam vs W M y) •
    (mx_J Wr y - mx_J W y)) v‖ ≤ _
  refine hmain.trans (le_of_eq ?_)
  rw [hA, hB]
  ring

end ChaosF.Proofs
