module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import ChaosF.Section3.Proofs.MxSym

/-! # Part F, Section 3: speed weight and width of the test (FILE MxG1A, prefix `mx_`)

`mx_Gam vs W M` is the rational speed weight `(1 + vs²(W²+‖v‖²))^(-M)`, a positive symbol at
scale `W`. `mx_pw hh A0 bb W` is the width `4(hh⁻² + X⁻²)^(-1/2)` with `X = A0 + bb·g`,
`g = ((1+‖v‖²)/(W²+‖v‖²))^(3/4)`. -/

@[expose] public section

namespace ChaosF.Proofs
open ChaosF MeasureTheory Set Classical Filter Topology


noncomputable def mx_Gam (vs W : ℝ) (M : ℕ) (v : Pos) : ℝ := ((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ M)⁻¹

lemma mx_Gam_pos {vs W : ℝ} (hW : 0 < W) (_hvs : 0 ≤ vs) (M : ℕ) (v : Pos) : 0 < mx_Gam vs W M v := by
  unfold mx_Gam
  have : 0 < (1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) := by positivity
  positivity

theorem mx_Gam_sym (M : ℕ) : ∃ C : ℝ, ∀ (vs W : ℝ), 0 < W → 0 ≤ vs → mx_Sym C W (mx_Gam vs W M) := by
  obtain ⟨K, hK⟩ := mx_Sym_rpow (-(M : ℝ)) (max 1 (2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1))
  refine ⟨K, fun vs W hW hvs => ?_⟩
  have h1 := mx_Sym_one_add (C := 2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1) (a := W)
    (F := fun v : Pos => W ^ 2 + ‖v‖ ^ 2) (k := vs ^ 2) (sq_nonneg vs) (mx_Sym_base hW)
  have h2 := hK W _ hW h1
  convert h2 using 1
  funext v
  unfold mx_Gam
  have hpos : 0 < 1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast]

theorem mx_Gam_decay {vs W : ℝ} {M : ℕ} (hW : 0 < W) (_hvs : 0 ≤ vs) (v : Pos) (_hv : 0 < vs * ‖v‖) :
    mx_Gam vs W M v ≤ (((vs * ‖v‖) ^ 2) ^ M)⁻¹ := by
  unfold mx_Gam
  have h0 : 0 < (vs * ‖v‖) ^ 2 := by positivity
  have hle : (vs * ‖v‖) ^ 2 ≤ 1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg W, sq_nonneg vs, mul_nonneg (sq_nonneg vs) (sq_nonneg W)]
  gcongr

theorem mx_Gam_deriv {vs W : ℝ} {M : ℕ} (hW : 0 < W) (hvs : 0 ≤ vs) (v : Pos) :
    ‖fderiv ℝ (mx_Gam vs W M) v‖ ≤ 2 * M * mx_Gam vs W M v * ‖v‖ / (W ^ 2 + ‖v‖ ^ 2) := by
  have hQ : HasFDerivAt (fun y : Pos => 1 + vs ^ 2 * (W ^ 2 + ‖y‖ ^ 2))
      (vs ^ 2 • (2 • innerSL ℝ v)) v :=
    (((hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_add (W ^ 2) |>.const_mul (vs ^ 2)).const_add 1
  have hQpos : 0 < 1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) := by positivity
  have hP := hQ.pow M
  have hI := (hasFDerivAt_inv (pow_ne_zero M hQpos.ne')).comp v hP
  have hfd : fderiv ℝ (mx_Gam vs W M) v = fderiv ℝ ((fun x : ℝ => x⁻¹) ∘ fun x : Pos => (1 + vs ^ 2 * (W ^ 2 + ‖x‖ ^ 2)) ^ M) v := rfl
  rw [hfd, hI.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (Nat.cast_nonneg M)) (mx_Gam_pos hW hvs M v).le) (norm_nonneg v))
    (by positivity)) fun h => ?_
  simp
  have hQpos' := hQpos
  rw [abs_of_pos hQpos']
  have hin : |inner ℝ v h| ≤ ‖v‖ * ‖h‖ := abs_real_inner_le_norm v h
  have hX : vs ^ 2 / (1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ≤ 1 / (W ^ 2 + ‖v‖ ^ 2) := by
    rw [div_le_div_iff₀ hQpos (by positivity)]; nlinarith
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    have e1 : (1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ k * (((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ (k + 1)) ^ 2)⁻¹
        = ((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ (k + 1))⁻¹ / (1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) := by
      rw [pow_succ]
      field_simp
      ring
    have hA : 0 < ((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ (k + 1))⁻¹ := inv_pos.mpr (pow_pos hQpos _)
    have hGam : mx_Gam vs W (k + 1) v = ((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ (k + 1))⁻¹ := rfl
    rw [hGam]
    push_cast
    calc ((k:ℝ) + 1) * (1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ k * (vs ^ 2 * (2 * (|inner ℝ v h| * (((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ (k + 1)) ^ 2)⁻¹)))
        = ((k:ℝ) + 1) * ((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ k * (((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ (k + 1)) ^ 2)⁻¹) * vs ^ 2 * (2 * |inner ℝ v h|) := by ring
      _ = ((k:ℝ) + 1) * (((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ (k + 1))⁻¹ / (1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2))) * vs ^ 2 * (2 * |inner ℝ v h|) := by rw [e1]
      _ = ((k:ℝ) + 1) * ((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ (k + 1))⁻¹ * (vs ^ 2 / (1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2))) * (2 * |inner ℝ v h|) := by ring
      _ ≤ ((k:ℝ) + 1) * ((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ (k + 1))⁻¹ * (1 / (W ^ 2 + ‖v‖ ^ 2)) * (2 * (‖v‖ * ‖h‖)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) (by linarith) (by positivity) (by positivity)
      _ = 2 * ((k:ℝ) + 1) * ((1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2)) ^ (k + 1))⁻¹ * ‖v‖ / (W ^ 2 + ‖v‖ ^ 2) * ‖h‖ := by ring



noncomputable def mx_pw (hh A0 bb W : ℝ) (v : Pos) : ℝ :=
  4 * (hh⁻¹ ^ 2 + ((A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹) ^ 2) ^ (-(1 / 2 : ℝ))

lemma mx_Sym_add_nonneg {C a k : ℝ} {F : Pos → ℝ} (hk : 0 ≤ k) (hF : mx_Sym C a F) :
    mx_Sym (max 1 C) a (fun v => k + F v) := by
  obtain ⟨hC, hFs, hFp, hFd⟩ := hF
  refine ⟨le_trans zero_le_one (le_max_left _ _), contDiff_const.add hFs, fun v => by
    have := hFp v; linarith, fun v m hm => ?_⟩
  have hFv := hFp v
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [norm_iteratedFDeriv_zero]
    simp only [pow_zero, inv_one, mul_one, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
    exact le_mul_of_one_le_left (by linarith) (le_max_left 1 C)
  · have hdiff : iteratedFDeriv ℝ m (fun v => k + F v) v = iteratedFDeriv ℝ m (fun v => F v + k) v := by
      congr 1; funext x; exact add_comm _ _
    rw [hdiff, iteratedFDeriv_add_const (by omega)]
    have h1 := hFd v m hm
    have hpos : 0 ≤ (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by positivity
    calc ‖iteratedFDeriv ℝ m F v‖ ≤ C * F v * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := h1
      _ ≤ max 1 C * (k + F v) * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ hpos
        have : C * F v ≤ max 1 C * F v := mul_le_mul_of_nonneg_right (le_max_right _ _) hFv.le
        nlinarith [le_max_left 1 C]

lemma mx_rpow_half {S : ℝ} (hS : 0 < S) : S ^ (-(1 / 2 : ℝ)) = (√S)⁻¹ := by
  rw [Real.rpow_neg hS.le, Real.sqrt_eq_rpow]

lemma mx_pw_form (hh A0 bb W : ℝ) (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W) (hh0 : 0 < hh) (v : Pos) :
    mx_pw hh A0 bb W v = 4 * (√(hh⁻¹ ^ 2 + ((A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹) ^ 2))⁻¹ := by
  unfold mx_pw
  have hX : 0 < A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4) := by positivity
  have hS : 0 < hh⁻¹ ^ 2 + ((A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹) ^ 2 := by positivity
  rw [mx_rpow_half hS]

theorem mx_pw_sym : ∃ C : ℝ, ∀ {hh A0 bb W : ℝ}, 0 < W → W ≤ 1 → 0 ≤ A0 → 0 < bb → 0 < hh →
    mx_Sym C W (mx_pw hh A0 bb W) := by
  obtain ⟨K1, hK1⟩ := mx_Sym_rpow (-1) (2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1)
  obtain ⟨K2, hG⟩ := mx_Sym_rpow ((3 : ℝ) / 4) (max 1 K1)
  obtain ⟨K3, hY⟩ := mx_Sym_rpow (-1) (max 1 (8 * 1 * K2))
  obtain ⟨K4, hS2⟩ := mx_Sym_rpow (-(1 / 2 : ℝ)) (1 + 8 * K3 * K3)
  refine ⟨8 * 1 * K4, fun {hh A0 bb W} hW hW1 hA hb hh0 => ?_⟩
  have hQ := hK1 W _ hW (mx_Sym_base hW)
  have hR := mx_Sym_one_add (k := 1 - W ^ 2) (by nlinarith) hQ
  have hG' := hG W _ hW hR
  have hX0 := mx_Sym_mul (a := W) hW (mx_Sym_const (a := W) (k := bb) hb) hG'
  have hX := mx_Sym_add_nonneg (a := W) hA hX0
  have hY' := hY W _ hW hX
  have hYY := mx_Sym_mul (a := W) hW hY' hY'
  have hS1 := mx_Sym_add (a := W) hW (mx_Sym_const (a := W) (k := hh⁻¹ ^ 2) (by positivity)) hYY
  have hS2' := hS2 W _ hW hS1
  have hfin := mx_Sym_mul (a := W) hW (mx_Sym_const (a := W) (k := (4 : ℝ)) (by norm_num)) hS2'
  convert hfin using 1
  funext v
  unfold mx_pw
  have hQp : 0 < W ^ 2 + ‖v‖ ^ 2 := by positivity
  have hRv : 1 + (1 - W ^ 2) * (W ^ 2 + ‖v‖ ^ 2) ^ (-1 : ℝ) = (1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2) := by
    rw [Real.rpow_neg_one]; field_simp; ring
  rw [← hRv]
  simp only [Real.rpow_neg_one, sq]

lemma mx_pw_le_hh {hh A0 bb W : ℝ} (hh0 : 0 < hh) (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W) (v : Pos) :
    mx_pw hh A0 bb W v ≤ 4 * hh := by
  rw [mx_pw_form hh A0 bb W hA hb hW hh0 v]
  have hX : 0 < A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4) := by positivity
  have h1 : hh⁻¹ ≤ √(hh⁻¹ ^ 2 + ((A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹) ^ 2) := by
    calc hh⁻¹ = √((hh⁻¹) ^ 2) := (Real.sqrt_sq (inv_nonneg.2 hh0.le)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : (√(hh⁻¹ ^ 2 + ((A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹) ^ 2))⁻¹ ≤ hh := by
    calc _ ≤ (hh⁻¹)⁻¹ := inv_anti₀ (by positivity) h1
      _ = hh := inv_inv hh
  linarith


end ChaosF.Proofs
