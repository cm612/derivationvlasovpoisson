module

public import CoulombCutoff.Setting.Data
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CoulombCutoff.Long.S1Intro.DataCriterionAux

/-!
# A sufficient condition for `eq:data` without `W` (rev3 §1.2)

Realises the "Another sufficient condition, which does not involve `W`" of rev3 (L146-165; node B.1.7,
R3.1.2, Q5, Q6): if `f_in ≲ ⟨v⟩^{-n}`, `f_in^{1-d₀} ∈ L¹` and `f_in^s ∈ C_b^{1,α}` (`0 < s, α < 1`) for some
`n > 3` and `0 < d₀ < 1`, then `eq:data` holds: choose `0 < d < min(d₀, 1 - 3/n)` and
`W := c exp(-⟨·⟩) * f_in^{1-d}` normalised to mass one; the first line of `eq:data` holds with
`n(1-d)`; `f_in ≥ f_in(z)/2` on a ball of radius `c' f_in(z)^{d/12}` gives `W ≳ f_in^{1-d/2}`; the chain
rule on `(f_in^δ)^{s/δ}` with `2δ < ds/2` bounds the `C^{1,α}` norm of `f_in^s` and one divides by `W^s`.
Also the final remark "By Hölder, any positive phase moment suffices for the integrability of
`f_in^{1-d₀}` for some `d₀ > 0`" (L163-164).

Lean form:
* `isLongDatum_of_decay_holder`: for a nonnegative probability density `f_in` with the three
  hypotheses there are `d ∈ (0, min(d₀, 1 - 3/n))` and a reference density `W` such that
  `IsLongDatum W (n(1-d)) f_in`. The hypotheses `f_in^s ∈ C_b^{1,α}` are stated as in
  `IsLongDatum.holder` (`C¹`, bounded with bounded derivative, `α`-Hölder derivative);
* `integrable_rpow_of_moment`: if `∫ ⟨z⟩^q f_in < ∞` for some `q > 0` then `f_in^{1-d₀}` is integrable
  for some `d₀ ∈ (0, 1)` (extra claim, not a numbered node).

Differs from the paper: the explicit choice of `W` is not part of the statement (`W` is
existential; Q5: the convolution `exp(-⟨·⟩) * f_in^{1-d}` is on `ℝ⁶`), the exponent `n(1-d)` is kept.

Main declarations: `isLongDatum_of_decay_holder`, `integrable_rpow_of_moment`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A decay bound `f ≤ C₀ ⟨z⟩^{-n}` transfers to `f^{1-d} ≤ C ⟨z⟩^{-n(1-d)}` (B.1.7 helper). -/
lemma rpow_decay_pow {fin : Phase → ℝ} {n d C0 : ℝ} (hnn : ∀ z, 0 ≤ fin z) (hd1 : 0 ≤ 1 - d)
    (hC : ∀ z, fin z ≤ C0 * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, fin z ^ (1 - d) ≤ C * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-(n * (1 - d))) := by
  refine ⟨max C0 0 ^ (1 - d), Real.rpow_nonneg (le_max_right _ _) _, fun z => ?_⟩
  have ht0 : 0 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) := Real.sqrt_nonneg _
  have hpow : 0 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) := Real.rpow_nonneg ht0 _
  have hf1 : fin z ≤ max C0 0 * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n) :=
    (hC z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  calc fin z ^ (1 - d) ≤ (max C0 0 * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n)) ^ (1 - d) :=
        Real.rpow_le_rpow (hnn z) hf1 hd1
    _ = max C0 0 ^ (1 - d) * (Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n)) ^ (1 - d) :=
        Real.mul_rpow (le_max_right _ _) hpow
    _ = max C0 0 ^ (1 - d) * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-(n * (1 - d))) := by
        rw [← Real.rpow_mul ht0, neg_mul]

/-- Continuity and boundedness of `f_in` from its `1/2`-power being `C¹` with bounded values
(B.1.7 helper). -/
lemma fin_cont_bdd {fin : Phase → ℝ} (hnn : ∀ z, 0 ≤ fin z)
    (hC : ContDiff ℝ 1 (fun z => fin z ^ (1 / 2 : ℝ)))
    (hb : ∃ C : ℝ, ∀ z, |fin z ^ (1 / 2 : ℝ)| ≤ C) :
    Continuous fin ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z, fin z ≤ M := by
  have hsq : ∀ z, fin z = (fin z ^ (1 / 2 : ℝ)) ^ 2 := fun z => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn z)]
    norm_num
  constructor
  · have hf : fin = fun z => (fin z ^ (1 / 2 : ℝ)) ^ 2 := funext hsq
    rw [hf]
    exact hC.continuous.pow 2
  · obtain ⟨C, hC'⟩ := hb
    refine ⟨C ^ 2, sq_nonneg C |> fun _ => by
      have := hC' 0
      nlinarith [abs_nonneg (fin 0 ^ (1 / 2 : ℝ))], fun z => ?_⟩
    rw [hsq z]
    calc (fin z ^ (1 / 2 : ℝ)) ^ 2 = |fin z ^ (1 / 2 : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hC' z) 2

/-- **Sufficient condition for `eq:data`** (rev3 L146-165, R3.1.2; B.1.7). -/
theorem isLongDatum_of_decay_holder {n d₀ : ℝ} (hn : 3 < n) (hd₀ : 0 < d₀) (hd₀' : d₀ < 1)
    {fin : Phase → ℝ} (hnn : ∀ z, 0 ≤ fin z) (hint : Integrable fin) (h1 : ∫ z, fin z = 1)
    (hdecay : ∃ C : ℝ, ∀ z, fin z ≤ C * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n))
    (hL1 : Integrable (fun z => fin z ^ (1 - d₀)))
    (hholder : ∀ s : ℝ, 0 < s → s < 1 → ∀ α : NNReal, 0 < α → (α : ℝ) < 1 →
      ContDiff ℝ 1 (fun z => fin z ^ s) ∧
      (∃ C : ℝ, ∀ z, |fin z ^ s| ≤ C ∧ ‖fderiv ℝ (fun z => fin z ^ s) z‖ ≤ C) ∧
      ∃ C : NNReal, HolderWith C α (fderiv ℝ (fun z => fin z ^ s))) :
    ∃ d : ℝ, 0 < d ∧ d < min d₀ (1 - 3 / n) ∧ ∃ W : Phase → ℝ, IsLongDatum W (n * (1 - d)) fin := by
  -- the choice of `d` and basic facts on `d`
  have hn0 : 0 < n := by linarith
  have h3n : 3 / n < 1 := by rw [div_lt_one hn0]; linarith
  have hmin_pos : 0 < min d₀ (1 - 3 / n) := lt_min hd₀ (by linarith)
  have hd : 0 < min d₀ (1 - 3 / n) / 2 := half_pos hmin_pos
  have hdlt : min d₀ (1 - 3 / n) / 2 < min d₀ (1 - 3 / n) := half_lt_self hmin_pos
  set d : ℝ := min d₀ (1 - 3 / n) / 2 with hd_def
  have hdd₀ : d < d₀ := lt_of_lt_of_le hdlt (min_le_left _ _)
  have hd1 : d ≤ 1 := by linarith
  refine ⟨d, hd, hdlt, ?_⟩
  -- continuity and boundedness of `f_in` (exponent `1/2`)
  obtain ⟨hC12, ⟨Cb, hCb⟩, -⟩ := hholder (1 / 2) (by norm_num) (by norm_num) (1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨hfc, M, hM0, hM⟩ := fin_cont_bdd hnn hC12 ⟨Cb, fun z => (hCb z).1⟩
  have hd1' : 0 < 1 - d := by linarith
  -- the density `G = fin^{1-d}` is continuous and integrable
  have hG0 : ∀ y, 0 ≤ fin y ^ (1 - d) := fun y => Real.rpow_nonneg (hnn y) _
  have hGc : Continuous (fun y => fin y ^ (1 - d)) :=
    hfc.rpow_const (fun _ => Or.inr hd1'.le)
  have hGi : Integrable (fun y => fin y ^ (1 - d)) := by
    refine Integrable.mono' (hL1.const_mul (M ^ (d₀ - d))) hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 y)]
    have hsplit : fin y ^ (1 - d) = fin y ^ (1 - d₀) * fin y ^ (d₀ - d) := by
      rw [← Real.rpow_add' (hnn y) (by linarith : (0 : ℝ) < (1 - d₀) + (d₀ - d)).ne']
      congr 1
      ring
    rw [hsplit]
    calc fin y ^ (1 - d₀) * fin y ^ (d₀ - d)
        ≤ fin y ^ (1 - d₀) * M ^ (d₀ - d) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hnn y) (hM y) (by linarith))
            (Real.rpow_nonneg (hnn y) _)
      _ = M ^ (d₀ - d) * fin y ^ (1 - d₀) := by ring
  have hm : (3 : ℝ) < n + 4 := by linarith
  -- positivity of `fin` somewhere (from `∫ fin = 1`)
  obtain ⟨y0, hy0⟩ : ∃ y0, 0 < fin y0 := by
    by_contra hcon
    push Not at hcon
    have hzero : fin = fun _ => 0 := funext fun y => le_antisymm (hcon y) (hnn y)
    have h0 : ∫ z, fin z = 0 := by rw [hzero]; simp
    linarith
  have hGy0 : 0 < fin y0 ^ (1 - d) := Real.rpow_pos_of_pos hy0 _
  have hW0pos : ∀ z, 0 < dcConv (n + 4) (fun y => fin y ^ (1 - d)) z :=
    fun z => dcConv_pos hm hGc hG0 hGi hGy0 z
  have hW0i : Integrable (dcConv (n + 4) (fun y => fin y ^ (1 - d))) :=
    dcConv_integrable hm hGi
  have hI : 0 < ∫ z, dcConv (n + 4) (fun y => fin y ^ (1 - d)) z := by
    rw [integral_pos_iff_support_of_nonneg (fun z => (hW0pos z).le) hW0i]
    have hsupp : Function.support (dcConv (n + 4) (fun y => fin y ^ (1 - d))) = Set.univ :=
      Set.eq_univ_of_forall fun z => (hW0pos z).ne'
    rw [hsupp]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  have hIinv : 0 < (∫ z, dcConv (n + 4) (fun y => fin y ^ (1 - d)) z)⁻¹ := inv_pos.mpr hI
  -- lower bound `W ≳ fin^{1-d/2}`
  obtain ⟨hCLc, ⟨CL, hCLb⟩, -⟩ := hholder (d / 12) (div_pos hd (by norm_num))
    (by linarith) (1 / 2) (by norm_num) (by norm_num)
  have hfL : ∀ y z : Phase, |fin y ^ (d / 12) - fin z ^ (d / 12)| ≤ max CL 0 * ‖y - z‖ := by
    intro y z
    have hlip := lip_of_fderiv_bound (f := fun y => fin y ^ (d / 12)) (C := max CL 0)
      (fun x => hCLc.differentiable (by norm_num) x)
      (fun x => ((hCLb x).2).trans (le_max_left _ _)) y z
    rw [Real.norm_eq_abs, dist_eq_norm] at hlip
    exact hlip
  obtain ⟨c0, hc0, hc0low⟩ := dcConv_lower_bound (f := fin) (m := n + 4) (s := d / 12)
    (a := 1 - d) (L := max CL 0) (M := M) hm (div_pos hd (by norm_num)) hd1' (le_max_right _ _)
    hM0 hnn hM hfL hGi
  have hexp : (1 - d) + 6 * (d / 12) = 1 - d / 2 := by ring
  simp only [hexp] at hc0low
  have hκ : 0 < (∫ z, dcConv (n + 4) (fun y => fin y ^ (1 - d)) z)⁻¹ * c0 := mul_pos hIinv hc0
  have hWlow : ∀ z, ((∫ z, dcConv (n + 4) (fun y => fin y ^ (1 - d)) z)⁻¹ * c0) *
      fin z ^ (1 - d / 2) ≤
      (∫ z, dcConv (n + 4) (fun y => fin y ^ (1 - d)) z)⁻¹ *
        dcConv (n + 4) (fun y => fin y ^ (1 - d)) z := fun z => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc0low z) hIinv.le
  have hn_gt : 3 < n * (1 - d) := by
    have h3 : 3 / n < 1 - d := by
      have : d < 1 - 3 / n := lt_of_lt_of_le hdlt (min_le_right _ _)
      linarith
    rw [div_lt_iff₀ hn0] at h3
    linarith [mul_comm n (1 - d)]
  have hn'0 : 0 ≤ n * (1 - d) := by nlinarith
  have hlt : n * (1 - d) + 6 < 2 * (n + 4) := by nlinarith
  -- the reference density `W = I⁻¹ * ∫ ...` (B.1.7 normalisation)
  set I : ℝ := ∫ z, dcConv (n + 4) (fun y => fin y ^ (1 - d)) z with hIdef
  have hIinv' : 0 < I⁻¹ := hIinv
  obtain ⟨W, hWdef⟩ : ∃ W : Phase → ℝ,
      W = fun z => I⁻¹ * dcConv (n + 4) (fun y => fin y ^ (1 - d)) z := ⟨_, rfl⟩
  have hWz : ∀ z, W z = I⁻¹ * dcConv (n + 4) (fun y => fin y ^ (1 - d)) z :=
    fun z => by rw [hWdef]
  have hW0C : ContDiff ℝ 2 (dcConv (n + 4) (fun y => fin y ^ (1 - d))) :=
    dcConv_contDiff hm hGc hG0 hGi
  have hWC : ContDiff ℝ 2 W := by
    rw [hWdef]
    exact contDiff_const.mul hW0C
  have hWpos : ∀ z, 0 < W z := fun z => by rw [hWz z]; exact mul_pos hIinv (hW0pos z)
  have hWd1 : ∀ z, fderiv ℝ W z =
      I⁻¹ • fderiv ℝ (dcConv (n + 4) (fun y => fin y ^ (1 - d))) z := by
    intro z
    rw [hWdef]
    exact fderiv_const_mul ((hW0C.differentiable (by norm_num)) z) I⁻¹
  have hWd2 : ∀ z, fderiv ℝ (fderiv ℝ W) z =
      I⁻¹ • fderiv ℝ (fderiv ℝ (dcConv (n + 4) (fun y => fin y ^ (1 - d)))) z := by
    intro z
    have h1 : fderiv ℝ W = fun y =>
        I⁻¹ • fderiv ℝ (dcConv (n + 4) (fun y => fin y ^ (1 - d))) y := funext hWd1
    rw [h1]
    have hd2 : DifferentiableAt ℝ
        (fderiv ℝ (dcConv (n + 4) (fun y => fin y ^ (1 - d)))) z :=
      ((hW0C.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
    exact fderiv_const_smul hd2 I⁻¹
  have hWCb : ∀ z, ‖fderiv ℝ W z‖ ≤ 2 * (n + 4) * W z := by
    intro z
    rw [hWd1 z]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg hIinv'.le, hWz z]
    have h := dcConv_fderiv_norm hm hGc hG0 hGi z
    calc I⁻¹ * ‖fderiv ℝ (dcConv (n + 4) (fun y => fin y ^ (1 - d))) z‖
        ≤ I⁻¹ * (2 * (n + 4) * dcConv (n + 4) (fun y => fin y ^ (1 - d)) z) :=
          mul_le_mul_of_nonneg_left h hIinv'.le
      _ = 2 * (n + 4) * (I⁻¹ * dcConv (n + 4) (fun y => fin y ^ (1 - d)) z) := by ring
  have hCHb : ∀ z, ‖fderiv ℝ (fderiv ℝ W) z‖ ≤ 4 * (n + 4) * (n + 4 + 2) * W z := by
    intro z
    rw [hWd2 z]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg hIinv'.le, hWz z]
    have h := dcConv_hess_norm hm hGc hG0 hGi z
    calc I⁻¹ * ‖fderiv ℝ (fderiv ℝ (dcConv (n + 4) (fun y => fin y ^ (1 - d)))) z‖
        ≤ I⁻¹ * (4 * (n + 4) * (n + 4 + 2) * dcConv (n + 4) (fun y => fin y ^ (1 - d)) z) :=
          mul_le_mul_of_nonneg_left h hIinv'.le
      _ = 4 * (n + 4) * (n + 4 + 2) * (I⁻¹ * dcConv (n + 4) (fun y => fin y ^ (1 - d)) z) := by
          ring
  -- decay of `W`
  obtain ⟨C0, hC0⟩ := hdecay
  obtain ⟨C1, hC1, hGC1⟩ := rpow_decay_pow (n := n) (d := d) hnn hd1'.le hC0
  obtain ⟨C2, hC2⟩ := dcConv_decay hm hn'0 hlt (fun y => hG0 y) hGi hC1 hGC1
  have hWdecay : ∀ z, W z ≤ (I⁻¹ * C2) * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-(n * (1 - d))) := by
    intro z
    rw [hWz z]
    exact (mul_le_mul_of_nonneg_left (hC2 z) hIinv'.le).trans_eq (by ring)
  -- lower bound and Hölder bound for the quotient
  have hκ : 0 < I⁻¹ * c0 := mul_pos hIinv' hc0
  have hWlow' : ∀ z, I⁻¹ * c0 * fin z ^ (1 - d / 2) ≤ W z := fun z => by
    rw [hWz z]
    exact hWlow z
  have hCW0 : (0 : ℝ) ≤ 2 * (n + 4) := by linarith
  have hCH0 : (0 : ℝ) ≤ 4 * (n + 4) * (n + 4 + 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hWhess : ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ 2 W z‖ ≤ C * W z :=
    ⟨4 * (n + 4) * (n + 4 + 2), fun z => by rw [norm_iteratedFDeriv_two_eq']; exact hCHb z⟩
  refine ⟨W, ⟨hn_gt, hWpos, hWC, ?_, ?_, hnn, hint, h1, ⟨I⁻¹ * C2, hWdecay⟩,
    ⟨2 * (n + 4), fun z => hWCb z⟩, hWhess, ?_⟩⟩
  · rw [hWdef]
    exact (dcConv_integrable hm hGi).const_mul I⁻¹
  · simp only [hWz]
    rw [integral_const_mul, ← hIdef, inv_mul_cancel₀ hI.ne']
  · intro s hs0 hs1 α hα0 hα1
    have hsd : 0 ≤ s * d := mul_nonneg hs0.le hd.le
    have hsd1 : s * d ≤ 1 := by nlinarith
    have hδ0 : 0 < s * d / 8 := div_pos (mul_pos hs0 hd) (by norm_num)
    have hδ1 : s * d / 8 < 1 := by linarith
    obtain ⟨hgC, ⟨Bg, hBg⟩, ⟨Cg, hgH⟩⟩ := hholder (s * d / 8) hδ0 hδ1 α hα0 hα1
    have hδp : s * d / 8 * (8 / d) = s := by field_simp [hd.ne']
    have hp2 : (2 : ℝ) ≤ 8 / d := by rw [le_div_iff₀ hd]; linarith
    exact holder_quotient (fin := fin) (W := W) (d := d) (s := s) (δ := s * d / 8) (p := 8 / d)
      (κ := I⁻¹ * c0) (M := M) (CW := 2 * (n + 4)) (CH := 4 * (n + 4) * (n + 4 + 2))
      (Bg := Bg) (Cg := Cg) (α := α) hd hd1 hs0 hδp hp2 hδ0 (by linarith) hnn hM hκ hWlow'
      hWpos hWC hCW0 hCH0 hWCb hCHb hgC (fun z => (hBg z).2) hgH hα0 hα1.le

/-- **Any positive moment gives `f_in^{1-d₀} ∈ L¹`** (rev3 L163-164, R3.1.2; B.1.7): by Hölder, if
`∫ (1 + |z|)^q f_in < ∞` for some `q > 0` then `f_in^{1-d₀} ∈ L¹` for some `0 < d₀ < 1`. -/
theorem integrable_rpow_of_moment {fin : Phase → ℝ} (hnn : ∀ z, 0 ≤ fin z) (hint : Integrable fin)
    {q : ℝ} (hq : 0 < q) (hmom : Integrable (fun z : Phase => (1 + ‖z‖) ^ q * fin z)) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ < 1 ∧ Integrable (fun z => fin z ^ (1 - d₀)) := by
  let d : ℝ := q / (q + 7)
  have hqp : 0 < q + 7 := by linarith
  have hd : 0 < d := div_pos hq hqp
  have hd' : d < 1 := (div_lt_one hqp).2 (by linarith)
  have hsplit : 0 ≤ 1 - d := sub_nonneg.mpr hd'.le
  have hbalance : q * (1 - d) + (-7) * d = 0 := by
    have hc : (q + 7) * d = q := by
      dsimp [d]
      field_simp
    nlinarith
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  have hdim : Module.finrank ℝ Phase = 6 := by simp [Module.finrank_prod, finrank_euclideanSpace]
  have htail : Integrable (fun z : Phase => (1 + ‖z‖) ^ (-(7 : ℝ))) volume :=
    integrable_one_add_norm (by rw [hdim]; norm_num)
  -- The weighted geometric mean is bounded by the sum of its two integrable factors.
  refine ⟨d, hd, hd', (hmom.add htail).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)⟩
  · exact (Real.continuous_rpow_const hsplit).comp_aestronglyMeasurable hint.aestronglyMeasurable
  · let w : ℝ := 1 + ‖z‖
    let A : ℝ := w ^ q * fin z
    let B : ℝ := w ^ (-(7 : ℝ))
    have hw : 0 < w := by dsimp [w]; positivity
    have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hw.le _) (hnn z)
    have hB : 0 < B := Real.rpow_pos_of_pos hw _
    have hAB : 0 < A + B := add_pos_of_nonneg_of_pos hA hB
    have hfactor : A ^ (1 - d) * B ^ d = fin z ^ (1 - d) := by
      dsimp [A, B]
      rw [Real.mul_rpow (Real.rpow_nonneg hw.le _) (hnn z), ← Real.rpow_mul hw.le,
        ← Real.rpow_mul hw.le, mul_right_comm, ← Real.rpow_add hw, hbalance, Real.rpow_zero, one_mul]
    change ‖fin z ^ (1 - d)‖ ≤ A + B
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hnn z) _), ← hfactor]
    calc
      A ^ (1 - d) * B ^ d ≤ (A + B) ^ (1 - d) * (A + B) ^ d :=
        mul_le_mul
          (Real.rpow_le_rpow hA (le_add_of_nonneg_right hB.le) hsplit)
          (Real.rpow_le_rpow hB.le (le_add_of_nonneg_left hA) hd.le)
          (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hAB.le _)
      _ = A + B := by rw [← Real.rpow_add hAB, sub_add_cancel, Real.rpow_one]

end CoulombCutoff
