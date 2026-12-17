module

public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Short.S1Intro.Occupation
public import CoulombCutoff.Short.S4Average.Defs
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Bounds on `[-1, T+1]` for rev3 data, I: consequences of `eq:data` (B.2.9)

Part of the proof of `vp_bounds_long` (rev3 R3.2.1, L514-540; node B.2.9). Realises the facts on
the datum used in the paragraph "The reference density": `f_in + |∇f_in| ≲ W` (L518) and the
"derivative bound on `f_in`" behind the weighted Hölder bound on `∇f_t` (L533-537), together with
the Harnack inequality for `W` (L523, "the two arguments of `W` differ by a bounded amount"), the
displacement of a characteristic from the free flow, and the integrability of `⟨v⟩^{-n}`, `n > 3`
(the "bounded spatial density").

Lean form / route: `eq:data` gives `h = (f_in/W)^{1/2} ∈ C_b^{1,γ}`; then `f_in = W h²`, so
`f_in ∈ C¹`, `f_in ≤ C W`, `‖∇f_in‖ ≤ C W` and `‖∇f_in(z') - ∇f_in(z)‖ ≤ C W(z) ‖z' - z‖^γ` for
`‖z' - z‖ ≤ r` (product rule, `|∇W| + |∇²W| ≲ W` and Harnack). The paper uses all exponents
`s ∈ (0,1)`; only `s = 1/2` is needed.
`vpLong_harnack`, `vpLong_char_free_dist_le` are copies of `harnack_of_grad_le`,
`char_free_dist_le` (`Long/S2Law/BoundsAux.lean`), duplicated here so that this file does not
import `Long/S2Law/Conventions.lean` (layout: these files must sit upstream of the reference
density).

Main declarations: `vpLong_harnack`, `vpLong_char_free_dist_le`,
`vpLong_integrable_angleBr_rpow_neg`, `vpLong_holderWith_of_local`, `vpLong_norm_sub_le_weight`,
`IsLongDatum.vpLong_sqrt`, `IsLongDatum.vpLong_fin_le`, `IsLongDatum.vpLong_contDiff_fin`,
`IsLongDatum.vpLong_fderiv_fin_le`, `IsLongDatum.vpLong_fderiv_fin_holder`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-! ### General tools -/

/-- Harnack inequality from `|∇W| ≤ C W` (copy of `harnack_of_grad_le`):
`W z' ≤ e^{|C| ‖z' - z‖} W z`. -/
theorem vpLong_harnack {W : Phase → ℝ} (hW : ContDiff ℝ 2 W) (hpos : ∀ z, 0 < W z) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ W z‖ ≤ C * W z) (z z' : Phase) :
    W z' ≤ Real.exp (|C| * ‖z' - z‖) * W z := by
  have hd : ∀ x, HasFDerivAt (fun x => Real.log (W x)) ((W x)⁻¹ • fderiv ℝ W x) x := fun x =>
    ((hW.differentiable (by norm_num)) x).hasFDerivAt.log (hpos x).ne'
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x => Real.log (W x))
    (s := univ) (C := |C|) (fun x _ => (hd x).differentiableAt)
    (fun x _ => by
      rw [(hd x).fderiv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos x)]
      calc (W x)⁻¹ * ‖fderiv ℝ W x‖ ≤ (W x)⁻¹ * (C * W x) :=
            mul_le_mul_of_nonneg_left (hC x) (inv_nonneg.2 (hpos x).le)
        _ = C := by rw [mul_comm C, ← mul_assoc, inv_mul_cancel₀ (hpos x).ne', one_mul]
        _ ≤ |C| := le_abs_self _)
    convex_univ (mem_univ z) (mem_univ z')
  have h1 : Real.log (W z') - Real.log (W z) ≤ |C| * ‖z' - z‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)
  have h2 : Real.log (W z') ≤ |C| * ‖z' - z‖ + Real.log (W z) := by linarith
  calc W z' = Real.exp (Real.log (W z')) := (Real.exp_log (hpos z')).symm
    _ ≤ Real.exp (|C| * ‖z' - z‖ + Real.log (W z)) := Real.exp_le_exp.2 h2
    _ = _ := by rw [Real.exp_add, Real.exp_log (hpos z)]

/-- Displacement of a characteristic from the free flow (copy of `char_free_dist_le`): with
`|E| ≤ C` on `[a, b]`, `b - a ≥ 1`, `‖φ_{0,t}(x,v) - (x - t v, v)‖ ≤ C (b - a) |t|` for
`0, t ∈ [a, b]`. -/
theorem vpLong_char_free_dist_le {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {a b C : ℝ}
    (hE : ∀ τ ∈ Icc a b, ∀ x, ‖selfField ω f τ x‖ ≤ C) (hC : 0 ≤ C) (hab : 1 ≤ b - a) {t : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b) (ht : t ∈ Icc a b) (z : Phase) :
    ‖φ 0 t z - (z.1 - t • z.2, z.2)‖ ≤ C * (b - a) * |t| := by
  have hv := char_snd_sub_le hφ hE ht h0 t z
  rw [hφ.self] at hv
  have hv' : ‖(φ 0 t z).2 - z.2‖ ≤ C * |t| := by simpa using hv
  have hd : ∀ r, HasDerivAt (fun r => (φ r t z).1 - (z.1 + (r - t) • z.2))
      ((φ r t z).2 - z.2) r := by
    intro r
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := φ r t z)).comp_hasDerivAt r (hφ.deriv t z r)
    have h3 := (((hasDerivAt_id r).sub_const t).smul_const z.2).const_add z.1
    have h2 : HasDerivAt (fun r : ℝ => z.1 + (r - t) • z.2) z.2 r := by simpa using h3
    exact h1.sub h2
  have hb : ∀ r ∈ uIcc t 0, ‖(φ r t z).2 - z.2‖ ≤ C * (b - a) := by
    intro r hr
    have hr' : r ∈ Icc a b := by
      rcases le_total t 0 with h | h
      · rw [uIcc_of_le h] at hr; exact ⟨ht.1.trans hr.1, hr.2.trans h0.2⟩
      · rw [uIcc_of_ge h] at hr; exact ⟨h0.1.trans hr.1, hr.2.trans ht.2⟩
    have := char_snd_sub_le hφ hE ht hr' t z
    rw [hφ.self] at this
    refine this.trans ?_
    have : |r - t| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [hr'.1, hr'.2, ht.1, ht.2]
    exact mul_le_mul_of_nonneg_left this hC
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun r => (φ r t z).1 - (z.1 + (r - t) • z.2)) (f' := fun r => (φ r t z).2 - z.2)
    (s := uIcc t 0) (x := t) (y := 0) (C := C * (b - a))
    (fun r _ => (hd r).hasDerivWithinAt) hb (convex_uIcc _ _) Set.left_mem_uIcc
    Set.right_mem_uIcc
  have hx : ‖(φ 0 t z).1 - (z.1 - t • z.2)‖ ≤ C * (b - a) * |t| := by
    have e : (φ 0 t z).1 - (z.1 + (0 - t) • z.2) = (φ 0 t z).1 - (z.1 - t • z.2) := by
      simp [sub_eq_add_neg]
    simp only [hφ.self, sub_self, add_zero, zero_smul, sub_zero, e] at hm
    simpa [mul_comm, abs_sub_comm] using hm
  have hv2 : ‖(φ 0 t z).2 - z.2‖ ≤ C * (b - a) * |t| := by
    refine hv'.trans ?_
    have : C * 1 ≤ C * (b - a) := mul_le_mul_of_nonneg_left hab hC
    nlinarith [abs_nonneg t]
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simpa [Prod.fst_sub] using hx
  · simpa [Prod.snd_sub] using hv2

/-- `⟨v⟩^{-n}` is integrable on `ℝ³` for `n > 3` (the velocity integrals of the paper). -/
theorem vpLong_integrable_angleBr_rpow_neg {n : ℝ} (hn : 3 < n) :
    Integrable (fun v : Pos => angleBr v ^ (-n)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Pos) (μ := volume) (r := n)
    (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hn)
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [angleBr]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- A function with a local `α`-Hölder bound (for `‖x - y‖ ≤ 1`) and bounded values is globally
`α`-Hölder with constant `H + 2R`. -/
theorem vpLong_holderWith_of_local {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {g : X → Y} {H R α : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hloc : ∀ x y, ‖x - y‖ ≤ 1 → ‖g x - g y‖ ≤ H * ‖x - y‖ ^ α) (hR : ∀ x, ‖g x‖ ≤ R) :
    HolderWith (Real.toNNReal (H + 2 * R)) (Real.toNNReal α) g := by
  have key : ∀ x y, ‖g x - g y‖ ≤ (H + 2 * R) * ‖x - y‖ ^ α := by
    intro x y
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x)
    have hp : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    by_cases h : ‖x - y‖ ≤ 1
    · refine (hloc x y h).trans ?_
      nlinarith
    · push Not at h
      have h1 : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow h.le hα
      have := norm_sub_le (g x) (g y)
      nlinarith [hR x, hR y]
  intro x y
  have hHR : 0 ≤ H + 2 * R := by
    have := (norm_nonneg _).trans (hR x); linarith
  rw [edist_dist, edist_dist, Real.coe_toNNReal α hα,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα]
  show ENNReal.ofReal _ ≤ ENNReal.ofReal (H + 2 * R) * _
  rw [← ENNReal.ofReal_mul hHR]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact key x y

/-- Weighted mean value inequality: if `‖∇W‖ ≤ C_w W` and `‖∇g‖ ≤ A W`, then
`‖g z' - g z‖ ≤ A e^{|C_w| ‖z' - z‖} W(z) ‖z' - z‖` (Harnack on the segment). -/
theorem vpLong_norm_sub_le_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Phase → ℝ} (hW : ContDiff ℝ 2 W) (hpos : ∀ z, 0 < W z) {Cw : ℝ}
    (hCw : ∀ z, ‖fderiv ℝ W z‖ ≤ Cw * W z) {g : Phase → E} (hg : Differentiable ℝ g) {A : ℝ}
    (hA : ∀ z, ‖fderiv ℝ g z‖ ≤ A * W z) (z z' : Phase) :
    ‖g z' - g z‖ ≤ A * Real.exp (|Cw| * ‖z' - z‖) * W z * ‖z' - z‖ := by
  have hA0 : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hA z)
    by_contra hc
    push Not at hc
    nlinarith [mul_neg_of_neg_of_pos hc (hpos z)]
  set r := ‖z' - z‖ with hr
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall z r)
    (fun x _ => (hg x)) (fun x hx => ?_) (convex_closedBall z r)
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_eq_norm, r])
  refine (hA x).trans ?_
  have hh := vpLong_harnack hW hpos hCw z x
  have hxz : ‖x - z‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
  have he : Real.exp (|Cw| * ‖x - z‖) ≤ Real.exp (|Cw| * r) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxz (abs_nonneg _))
  calc A * W x ≤ A * (Real.exp (|Cw| * ‖x - z‖) * W z) := mul_le_mul_of_nonneg_left hh hA0
    _ ≤ A * (Real.exp (|Cw| * r) * W z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (hpos z).le) hA0
    _ = _ := by ring

/-! ### Consequences of `eq:data` -/

/-- The square root of the ratio (`s = 1/2` in `eq:data`): `h = (f_in/W)^{1/2}` is `C¹`,
bounded with bounded derivative, has a `γ`-Hölder derivative, and `f_in = W h²`. -/
theorem IsLongDatum.vpLong_sqrt {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ h : Phase → ℝ, ∃ Ch Hh : ℝ, 0 ≤ Ch ∧ 0 ≤ Hh ∧ ContDiff ℝ 1 h ∧
      (∀ z, fin z = W z * (h z * h z)) ∧ (∀ z, |h z| ≤ Ch ∧ ‖fderiv ℝ h z‖ ≤ Ch) ∧
      ∀ z z', ‖fderiv ℝ h z' - fderiv ℝ h z‖ ≤ Hh * ‖z' - z‖ ^ γ := by
  obtain ⟨hC1, ⟨Ch, hCh⟩, Hh, hHh⟩ := hD.holder (1 / 2) (by norm_num) (by norm_num)
    (Real.toNNReal γ) (by simpa using hγ0) (by rw [Real.coe_toNNReal _ hγ0.le]; exact hγ1)
  refine ⟨fun z => (fin z / W z) ^ (1 / 2 : ℝ), max Ch 0, Hh, le_max_right _ _, Hh.coe_nonneg,
    hC1, fun z => ?_, fun z => ⟨(hCh z).1.trans (le_max_left _ _),
      (hCh z).2.trans (le_max_left _ _)⟩, fun z z' => ?_⟩
  · have hx : 0 ≤ fin z / W z := div_nonneg (hD.nonneg z) (hD.W_pos z).le
    rw [← Real.rpow_add' hx (by norm_num)]
    norm_num
    field_simp [(hD.W_pos z).ne']
  · have := hHh.dist_le z' z
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hγ0.le] at this
    exact this

/-- `f_in ≤ C W` (rev3 L518, from `eq:data`). -/
theorem IsLongDatum.vpLong_fin_le {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, fin z ≤ C * W z := by
  obtain ⟨h, Ch, Hh, hCh0, -, -, hrep, hb, -⟩ := hD.vpLong_sqrt (γ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨Ch * Ch, mul_nonneg hCh0 hCh0, fun z => ?_⟩
  rw [hrep z, mul_comm (Ch * Ch)]
  refine mul_le_mul_of_nonneg_left ?_ (hD.W_pos z).le
  have h1 := (hb z).1
  rw [← abs_mul_abs_self]
  exact mul_le_mul h1 h1 (abs_nonneg _) hCh0

/-- `f_in ∈ C¹` (from `f_in = W h²`). -/
theorem IsLongDatum.vpLong_contDiff_fin {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) : ContDiff ℝ 1 fin := by
  obtain ⟨h, Ch, Hh, -, -, hC1, hrep, -, -⟩ := hD.vpLong_sqrt (γ := 1 / 2) (by norm_num) (by norm_num)
  rw [show fin = fun z => W z * (h z * h z) from funext hrep]
  exact (hD.W_contDiff.of_le (by norm_num)).mul (hC1.mul hC1)

/-- The derivative of `f_in = W h²`: `∇f_in = W (h ∇h + h ∇h) + h² ∇W`. -/
theorem IsLongDatum.vpLong_fderiv_fin_eq {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) {h : Phase → ℝ} (hC1 : ContDiff ℝ 1 h)
    (hrep : ∀ z, fin z = W z * (h z * h z)) (z : Phase) :
    fderiv ℝ fin z = W z • (h z • fderiv ℝ h z + h z • fderiv ℝ h z) +
      (h z * h z) • fderiv ℝ W z := by
  have hWd : Differentiable ℝ W := hD.W_contDiff.differentiable (by norm_num)
  have hhd : Differentiable ℝ h := hC1.differentiable one_ne_zero
  rw [show fin = fun z => W z * (h z * h z) from funext hrep]
  exact ((hWd z).hasFDerivAt.mul ((hhd z).hasFDerivAt.mul (hhd z).hasFDerivAt)).fderiv

/-- `‖u' L' - u L‖ ≤ |u' - u| ‖L'‖ + |u| ‖L' - L‖`. -/
theorem vpLong_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u u' : ℝ) (L L' : E) : ‖u' • L' - u • L‖ ≤ |u' - u| * ‖L'‖ + |u| * ‖L' - L‖ := by
  have e : u' • L' - u • L = (u' - u) • L' + u • (L' - L) := by
    rw [sub_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- `‖∇f_in‖ ≤ C W` (rev3 L518, "`f_in + |∇f_in| ≲ W`"). -/
theorem IsLongDatum.vpLong_fderiv_fin_le {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ fin z‖ ≤ C * W z := by
  obtain ⟨h, Ch, Hh, hCh0, -, hC1, hrep, hb, -⟩ := hD.vpLong_sqrt (γ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cw, hCw⟩ := hD.W_grad
  refine ⟨2 * Ch * Ch + Ch * Ch * |Cw|, by positivity, fun z => ?_⟩
  rw [hD.vpLong_fderiv_fin_eq hC1 hrep z]
  have hw := (hD.W_pos z).le
  have ha := (hb z).1
  have hd := (hb z).2
  have h1 : ‖h z • fderiv ℝ h z‖ ≤ Ch * Ch := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ha hd (norm_nonneg _) hCh0
  have h2 : ‖W z • (h z • fderiv ℝ h z + h z • fderiv ℝ h z)‖ ≤ W z * (2 * (Ch * Ch)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) hw
  have h3 : ‖(h z * h z) • fderiv ℝ W z‖ ≤ Ch * Ch * (|Cw| * W z) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (mul_le_mul ha ha (abs_nonneg _) hCh0) ((hCw z).trans ?_) (norm_nonneg _)
      (mul_nonneg hCh0 hCh0)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hw
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ W z * (2 * (Ch * Ch)) + Ch * Ch * (|Cw| * W z) := add_le_add h2 h3
    _ = _ := by ring

/-- Weighted Hölder bound on `∇f_in` at scale `r` (rev3 L533-537, "the derivative bound on
`f_in`"): `‖∇f_in(z') - ∇f_in(z)‖ ≤ C W(z) ‖z' - z‖^γ` for `‖z' - z‖ ≤ r`. -/
theorem IsLongDatum.vpLong_fderiv_fin_holder {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z z', ‖z' - z‖ ≤ r →
      ‖fderiv ℝ fin z' - fderiv ℝ fin z‖ ≤ C * W z * ‖z' - z‖ ^ γ := by
  obtain ⟨h, Ch, Hh, hCh0, hHh0, hC1, hrep, hb, hH⟩ := hD.vpLong_sqrt hγ0 hγ1
  obtain ⟨Cg, hCg0, hCg⟩ := hD.vpLong_fderiv_fin_le
  obtain ⟨Cw, hCw⟩ := hD.W_grad
  obtain ⟨Chs, hChs⟩ := hD.W_hess
  have hW2 := hD.W_contDiff
  have hpos := hD.W_pos
  have hWd : Differentiable ℝ W := hW2.differentiable (by norm_num)
  have hW'd : Differentiable ℝ (fderiv ℝ W) :=
    (hW2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hhd : Differentiable ℝ h := hC1.differentiable one_ne_zero
  have hHs : ∀ z, ‖fderiv ℝ (fderiv ℝ W) z‖ ≤ Chs * W z := fun z => by
    have := hChs z
    rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
  set Cw1 := |Cw| * Real.exp |Cw| with hCw1
  set Cs1 := |Chs| * Real.exp |Cw| with hCs1
  set K := 2 * ((Cw1 * Ch + Ch) * Ch + Ch * Hh) + (2 * Ch * Ch * Cw1 + Ch * Ch * Cs1) with hK
  have hK0 : 0 ≤ K := by positivity
  set Kr := Cg * (Real.exp (|Cw| * r) + 1) with hKr
  have hKr0 : 0 ≤ Kr := by positivity
  refine ⟨K + Kr, add_nonneg hK0 hKr0, fun z z' hzr => ?_⟩
  set δ := ‖z' - z‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hδγ : 0 ≤ δ ^ γ := Real.rpow_nonneg hδ0 _
  set w := W z with hw_def
  have hw : 0 ≤ w := (hpos z).le
  by_cases h1 : δ ≤ 1
  · have hδle : δ ≤ δ ^ γ := by
      have := Real.rpow_le_rpow_of_exponent_ge' hδ0 h1 hγ0.le hγ1.le
      simpa using this
    have hexp : Real.exp (|Cw| * δ) ≤ Real.exp |Cw| :=
      Real.exp_le_exp.2 (by nlinarith [abs_nonneg Cw])
    -- elementary bounds
    have hww : |W z' - W z| ≤ Cw1 * (w * δ) := by
      have := vpLong_norm_sub_le_weight hW2 hpos hCw hWd (A := Cw)
        (fun z => (hCw z).trans (mul_le_mul_of_nonneg_right le_rfl (hpos z).le)) z z'
      rw [Real.norm_eq_abs] at this
      refine this.trans ?_
      rw [hCw1]
      have : Cw * Real.exp (|Cw| * δ) ≤ |Cw| * Real.exp |Cw| :=
        mul_le_mul (le_abs_self _) hexp (Real.exp_pos _).le (abs_nonneg _)
      calc Cw * Real.exp (|Cw| * δ) * W z * δ = (Cw * Real.exp (|Cw| * δ)) * (w * δ) := by ring
        _ ≤ (|Cw| * Real.exp |Cw|) * (w * δ) := mul_le_mul_of_nonneg_right this (by positivity)
    have hw' : W z' ≤ Real.exp |Cw| * w := by
      refine (vpLong_harnack hW2 hpos hCw z z').trans
        (mul_le_mul_of_nonneg_right hexp hw)
    have haa : |h z' - h z| ≤ Ch * δ := by
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := h) (s := univ)
        (fun x _ => hhd x) (fun x _ => (hb x).2) convex_univ (mem_univ z) (mem_univ z')
      rwa [Real.norm_eq_abs] at this
    have hPP : ‖fderiv ℝ W z' - fderiv ℝ W z‖ ≤ Cs1 * (w * δ) := by
      refine (vpLong_norm_sub_le_weight hW2 hpos hCw hW'd hHs z z').trans ?_
      rw [hCs1]
      have : Chs * Real.exp (|Cw| * δ) ≤ |Chs| * Real.exp |Cw| :=
        mul_le_mul (le_abs_self _) hexp (Real.exp_pos _).le (abs_nonneg _)
      calc Chs * Real.exp (|Cw| * δ) * W z * δ = (Chs * Real.exp (|Cw| * δ)) * (w * δ) := by ring
        _ ≤ (|Chs| * Real.exp |Cw|) * (w * δ) := mul_le_mul_of_nonneg_right this (by positivity)
    have hP' : ‖fderiv ℝ W z'‖ ≤ Cw1 * w := by
      refine (hCw z').trans ?_
      calc Cw * W z' ≤ |Cw| * (Real.exp |Cw| * w) :=
            mul_le_mul (le_abs_self _) hw' (hpos z').le (abs_nonneg _)
        _ = Cw1 * w := by rw [hCw1]; ring
    have ha := (hb z).1
    have ha' := (hb z').1
    have hb' := (hb z').2
    have hbb := hH z z'
    -- the algebraic decomposition
    have e : ∀ y, fderiv ℝ fin y = (2 : ℝ) • ((W y * h y) • fderiv ℝ h y) +
        (h y * h y) • fderiv ℝ W y := fun y => by
      rw [hD.vpLong_fderiv_fin_eq hC1 hrep y]
      module
    rw [e z, e z']
    have hT1a : |W z' * h z' - w * h z| ≤ (Cw1 * Ch + Ch) * (w * δ) := by
      have := vpLong_norm_smul_sub_le (E := ℝ) w (W z') (h z) (h z')
      simp only [smul_eq_mul, Real.norm_eq_abs] at this
      refine this.trans ?_
      rw [abs_of_nonneg hw]
      have i1 : |W z' - w| * |h z'| ≤ Cw1 * (w * δ) * Ch :=
        mul_le_mul hww ha' (abs_nonneg _) (by positivity)
      have i2 : w * |h z' - h z| ≤ w * (Ch * δ) := mul_le_mul_of_nonneg_left haa hw
      calc _ ≤ Cw1 * (w * δ) * Ch + w * (Ch * δ) := add_le_add i1 i2
        _ = _ := by ring
    have hT1 : ‖(W z' * h z') • fderiv ℝ h z' - (w * h z) • fderiv ℝ h z‖ ≤
        (Cw1 * Ch + Ch) * Ch * (w * δ) + Ch * Hh * (w * δ ^ γ) := by
      refine (vpLong_norm_smul_sub_le _ _ _ _).trans ?_
      have i1 : |W z' * h z' - w * h z| * ‖fderiv ℝ h z'‖ ≤ (Cw1 * Ch + Ch) * (w * δ) * Ch :=
        mul_le_mul hT1a hb' (norm_nonneg _) (by positivity)
      have i2 : |w * h z| * ‖fderiv ℝ h z' - fderiv ℝ h z‖ ≤ (w * Ch) * (Hh * δ ^ γ) := by
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ha hw) hbb (norm_nonneg _) (by positivity)
      calc _ ≤ (Cw1 * Ch + Ch) * (w * δ) * Ch + (w * Ch) * (Hh * δ ^ γ) := add_le_add i1 i2
        _ = _ := by ring
    have hT2a : |h z' * h z' - h z * h z| ≤ 2 * Ch * Ch * δ := by
      have := vpLong_norm_smul_sub_le (E := ℝ) (h z) (h z') (h z) (h z')
      simp only [smul_eq_mul, Real.norm_eq_abs] at this
      refine this.trans ?_
      have i1 : |h z' - h z| * |h z'| ≤ Ch * δ * Ch := mul_le_mul haa ha' (abs_nonneg _) (by positivity)
      have i2 : |h z| * |h z' - h z| ≤ Ch * (Ch * δ) := mul_le_mul ha haa (abs_nonneg _) hCh0
      calc _ ≤ Ch * δ * Ch + Ch * (Ch * δ) := add_le_add i1 i2
        _ = _ := by ring
    have hT2 : ‖(h z' * h z') • fderiv ℝ W z' - (h z * h z) • fderiv ℝ W z‖ ≤
        (2 * Ch * Ch * Cw1 + Ch * Ch * Cs1) * (w * δ) := by
      refine (vpLong_norm_smul_sub_le _ _ _ _).trans ?_
      have i1 : |h z' * h z' - h z * h z| * ‖fderiv ℝ W z'‖ ≤ 2 * Ch * Ch * δ * (Cw1 * w) :=
        mul_le_mul hT2a hP' (norm_nonneg _) (by positivity)
      have i2 : |h z * h z| * ‖fderiv ℝ W z' - fderiv ℝ W z‖ ≤ (Ch * Ch) * (Cs1 * (w * δ)) := by
        rw [abs_mul]
        exact mul_le_mul (mul_le_mul ha ha (abs_nonneg _) hCh0) hPP (norm_nonneg _) (by positivity)
      calc _ ≤ 2 * Ch * Ch * δ * (Cw1 * w) + (Ch * Ch) * (Cs1 * (w * δ)) := add_le_add i1 i2
        _ = _ := by ring
    have e2 : (2 : ℝ) • ((W z' * h z') • fderiv ℝ h z') + (h z' * h z') • fderiv ℝ W z' -
        ((2 : ℝ) • ((W z * h z) • fderiv ℝ h z) + (h z * h z) • fderiv ℝ W z) =
        (2 : ℝ) • ((W z' * h z') • fderiv ℝ h z' - (w * h z) • fderiv ℝ h z) +
        ((h z' * h z') • fderiv ℝ W z' - (h z * h z) • fderiv ℝ W z) := by
      rw [smul_sub]; abel
    rw [e2]
    have hwδ : w * δ ≤ w * δ ^ γ := mul_le_mul_of_nonneg_left hδle hw
    calc _ ≤ ‖(2 : ℝ) • ((W z' * h z') • fderiv ℝ h z' - (w * h z) • fderiv ℝ h z)‖ +
          ‖(h z' * h z') • fderiv ℝ W z' - (h z * h z) • fderiv ℝ W z‖ := norm_add_le _ _
      _ ≤ 2 * ((Cw1 * Ch + Ch) * Ch * (w * δ) + Ch * Hh * (w * δ ^ γ)) +
          (2 * Ch * Ch * Cw1 + Ch * Ch * Cs1) * (w * δ) := by
          rw [norm_smul, Real.norm_two]; linarith
      _ ≤ K * (w * δ ^ γ) := by
          rw [hK]
          have c1 : 0 ≤ (Cw1 * Ch + Ch) * Ch := by positivity
          have c2 : 0 ≤ 2 * Ch * Ch * Cw1 + Ch * Ch * Cs1 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hwδ c1, mul_le_mul_of_nonneg_left hwδ c2]
      _ ≤ (K + Kr) * w * δ ^ γ := by nlinarith [mul_nonneg (mul_nonneg hKr0 hw) hδγ]
  · push Not at h1
    have h1γ : 1 ≤ δ ^ γ := Real.one_le_rpow h1.le hγ0.le
    have hw' : W z' ≤ Real.exp (|Cw| * r) * w :=
      (vpLong_harnack hW2 hpos hCw z z').trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hzr (abs_nonneg _))) hw)
    calc _ ≤ ‖fderiv ℝ fin z'‖ + ‖fderiv ℝ fin z‖ := norm_sub_le _ _
      _ ≤ Cg * W z' + Cg * w := add_le_add (hCg z') (hCg z)
      _ ≤ Kr * w := by
          rw [hKr]; nlinarith [mul_le_mul_of_nonneg_left hw' hCg0]
      _ ≤ (K + Kr) * w * δ ^ γ := by nlinarith [mul_nonneg hK0 hw, mul_nonneg hKr0 hw]

end CoulombCutoff
