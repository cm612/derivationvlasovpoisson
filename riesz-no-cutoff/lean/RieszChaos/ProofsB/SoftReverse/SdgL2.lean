module

public import RieszChaos.ProofsB.SoftReverse.SdgSup

/-! # `L²` estimates for kernels with `L¹` rows and columns (prefix `sdg_`, item (2) tools)

Weighted Cauchy-Schwarz `(∫ f g)² ≤ (∫|f|)(∫|f| g²)` and its two integrated forms: the `L²` norm in the
second mark of `∫ X(w,z) G(w,z') dw` and of `∫ G(z,w') X(w',z') dw'`. Only continuity, boundedness and the
stated `L¹`/`L²` bounds are used. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

lemma sdg_disc (m S Q : ℝ) (h : ∀ x : ℝ, 0 ≤ Q - 2 * x * S + x ^ 2 * m) : S ^ 2 ≤ m * Q := by
  have hd := discrim_le_zero (a := m) (b := -2 * S) (c := Q) (fun x => by
    have := h x
    linarith [show m * (x * x) + -2 * S * x + Q = Q - 2 * x * S + x ^ 2 * m by ring])
  unfold discrim at hd
  nlinarith [hd]

lemma sdg_prod_int {F : Phase → Phase → ℝ} (hF : Continuous (fun p : Phase × Phase => F p.1 p.2))
    {B : ℝ} (hB : ∀ a b, |F a b| ≤ B) : Integrable (fun p : Phase × Phase => F p.1 p.2) (μ.prod μ) :=
  Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]; exact hB p.1 p.2)

lemma sdg_cont_param {F : Phase → Phase → ℝ} (hF : Continuous (fun p : Phase × Phase => F p.1 p.2))
    {B : ℝ} (hB : ∀ a b, |F a b| ≤ B) : Continuous (fun a => ∫ b, F a b ∂μ) := by
  refine continuous_of_dominated (bound := fun _ => B) (fun a => ?_)
    (fun a => Filter.Eventually.of_forall fun b => ?_) (integrable_const B)
    (Filter.Eventually.of_forall fun b => ?_)
  · exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact hB a b
  · exact hF.comp (continuous_id.prodMk continuous_const)

lemma sdg_int_const_bound {F : Phase → ℝ} {B : ℝ} (hB : ∀ w, |F w| ≤ B) :
    |∫ w, F w ∂μ| ≤ B := by
  have h := norm_integral_le_of_norm_le (μ := μ) (integrable_const B)
    (Filter.Eventually.of_forall fun w => (by rw [Real.norm_eq_abs]; exact hB w : ‖F w‖ ≤ B))
  rw [Real.norm_eq_abs] at h
  simpa using h

/-- Weighted Cauchy-Schwarz: `(∫ f g)² ≤ (∫ |f|)(∫ |f| g²)` for bounded continuous `f`, `g`. -/
theorem sdg_cs_sq {f g : Phase → ℝ} (hf : Continuous f) (hg : Continuous g) {A B : ℝ} (hA : 0 ≤ A)
    (hfA : ∀ w, |f w| ≤ A) (hgB : ∀ w, |g w| ≤ B) :
    (∫ w, f w * g w ∂μ) ^ 2 ≤ (∫ w, |f w| ∂μ) * ∫ w, |f w| * g w ^ 2 ∂μ := by
  have hfi : Integrable (fun w => |f w|) μ :=
    sdg_integrable_of_bdd hf.abs (B := A) (fun w => by rw [abs_abs]; exact hfA w)
  have hSi : Integrable (fun w => f w * g w) μ :=
    sdg_integrable_of_bdd (hf.mul hg) (B := A * B) (fun w => by
      rw [abs_mul]; exact mul_le_mul (hfA w) (hgB w) (abs_nonneg _) hA)
  have hQi : Integrable (fun w => |f w| * g w ^ 2) μ :=
    sdg_integrable_of_bdd (hf.abs.mul (hg.pow 2)) (B := A * B ^ 2) (fun w => by
      rw [abs_mul, abs_abs, abs_pow]
      exact mul_le_mul (hfA w) (pow_le_pow_left₀ (abs_nonneg _) (hgB w) 2) (by positivity) hA)
  have pw : ∀ (x : ℝ) (w : Phase), True → 0 ≤ |f w| * g w ^ 2 - 2 * x * (f w * g w) + x ^ 2 * |f w| := by
    intro x w _
    rcases le_total 0 (f w) with h | h
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg h (sq_nonneg (g w - x))]
    · rw [abs_of_nonpos h]
      nlinarith [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (g w + x))]
  apply sdg_disc
  intro x
  have h0 : 0 ≤ ∫ w, (|f w| * g w ^ 2 - 2 * x * (f w * g w) + x ^ 2 * |f w|) ∂μ :=
    integral_nonneg (fun w => pw x w trivial)
  have e : ∫ w, (|f w| * g w ^ 2 - 2 * x * (f w * g w) + x ^ 2 * |f w|) ∂μ
      = (∫ w, |f w| * g w ^ 2 ∂μ) - 2 * x * (∫ w, f w * g w ∂μ) + x ^ 2 * (∫ w, |f w| ∂μ) := by
    have h1 : Integrable (fun w => |f w| * g w ^ 2 - 2 * x * (f w * g w)) μ :=
      hQi.sub (hSi.const_mul (2 * x))
    have h2 : Integrable (fun w => x ^ 2 * |f w|) μ := hfi.const_mul (x ^ 2)
    have h3 : Integrable (fun w => 2 * x * (f w * g w)) μ := hSi.const_mul (2 * x)
    rw [integral_add h1 h2, integral_sub hQi h3, integral_const_mul (2 * x), integral_const_mul (x ^ 2)]
  linarith

/-- The `L²` norm in the second mark of `∫ X(w,z) G(w,z') dw` (item (2) building block). -/
theorem sdg_L2_left {X G : Phase → Phase → ℝ}
    (hX : Continuous (fun p : Phase × Phase => X p.1 p.2)) {Bx : ℝ} (hXB : ∀ a b, |X a b| ≤ Bx)
    (hG : Continuous (fun p : Phase × Phase => G p.1 p.2)) {Bg : ℝ} (hGB : ∀ a b, |G a b| ≤ Bg)
    {L M : ℝ} (hL0 : 0 ≤ L) (hM0 : 0 ≤ M) (hL : ∀ z, ∫ w, |X w z| ∂μ ≤ L)
    (hM : ∀ w, ∫ z', G w z' ^ 2 ∂μ ≤ M) (z : Phase) :
    ∫ z', (∫ w, X w z * G w z' ∂μ) ^ 2 ∂μ ≤ L ^ 2 * M := by
  have hXz : Continuous (fun w => X w z) := hX.comp (continuous_id.prodMk continuous_const)
  have hGz : ∀ z' : Phase, Continuous (fun w => G w z') := fun z' =>
    hG.comp (continuous_id.prodMk continuous_const)
  have hBx : 0 ≤ Bx := (abs_nonneg _).trans (hXB z z)
  have hBg : 0 ≤ Bg := (abs_nonneg _).trans (hGB z z)
  have hXabs : Integrable (fun w => |X w z|) μ :=
    sdg_integrable_of_bdd hXz.abs (B := Bx) (fun w => by rw [abs_abs]; exact hXB w z)
  -- continuity in `z'`
  have hSc : Continuous (fun z' => ∫ w, X w z * G w z' ∂μ) := by
    refine sdg_cont_param (μ := μ) (F := fun a b => X b z * G b a) ?_ (B := Bx * Bg) ?_
    · exact (hX.comp (continuous_snd.prodMk continuous_const)).mul
        (hG.comp (continuous_snd.prodMk continuous_fst))
    · intro a b
      rw [abs_mul]
      exact mul_le_mul (hXB b z) (hGB b a) (abs_nonneg _) hBx
  have hQc : Continuous (fun z' => ∫ w, |X w z| * G w z' ^ 2 ∂μ) := by
    refine sdg_cont_param (μ := μ) (F := fun a b => |X b z| * G b a ^ 2) ?_ (B := Bx * Bg ^ 2) ?_
    · exact (hX.comp (continuous_snd.prodMk continuous_const)).abs.mul
        ((hG.comp (continuous_snd.prodMk continuous_fst)).pow 2)
    · intro a b
      rw [abs_mul, abs_abs, abs_pow]
      exact mul_le_mul (hXB b z) (pow_le_pow_left₀ (abs_nonneg _) (hGB b a) 2) (by positivity) hBx
  have hSb : ∀ z', |∫ w, X w z * G w z' ∂μ| ≤ Bx * Bg := fun z' =>
    sdg_int_const_bound (μ := μ) (F := fun w => X w z * G w z') (fun w => by
      rw [abs_mul]; exact mul_le_mul (hXB w z) (hGB w z') (abs_nonneg _) hBx)
  have hQb : ∀ z', |∫ w, |X w z| * G w z' ^ 2 ∂μ| ≤ Bx * Bg ^ 2 := fun z' =>
    sdg_int_const_bound (μ := μ) (F := fun w => |X w z| * G w z' ^ 2) (fun w => by
      rw [abs_mul, abs_abs, abs_pow]
      exact mul_le_mul (hXB w z) (pow_le_pow_left₀ (abs_nonneg _) (hGB w z') 2) (by positivity) hBx)
  have hQnn : ∀ z', 0 ≤ ∫ w, |X w z| * G w z' ^ 2 ∂μ := fun z' =>
    integral_nonneg fun w => by positivity
  -- pointwise: `S(z')² ≤ L Q(z')`
  have hpt : ∀ z', (∫ w, X w z * G w z' ∂μ) ^ 2 ≤ L * ∫ w, |X w z| * G w z' ^ 2 ∂μ := by
    intro z'
    have cs : (∫ w, X w z * G w z' ∂μ) ^ 2 ≤
        (∫ w, |X w z| ∂μ) * ∫ w, |X w z| * G w z' ^ 2 ∂μ :=
      sdg_cs_sq (μ := μ) (f := fun w => X w z) (g := fun w => G w z') hXz (hGz z') hBx
        (fun w => hXB w z) (fun w => hGB w z')
    exact cs.trans (mul_le_mul_of_nonneg_right (hL z) (hQnn z'))
  have hS2i : Integrable (fun z' => (∫ w, X w z * G w z' ∂μ) ^ 2) μ :=
    sdg_integrable_of_bdd (hSc.pow 2) (B := (Bx * Bg) ^ 2) (fun z' => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb z') 2)
  have hQi : Integrable (fun z' => ∫ w, |X w z| * G w z' ^ 2 ∂μ) μ :=
    sdg_integrable_of_bdd hQc (B := Bx * Bg ^ 2) hQb
  have hLQi : Integrable (fun z' => L * ∫ w, |X w z| * G w z' ^ 2 ∂μ) μ := hQi.const_mul L
  -- `∫ Q ≤ L M` by Fubini
  have hQle : ∫ z', ∫ w, |X w z| * G w z' ^ 2 ∂μ ∂μ ≤ L * M := by
    have hFB : ∀ a b : Phase, |(fun a b => |X b z| * G b a ^ 2) a b| ≤ Bx * Bg ^ 2 := fun a b => by
      show |(|X b z| * G b a ^ 2)| ≤ Bx * Bg ^ 2
      rw [abs_mul, abs_abs, abs_pow]
      exact mul_le_mul (hXB b z) (pow_le_pow_left₀ (abs_nonneg _) (hGB b a) 2) (by positivity) hBx
    have hF2 : Continuous (fun p : Phase × Phase => (fun a b => |X b z| * G b a ^ 2) p.1 p.2) :=
      (hX.comp (continuous_snd.prodMk continuous_const)).abs.mul
        ((hG.comp (continuous_snd.prodMk continuous_fst)).pow 2)
    have hswap : ∫ z', ∫ w, |X w z| * G w z' ^ 2 ∂μ ∂μ = ∫ w, ∫ z', |X w z| * G w z' ^ 2 ∂μ ∂μ :=
      integral_integral_swap (f := fun a b => |X b z| * G b a ^ 2) (sdg_prod_int hF2 hFB)
    have hinner : ∀ w, ∫ z', |X w z| * G w z' ^ 2 ∂μ = |X w z| * ∫ z', G w z' ^ 2 ∂μ :=
      fun w => integral_const_mul _ _
    simp only [hinner] at hswap
    rw [hswap]
    have hGint : Continuous (fun w => ∫ z', G w z' ^ 2 ∂μ) :=
      sdg_cont_param (μ := μ) (F := fun a b => G a b ^ 2)
        (hG.pow 2) (B := Bg ^ 2) (fun a b => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGB a b) 2)
    have hwi : Integrable (fun w => |X w z| * ∫ z', G w z' ^ 2 ∂μ) μ := by
      refine sdg_integrable_of_bdd (hXz.abs.mul hGint) (B := Bx * Bg ^ 2) (fun w => ?_)
      have h1 := sdg_int_const_bound (μ := μ) (F := fun z' => G w z' ^ 2)
        (fun z' => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGB w z') 2)
      rw [abs_mul, abs_abs]
      exact mul_le_mul (hXB w z) h1 (abs_nonneg _) hBx
    have hMi : Integrable (fun w => |X w z| * M) μ := hXabs.mul_const M
    calc ∫ w, |X w z| * ∫ z', G w z' ^ 2 ∂μ ∂μ ≤ ∫ w, |X w z| * M ∂μ :=
          integral_mono hwi hMi (fun w => mul_le_mul_of_nonneg_left (hM w) (abs_nonneg _))
      _ = (∫ w, |X w z| ∂μ) * M := integral_mul_const _ _
      _ ≤ L * M := mul_le_mul_of_nonneg_right (hL z) hM0
  calc ∫ z', (∫ w, X w z * G w z' ∂μ) ^ 2 ∂μ
      ≤ ∫ z', L * ∫ w, |X w z| * G w z' ^ 2 ∂μ ∂μ :=
        integral_mono hS2i hLQi hpt
    _ = L * ∫ z', ∫ w, |X w z| * G w z' ^ 2 ∂μ ∂μ := integral_const_mul _ _
    _ ≤ L * (L * M) := mul_le_mul_of_nonneg_left hQle hL0
    _ = L ^ 2 * M := by ring

/-- The `L²` norm in the second mark of `∫ G(z,w') X(w',z') dw'` (item (2) building block). -/
theorem sdg_L2_right {X G : Phase → Phase → ℝ}
    (hX : Continuous (fun p : Phase × Phase => X p.1 p.2)) {Bx : ℝ} (hXB : ∀ a b, |X a b| ≤ Bx)
    (hG : Continuous (fun p : Phase × Phase => G p.1 p.2)) {Bg : ℝ} (hGB : ∀ a b, |G a b| ≤ Bg)
    {L M : ℝ} (hL0 : 0 ≤ L) (hM0 : 0 ≤ M) (hL : ∀ z', ∫ w, |X w z'| ∂μ ≤ L)
    (hL' : ∀ w, ∫ z', |X w z'| ∂μ ≤ L)
    (hM : ∀ z, ∫ w', G z w' ^ 2 ∂μ ≤ M) (z : Phase) :
    ∫ z', (∫ w', G z w' * X w' z' ∂μ) ^ 2 ∂μ ≤ L ^ 2 * M := by
  have hBx : 0 ≤ Bx := (abs_nonneg _).trans (hXB z z)
  have hBg : 0 ≤ Bg := (abs_nonneg _).trans (hGB z z)
  have hGz : Continuous (fun w' => G z w') := hG.comp (continuous_const.prodMk continuous_id)
  have hXz' : ∀ z' : Phase, Continuous (fun w => X w z') := fun z' =>
    hX.comp (continuous_id.prodMk continuous_const)
  have hcomm : ∀ z' : Phase, ∫ w', G z w' * X w' z' ∂μ = ∫ w', X w' z' * G z w' ∂μ := fun z' => by
    congr 1; funext w; ring
  -- continuity and bounds of `z' ↦ ∫ |X w' z'| G(z,w')²`
  have hQc : Continuous (fun z' => ∫ w', |X w' z'| * G z w' ^ 2 ∂μ) := by
    refine sdg_cont_param (μ := μ) (F := fun a b => |X b a| * G z b ^ 2) ?_ (B := Bx * Bg ^ 2) ?_
    · exact (hX.comp (continuous_snd.prodMk continuous_fst)).abs.mul
        ((hGz.comp continuous_snd).pow 2)
    · intro a b
      rw [abs_mul, abs_abs, abs_pow]
      exact mul_le_mul (hXB b a) (pow_le_pow_left₀ (abs_nonneg _) (hGB z b) 2) (by positivity) hBx
  have hQb : ∀ z', |∫ w', |X w' z'| * G z w' ^ 2 ∂μ| ≤ Bx * Bg ^ 2 := fun z' =>
    sdg_int_const_bound (μ := μ) (F := fun w' => |X w' z'| * G z w' ^ 2) (fun w' => by
      rw [abs_mul, abs_abs, abs_pow]
      exact mul_le_mul (hXB w' z') (pow_le_pow_left₀ (abs_nonneg _) (hGB z w') 2) (by positivity) hBx)
  have hQnn : ∀ z', 0 ≤ ∫ w', |X w' z'| * G z w' ^ 2 ∂μ := fun z' =>
    integral_nonneg fun w' => by positivity
  have hpt : ∀ z', (∫ w', G z w' * X w' z' ∂μ) ^ 2 ≤ L * ∫ w', |X w' z'| * G z w' ^ 2 ∂μ := by
    intro z'
    rw [hcomm z']
    have cs : (∫ w', X w' z' * G z w' ∂μ) ^ 2 ≤
        (∫ w', |X w' z'| ∂μ) * ∫ w', |X w' z'| * G z w' ^ 2 ∂μ :=
      sdg_cs_sq (μ := μ) (f := fun w' => X w' z') (g := fun w' => G z w') (hXz' z') hGz hBx
        (fun w' => hXB w' z') (fun w' => hGB z w')
    exact cs.trans (mul_le_mul_of_nonneg_right (hL z') (hQnn z'))
  have hS2i : Integrable (fun z' => (∫ w', G z w' * X w' z' ∂μ) ^ 2) μ := by
    have hSc : Continuous (fun z' => ∫ w', G z w' * X w' z' ∂μ) := by
      refine sdg_cont_param (μ := μ) (F := fun a b => G z b * X b a) ?_ (B := Bg * Bx) ?_
      · exact (hGz.comp continuous_snd).mul (hX.comp (continuous_snd.prodMk continuous_fst))
      · intro a b
        rw [abs_mul]
        exact mul_le_mul (hGB z b) (hXB b a) (abs_nonneg _) hBg
    refine sdg_integrable_of_bdd (hSc.pow 2) (B := (Bg * Bx) ^ 2) (fun z' => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (sdg_int_const_bound (μ := μ)
      (F := fun w' => G z w' * X w' z') (fun w' => by
        rw [abs_mul]; exact mul_le_mul (hGB z w') (hXB w' z') (abs_nonneg _) hBg)) 2
  have hQi : Integrable (fun z' => ∫ w', |X w' z'| * G z w' ^ 2 ∂μ) μ :=
    sdg_integrable_of_bdd hQc (B := Bx * Bg ^ 2) hQb
  have hLQi : Integrable (fun z' => L * ∫ w', |X w' z'| * G z w' ^ 2 ∂μ) μ := hQi.const_mul L
  -- Fubini: `∫ Q ≤ L M`
  have hQle : ∫ z', ∫ w', |X w' z'| * G z w' ^ 2 ∂μ ∂μ ≤ L * M := by
    have hF2 : Continuous (fun p : Phase × Phase => (fun a b => |X b a| * G z b ^ 2) p.1 p.2) :=
      (hX.comp (continuous_snd.prodMk continuous_fst)).abs.mul
        ((hGz.comp continuous_snd).pow 2)
    have hFB : ∀ a b : Phase, |(fun a b => |X b a| * G z b ^ 2) a b| ≤ Bx * Bg ^ 2 := fun a b => by
      show |(|X b a| * G z b ^ 2)| ≤ Bx * Bg ^ 2
      rw [abs_mul, abs_abs, abs_pow]
      exact mul_le_mul (hXB b a) (pow_le_pow_left₀ (abs_nonneg _) (hGB z b) 2) (by positivity) hBx
    have hswap : ∫ z', ∫ w', |X w' z'| * G z w' ^ 2 ∂μ ∂μ = ∫ w', ∫ z', |X w' z'| * G z w' ^ 2 ∂μ ∂μ :=
      integral_integral_swap (f := fun a b => |X b a| * G z b ^ 2) (sdg_prod_int hF2 hFB)
    rw [hswap]
    simp only [integral_mul_const]
    have hcont1 : Continuous (fun w' => ∫ z', |X w' z'| ∂μ) :=
      sdg_cont_param (μ := μ) (F := fun a b => |X a b|) (hX.abs) (B := Bx) (fun a b => by
        rw [abs_abs]; exact hXB a b)
    have hwi : Integrable (fun w' => (∫ z', |X w' z'| ∂μ) * G z w' ^ 2) μ := by
      refine sdg_integrable_of_bdd (hcont1.mul (hGz.pow 2)) (B := Bx * Bg ^ 2) (fun w' => ?_)
      rw [abs_mul, abs_pow]
      have h2 : |∫ z', |X w' z'| ∂μ| ≤ Bx := by
        have := sdg_int_const_bound (μ := μ) (F := fun z' => |X w' z'|) (fun z' => by
          rw [abs_abs]; exact hXB w' z')
        exact this
      exact mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg _) (hGB z w') 2) (by positivity) hBx
    have hG2 : Integrable (fun w' => G z w' ^ 2) μ :=
      sdg_integrable_of_bdd (hGz.pow 2) (B := Bg ^ 2) (fun w' => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGB z w') 2)
    calc ∫ w', (∫ z', |X w' z'| ∂μ) * G z w' ^ 2 ∂μ ≤ ∫ w', L * G z w' ^ 2 ∂μ :=
          integral_mono hwi (hG2.const_mul L)
          (fun w' => mul_le_mul_of_nonneg_right (hL' w') (sq_nonneg _))
      _ = L * ∫ w', G z w' ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ L * M := mul_le_mul_of_nonneg_left (hM z) hL0
  calc ∫ z', (∫ w', G z w' * X w' z' ∂μ) ^ 2 ∂μ
      ≤ ∫ z', L * ∫ w', |X w' z'| * G z w' ^ 2 ∂μ ∂μ :=
        integral_mono hS2i hLQi hpt
    _ = L * ∫ z', ∫ w', |X w' z'| * G z w' ^ 2 ∂μ ∂μ := integral_const_mul _ _
    _ ≤ L * (L * M) := mul_le_mul_of_nonneg_left hQle hL0
    _ = L ^ 2 * M := by ring

end RieszChaos.ProofsB
