module

public import CoulombCutoff.Long.S4Pair.SecondMomentLeafAux2

/-! # Part F, Section 2: the mean-field square of the exterior kernel (step S2, file ExtMean)

Helper prefix `xm_`.  Let `U : Phase → Phase → ℝ` be jointly measurable, bounded by `B`, centred
in the second variable, with the moment bounds `M` (`L¹`, both variables) and `v` (`L²`, both
variables).  For a finite set `J` of labels and a sample `Z`, the square of the mean-field sum
`P(z) = ∑_{k∈J} U(z, Z_k)` has `∫ P² dμ(z) = ∑_{k∈J} G(Z_k,Z_k) + 2 ∑_{k<l∈J} G(Z_k,Z_l)` with the
Gram kernel `G(z',z'') = ∫ U(z,z') U(z,z'') dμ(z)`, which is symmetric and centred.  The
off-diagonal part is controlled by the sub-family tail bound `smla2_glz_sub` (`eq:glz`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

open CoulombCutoff

/-- Gram kernel `G(z', z'') = ∫ U(w, z') U(w, z'') dμ(w)`. -/
noncomputable def xm_G (μ : Measure Phase) (U : Phase → Phase → ℝ) (z' z'' : Phase) : ℝ :=
  ∫ w, U w z' * U w z'' ∂μ

/-- Bounded measurable real functions are integrable on a finite measure. -/
lemma xm_int_of_bdd {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]
    {f : β → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    simpa using hC x)

/-- Weighted Cauchy-Schwarz: `(∫ f g)² ≤ (∫ |f|)(∫ |f| g²)`, pointwise quadratic argument. -/
lemma xm_cs {β : Type*} [MeasurableSpace β] {ν : Measure β} {f g : β → ℝ}
    (hA : Integrable (fun w => |f w|) ν) (hJ : Integrable (fun w => |f w| * g w ^ 2) ν)
    (hI : Integrable (fun w => f w * g w) ν) :
    (∫ w, f w * g w ∂ν) ^ 2 ≤ (∫ w, |f w| ∂ν) * ∫ w, |f w| * g w ^ 2 ∂ν := by
  set A := ∫ w, |f w| ∂ν with hAdef
  set I := ∫ w, f w * g w ∂ν with hIdef
  set J := ∫ w, |f w| * g w ^ 2 ∂ν with hJdef
  have hA0 : 0 ≤ A := integral_nonneg fun w => abs_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ J - 2 * t * I + t ^ 2 * A := by
    intro t
    have hpt : ∀ w, 0 ≤ |f w| * g w ^ 2 - 2 * t * (f w * g w) + t ^ 2 * |f w| := by
      intro w
      rcases le_total 0 (f w) with h | h
      · rw [abs_of_nonneg h]
        nlinarith [sq_nonneg (g w - t), mul_nonneg h (sq_nonneg (g w - t))]
      · rw [abs_of_nonpos h]
        nlinarith [sq_nonneg (g w + t), mul_nonneg (neg_nonneg.2 h) (sq_nonneg (g w + t))]
    have hint : 0 ≤ ∫ w, (|f w| * g w ^ 2 - 2 * t * (f w * g w) + t ^ 2 * |f w|) ∂ν :=
      integral_nonneg fun w => hpt w
    have hsplit : ∫ w, (|f w| * g w ^ 2 - 2 * t * (f w * g w) + t ^ 2 * |f w|) ∂ν =
        J - 2 * t * I + t ^ 2 * A := by
      have h1 : Integrable (fun w => 2 * t * (f w * g w)) ν := hI.const_mul (2 * t)
      have h2 : Integrable (fun w => t ^ 2 * |f w|) ν := hA.const_mul (t ^ 2)
      have h3 : Integrable (fun w => |f w| * g w ^ 2 - 2 * t * (f w * g w)) ν := hJ.sub h1
      rw [integral_add h3 h2, integral_sub hJ h1, integral_const_mul, integral_const_mul]
    linarith [hsplit ▸ hint]
  rcases eq_or_lt_of_le hA0 with hA00 | hApos
  · -- `A = 0`: then `I = 0`
    have hI0 : I = 0 := by
      by_contra hne
      have h1 := hquad ((J + 1) / (2 * I))
      rw [← hA00] at h1
      have : 2 * ((J + 1) / (2 * I)) * I = J + 1 := by
        field_simp
      nlinarith [h1, this]
    rw [hI0, ← hA00]
    simp
  · have h1 := hquad (I / A)
    have hA' : A ≠ 0 := hApos.ne'
    have : J - 2 * (I / A) * I + (I / A) ^ 2 * A = J - I ^ 2 / A := by
      field_simp
      ring
    rw [this] at h1
    have h2 : I ^ 2 / A ≤ J := by linarith
    rw [div_le_iff₀ hApos] at h2
    linarith

lemma xm_G_symm (μ : Measure Phase) (U : Phase → Phase → ℝ) (x y : Phase) :
    xm_G μ U x y = xm_G μ U y x := by
  simp only [xm_G, mul_comm]

lemma xm_sec_meas {U : Phase → Phase → ℝ} (hU : Measurable (Function.uncurry U)) (z : Phase) :
    Measurable (fun w => U w z) :=
  hU.comp (measurable_id.prodMk measurable_const)

lemma xm_G_meas {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) :
    Measurable (Function.uncurry (xm_G μ U)) := by
  have hF : Measurable (fun q : (Phase × Phase) × Phase => U q.2 q.1.1 * U q.2 q.1.2) := by
    have h1 : Measurable (fun q : (Phase × Phase) × Phase => U q.2 q.1.1) :=
      hU.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    have h2 : Measurable (fun q : (Phase × Phase) × Phase => U q.2 q.1.2) :=
      hU.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact h1.mul h2
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

lemma xm_G_bdd {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) {B M : ℝ} (hB : ∀ z z', |U z z'| ≤ B)
    (hM2 : ∀ z', ∫ z, |U z z'| ∂μ ≤ M) (z' z'' : Phase) :
    |xm_G μ U z' z''| ≤ B * M := by
  unfold xm_G
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hm1 : Measurable (fun w => U w z') := xm_sec_meas hU z'
  have hm2 : Measurable (fun w => U w z'') := xm_sec_meas hU z''
  have hi1 : Integrable (fun w => |U w z'|) μ :=
    xm_int_of_bdd hm1.abs (C := B) (fun w => by rw [abs_abs]; exact hB _ _)
  have hi2 : Integrable (fun w => U w z' * U w z'') μ :=
    xm_int_of_bdd (hm1.mul hm2) (C := B * B) (fun w => by
      rw [abs_mul]; exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hB0)
  have hpt : ∀ w, |U w z' * U w z''| ≤ B * |U w z'| := fun w => by
    rw [abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _ _) (abs_nonneg _)
  calc |∫ w, U w z' * U w z'' ∂μ| ≤ ∫ w, |U w z' * U w z''| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ w, B * |U w z'| ∂μ := integral_mono hi2.abs (hi1.const_mul B) hpt
    _ = B * ∫ w, |U w z'| ∂μ := integral_const_mul _ _
    _ ≤ B * M := mul_le_mul_of_nonneg_left (hM2 z') hB0

lemma xm_G_centre {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) {B : ℝ} (hB : ∀ z z', |U z z'| ≤ B)
    (hc : ∀ z, ∫ z', U z z' ∂μ = 0) (z' : Phase) : ∫ z'', xm_G μ U z' z'' ∂μ = 0 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hF : Measurable (Function.uncurry fun (z'' : Phase) (w : Phase) => U w z' * U w z'') := by
    have h1 : Measurable (fun p : Phase × Phase => U p.2 z') :=
      hU.comp (measurable_snd.prodMk measurable_const)
    have h2 : Measurable (fun p : Phase × Phase => U p.2 p.1) :=
      hU.comp (measurable_snd.prodMk measurable_fst)
    exact h1.mul h2
  have hint : Integrable (Function.uncurry fun (z'' : Phase) (w : Phase) => U w z' * U w z'')
      (μ.prod μ) := xm_int_of_bdd hF (C := B * B) (fun p => by
        show |U p.2 z' * U p.2 p.1| ≤ B * B
        rw [abs_mul]; exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hB0)
  unfold xm_G
  rw [integral_integral_swap hint]
  simp only [integral_const_mul, hc, mul_zero, integral_zero]

lemma xm_meas_int {α : Type*} [MeasurableSpace α] {μ : Measure Phase} [IsProbabilityMeasure μ]
    {F : α → Phase → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun x => ∫ w, F x w ∂μ) :=
  (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

lemma xm_G_row {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) {B M v : ℝ} (hB : ∀ z z', |U z z'| ≤ B)
    (hM2 : ∀ z', ∫ z, |U z z'| ∂μ ≤ M) (hM0 : 0 ≤ M) (hv0 : 0 ≤ v)
    (hv1 : ∀ z, ∫ z', U z z' ^ 2 ∂μ ≤ v) (z' : Phase) :
    ∫ z'', xm_G μ U z' z'' ^ 2 ∂μ ≤ M ^ 2 * v := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hm1 : Measurable (fun w => U w z') := xm_sec_meas hU z'
  have hiA : Integrable (fun w => |U w z'|) μ :=
    xm_int_of_bdd hm1.abs (C := B) (fun w => by rw [abs_abs]; exact hB _ _)
  have hsq : ∀ x w, U w x ^ 2 ≤ B ^ 2 := fun x w => by
    have h := hB w x
    nlinarith [abs_nonneg (U w x), sq_abs (U w x)]
  have hJ2 : ∀ x, Integrable (fun w => |U w z'| * U w x ^ 2) μ := fun x =>
    xm_int_of_bdd (hm1.abs.mul ((xm_sec_meas hU x).pow_const 2)) (C := B * B ^ 2) (fun w => by
      rw [abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (U w x))]
      exact mul_le_mul (hB _ _) (hsq _ _) (sq_nonneg _) hB0)
  have hI : ∀ x, Integrable (fun w => U w z' * U w x) μ := fun x =>
    xm_int_of_bdd (hm1.mul (xm_sec_meas hU x)) (C := B * B) (fun w => by
      rw [abs_mul]; exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hB0)
  have hK0 : ∀ x, 0 ≤ ∫ w, |U w z'| * U w x ^ 2 ∂μ := fun x =>
    integral_nonneg fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hpt : ∀ x, xm_G μ U z' x ^ 2 ≤ M * ∫ w, |U w z'| * U w x ^ 2 ∂μ := by
    intro x
    have hcs := xm_cs (f := fun w => U w z') (g := fun w => U w x) hiA (hJ2 x) (hI x)
    have h1 : xm_G μ U z' x ^ 2 ≤ (∫ w, |U w z'| ∂μ) * ∫ w, |U w z'| * U w x ^ 2 ∂μ := hcs
    exact h1.trans (mul_le_mul_of_nonneg_right (hM2 z') (hK0 x))
  have hKm : Measurable (fun x => ∫ w, |U w z'| * U w x ^ 2 ∂μ) :=
    xm_meas_int (F := fun x w => |U w z'| * U w x ^ 2) (by
      have h1 : Measurable (fun p : Phase × Phase => |U p.2 z'|) :=
        (hU.comp (measurable_snd.prodMk measurable_const)).abs
      have h2 : Measurable (fun p : Phase × Phase => U p.2 p.1 ^ 2) :=
        (hU.comp (measurable_snd.prodMk measurable_fst)).pow_const 2
      exact h1.mul h2)
  have hKint : Integrable (fun x => ∫ w, |U w z'| * U w x ^ 2 ∂μ) μ :=
    xm_int_of_bdd hKm (C := B ^ 2 * M) (fun x => by
      rw [abs_of_nonneg (hK0 x)]
      have h1 : ∫ w, |U w z'| * U w x ^ 2 ∂μ ≤ ∫ w, B ^ 2 * |U w z'| ∂μ := by
        refine integral_mono (hJ2 x) (hiA.const_mul _) fun w => ?_
        rw [mul_comm (B ^ 2)]
        exact mul_le_mul_of_nonneg_left (hsq _ _) (abs_nonneg _)
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hM2 z') (sq_nonneg B)))
  have hmain : ∫ x, xm_G μ U z' x ^ 2 ∂μ ≤ ∫ x, M * ∫ w, |U w z'| * U w x ^ 2 ∂μ ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (hKint.const_mul M) (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hmain
  have hswap : ∫ x, ∫ w, |U w z'| * U w x ^ 2 ∂μ ∂μ = ∫ w, |U w z'| * ∫ x, U w x ^ 2 ∂μ ∂μ := by
    have hf : Integrable (Function.uncurry fun (x : Phase) (w : Phase) => |U w z'| * U w x ^ 2)
        (μ.prod μ) := by
      refine xm_int_of_bdd (C := B * B ^ 2) ?_ (fun p => ?_)
      · have h1 : Measurable (fun p : Phase × Phase => |U p.2 z'|) :=
          (hU.comp (measurable_snd.prodMk measurable_const)).abs
        have h2 : Measurable (fun p : Phase × Phase => U p.2 p.1 ^ 2) :=
          (hU.comp (measurable_snd.prodMk measurable_fst)).pow_const 2
        exact h1.mul h2
      · show |(|U p.2 z'| * U p.2 p.1 ^ 2)| ≤ B * B ^ 2
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        exact mul_le_mul (hB _ _) (hsq _ _) (sq_nonneg _) hB0
    rw [integral_integral_swap hf]
    simp_rw [integral_const_mul]
  have hw : ∫ w, |U w z'| * ∫ x, U w x ^ 2 ∂μ ∂μ ≤ ∫ w, |U w z'| * v ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w =>
      mul_nonneg (abs_nonneg _) (integral_nonneg fun x => sq_nonneg _))
      (hiA.mul_const v) (Filter.Eventually.of_forall fun w => ?_)
    exact mul_le_mul_of_nonneg_left (hv1 w) (abs_nonneg _)
  have hwv : ∫ w, |U w z'| * v ∂μ = (∫ w, |U w z'| ∂μ) * v := integral_mul_const _ _
  rw [hswap] at hmain
  have hfin : ∫ x, xm_G μ U z' x ^ 2 ∂μ ≤ M * ((∫ w, |U w z'| ∂μ) * v) := by
    rw [hwv] at hw
    exact hmain.trans (mul_le_mul_of_nonneg_left hw hM0)
  have hmv : (∫ w, |U w z'| ∂μ) * v ≤ M * v := mul_le_mul_of_nonneg_right (hM2 z') hv0
  calc ∫ z'', xm_G μ U z' z'' ^ 2 ∂μ ≤ M * ((∫ w, |U w z'| ∂μ) * v) := hfin
    _ ≤ M * (M * v) := mul_le_mul_of_nonneg_left hmv hM0
    _ = M ^ 2 * v := by ring


lemma xm_G_L1 {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) {B M : ℝ} (hB : ∀ z z', |U z z'| ≤ B)
    (hM1 : ∀ z, ∫ z', |U z z'| ∂μ ≤ M) (hM2 : ∀ z', ∫ z, |U z z'| ∂μ ≤ M) (hM0 : 0 ≤ M)
    (z : Phase) : ∫ z', |xm_G μ U z z'| ∂μ ≤ M * M := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hF : Measurable (Function.uncurry fun (z' : Phase) (w : Phase) => |U w z| * |U w z'|) := by
    have h1 : Measurable (fun p : Phase × Phase => |U p.2 z|) :=
      (hU.comp (measurable_snd.prodMk measurable_const)).abs
    have h2 : Measurable (fun p : Phase × Phase => |U p.2 p.1|) :=
      (hU.comp (measurable_snd.prodMk measurable_fst)).abs
    exact h1.mul h2
  have hFint : Integrable (Function.uncurry fun (z' : Phase) (w : Phase) => |U w z| * |U w z'|)
      (μ.prod μ) := xm_int_of_bdd hF (C := B * B) (fun p => by
        show |(|U p.2 z| * |U p.2 p.1|)| ≤ B * B
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hB0)
  have hKm : Measurable (fun z' => ∫ w, |U w z| * |U w z'| ∂μ) :=
    xm_meas_int (F := fun z' w => |U w z| * |U w z'|) hF
  have hKb : ∀ z', ∫ w, |U w z| * |U w z'| ∂μ ≤ B * B := fun z' => by
    calc ∫ w, |U w z| * |U w z'| ∂μ ≤ ∫ w, B * B ∂μ := by
          refine integral_mono (xm_int_of_bdd ((xm_sec_meas hU z).abs.mul
            (xm_sec_meas hU z').abs) (C := B * B) (fun w => ?_)) (integrable_const _)
            (fun w => ?_)
          · rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
            exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hB0
          · exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hB0
      _ = B * B := by simp
  have hKint : Integrable (fun z' => ∫ w, |U w z| * |U w z'| ∂μ) μ :=
    xm_int_of_bdd hKm (C := B * B) (fun z' => by
      rw [abs_of_nonneg (integral_nonneg fun w => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hKb z')
  have hGint : Integrable (fun z' => |xm_G μ U z z'|) μ :=
    xm_int_of_bdd (xm_G_meas hU |>.comp (measurable_const.prodMk measurable_id) |>.abs)
      (C := B * M) (fun z' => by
        rw [abs_abs]; exact xm_G_bdd hU hB hM2 z z')
  have h1 : ∀ z', |xm_G μ U z z'| ≤ ∫ w, |U w z| * |U w z'| ∂μ := fun z' => by
    unfold xm_G
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    simp only [abs_mul]
  have hint1 : Integrable (fun w => |U w z| * M) μ :=
    xm_int_of_bdd ((xm_sec_meas hU z).abs.mul_const M) (C := B * M) (fun w => by
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) hM0)]
      exact mul_le_mul_of_nonneg_right (hB _ _) hM0)
  calc ∫ z', |xm_G μ U z z'| ∂μ ≤ ∫ z', ∫ w, |U w z| * |U w z'| ∂μ ∂μ :=
        integral_mono hGint hKint h1
    _ = ∫ w, |U w z| * ∫ z', |U w z'| ∂μ ∂μ := by
        rw [integral_integral_swap hFint]
        simp_rw [integral_const_mul]
    _ ≤ ∫ w, |U w z| * M ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w =>
          mul_nonneg (abs_nonneg _) (integral_nonneg fun z' => abs_nonneg _)) hint1
          (Filter.Eventually.of_forall fun w => ?_)
        exact mul_le_mul_of_nonneg_left (hM1 w) (abs_nonneg _)
    _ = (∫ w, |U w z| ∂μ) * M := integral_mul_const _ _
    _ ≤ M * M := mul_le_mul_of_nonneg_right (hM2 z) hM0

lemma xm_glz_bounds {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) {B M v : ℝ} (hB : ∀ z z', |U z z'| ≤ B)
    (hc : ∀ z, ∫ z', U z z' ∂μ = 0)
    (hM1 : ∀ z, ∫ z', |U z z'| ∂μ ≤ M) (hM2 : ∀ z', ∫ z, |U z z'| ∂μ ≤ M)
    (hM0 : 0 ≤ M) (hv0 : 0 ≤ v) (hv1 : ∀ z, ∫ z', U z z' ^ 2 ∂μ ≤ v) :
    GLZBounds μ (xm_G μ U) (Real.sqrt (M ^ 2 * v)) (M * M) (Real.sqrt (M ^ 2 * v)) (B * M) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hcol : ∀ z', ∫ z, |xm_G μ U z z'| ∂μ ≤ M * M := fun z' => by
    calc ∫ z, |xm_G μ U z z'| ∂μ = ∫ z, |xm_G μ U z' z| ∂μ := by
          congr 1; funext z; rw [xm_G_symm μ U z z']
      _ ≤ M * M := xm_G_L1 hU hB hM1 hM2 hM0 z'
  obtain ⟨h1, h2, h3, h4⟩ := glz_norms_of_bounds μ (xm_G μ U) (xm_G_meas hU)
    (A := M * M) (R := M ^ 2 * v) (S := B * M) (mul_self_nonneg M)
    (fun z => xm_G_L1 hU hB hM1 hM2 hM0 z) hcol
    (fun z => xm_G_row hU hB hM2 hM0 hv0 hv1 z) (fun z z' => xm_G_bdd hU hB hM2 z z')
  refine ⟨xm_G_meas hU, fun x y => xm_G_symm μ U x y, fun z => xm_G_centre hU hB hc z,
    Real.sqrt_nonneg _, mul_self_nonneg M, Real.sqrt_nonneg _, mul_nonneg hB0 hM0, h1, h2, h3, h4⟩


/-- Splitting a symmetric double sum over `J × J` into the diagonal and twice the strict upper
triangle. -/
lemma xm_split {N : ℕ} (J : Finset (Fin N)) (g : Fin N → Fin N → ℝ)
    (hg : ∀ k l, g k l = g l k) :
    ∑ k ∈ J, ∑ l ∈ J, g k l =
      ∑ k ∈ J, g k k + 2 * ∑ k ∈ J, ∑ l ∈ J.filter (fun l => k < l), g k l := by
  have hsplit : ∀ k l, g k l = (if l = k then g k k else 0) + (if k < l then g k l else 0) +
      (if l < k then g k l else 0) := by
    intro k l
    rcases lt_trichotomy k l with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_gt h, ne_of_gt h]
    · subst h; simp
    · simp [h, ne_of_gt h, not_lt_of_gt h, ne_of_lt h]
  have hC : ∑ k ∈ J, ∑ l ∈ J, (if l < k then g k l else 0) =
      ∑ k ∈ J, ∑ l ∈ J, (if k < l then g k l else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hg k l]
  have hA : ∑ k ∈ J, ∑ l ∈ J, (if l = k then g k k else 0) = ∑ k ∈ J, g k k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [hk]
  have hB : ∑ k ∈ J, ∑ l ∈ J, (if k < l then g k l else 0) =
      ∑ k ∈ J, ∑ l ∈ J.filter (fun l => k < l), g k l := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_filter]
  calc ∑ k ∈ J, ∑ l ∈ J, g k l
      = ∑ k ∈ J, ∑ l ∈ J, ((if l = k then g k k else 0) + (if k < l then g k l else 0) +
          (if l < k then g k l else 0)) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← hsplit]
    _ = ∑ k ∈ J, g k k + 2 * ∑ k ∈ J, ∑ l ∈ J.filter (fun l => k < l), g k l := by
        simp only [Finset.sum_add_distrib]
        rw [hA, hC, hB]
        ring


/-- Expansion of the square of the mean-field sum: `∫ P² dμ = ∑_{k,l ∈ J} G(Z_k, Z_l)`. -/
lemma xm_expand {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) {B : ℝ} (hB : ∀ z z', |U z z'| ≤ B) {N : ℕ}
    (J : Finset (Fin N)) (Z : Fin N → Phase) :
    ∫ z, (∑ k ∈ J, U z (Z k)) ^ 2 ∂μ = ∑ k ∈ J, ∑ l ∈ J, xm_G μ U (Z k) (Z l) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hint : ∀ x y : Phase, Integrable (fun z => U z x * U z y) μ := fun x y =>
    xm_int_of_bdd ((xm_sec_meas hU x).mul (xm_sec_meas hU y)) (C := B * B) (fun z => by
      rw [abs_mul]; exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hB0)
  have hint2 : ∀ k ∈ J, Integrable (fun z => ∑ l ∈ J, U z (Z k) * U z (Z l)) μ := fun k _ =>
    integrable_finsetSum _ (fun l _ => hint _ _)
  calc ∫ z, (∑ k ∈ J, U z (Z k)) ^ 2 ∂μ
      = ∫ z, ∑ k ∈ J, ∑ l ∈ J, U z (Z k) * U z (Z l) ∂μ := by
        congr 1; funext z; rw [sq, Finset.sum_mul_sum]
    _ = ∑ k ∈ J, ∫ z, ∑ l ∈ J, U z (Z k) * U z (Z l) ∂μ := integral_finsetSum _ hint2
    _ = ∑ k ∈ J, ∑ l ∈ J, xm_G μ U (Z k) (Z l) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ (fun l _ => hint _ _)]
        rfl

/-- The `m`-th mean-field square is controlled by the diagonal and the off-diagonal sub-family
tail bound.  Output: a good set with `Pr(complement) ≤ e^{-q}`, and on it
`∫ P² ≤ N v + K (N √q √(M² v) + N q M² + √N q^{3/2} √(M² v) + q² B M)`. -/
theorem xm_mean {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) {B M v : ℝ} (hB : ∀ z z', |U z z'| ≤ B)
    (hc : ∀ z, ∫ z', U z z' ∂μ = 0)
    (hM1 : ∀ z, ∫ z', |U z z'| ∂μ ≤ M) (hM2 : ∀ z', ∫ z, |U z z'| ∂μ ≤ M)
    (hv1 : ∀ z, ∫ z', U z z' ^ 2 ∂μ ≤ v) (hv2 : ∀ z', ∫ z, U z z' ^ 2 ∂μ ≤ v)
    (hM0 : 0 < M) (hv0 : 0 < v) (N : ℕ) (J : Finset (Fin N)) (q : ℝ) (hq : 2 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ Gs : Set (Fin N → Phase), MeasurableSet Gs ∧
      Measure.pi (fun _ : Fin N => μ) Gsᶜ ≤ ENNReal.ofReal (Real.exp (-q)) ∧
      ∀ Z ∈ Gs, ∫ z, (∑ k ∈ J, U z (Z k)) ^ 2 ∂μ ≤
        N * v + K * (N * Real.sqrt q * Real.sqrt (M ^ 2 * v) + N * q * (M * M) +
          Real.sqrt N * (q * Real.sqrt q) * Real.sqrt (M ^ 2 * v) + q ^ 2 * (B * M)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  obtain ⟨Cg, hCg, hsub⟩ := smla2_glz_sub
  have hK0 : 0 ≤ 8 * Real.exp 1 * Cg := mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) hCg.le
  refine ⟨8 * Real.exp 1 * Cg, hK0, ?_⟩
  have hGB := xm_glz_bounds hU hB hc hM1 hM2 hM0.le hv0.le hv1
  set a := Real.sqrt (M ^ 2 * v) with ha_def
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = M ^ 2 * v := Real.sq_sqrt (by positivity)
  have hapos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hRHS_nn : 0 ≤ (N : ℝ) * Real.sqrt q * a + N * q * (M * M) +
      Real.sqrt N * (q * Real.sqrt q) * a + q ^ 2 * (B * M) := by
    have hBM : 0 ≤ B * M := mul_nonneg hB0 hM0.le
    have hq0 : 0 ≤ q := by linarith
    have h1 : 0 ≤ (N : ℝ) * Real.sqrt q * a :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) ha0
    have h2 : 0 ≤ (N : ℝ) * q * (M * M) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq0) (mul_self_nonneg M)
    have h3 : 0 ≤ Real.sqrt N * (q * Real.sqrt q) * a :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hq0 (Real.sqrt_nonneg _))) ha0
    have h4 : 0 ≤ q ^ 2 * (B * M) := mul_nonneg (sq_nonneg _) hBM
    linarith
  rcases Finset.eq_empty_or_nonempty J with hJe | hJne
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, fun Z _ => ?_⟩
    · rw [Set.compl_univ, measure_empty]
      exact zero_le
    · rw [hJe]
      simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hv0.le) (mul_nonneg hK0 hRHS_nn)
  have hm1 : 1 ≤ J.card := Finset.card_pos.mpr hJne
  have hmR1 : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hm1
  have hmN : (J.card : ℝ) ≤ N := by
    have h := Finset.card_le_univ J
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hq0 : 0 ≤ q := by linarith
  set s := Real.sqrt q with hs_def
  have hs2 : s ^ 2 = q := Real.sq_sqrt hq0
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  set r := Real.sqrt (J.card : ℝ) with hr_def
  have hr2 : r ^ 2 = (J.card : ℝ) := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hBM : 0 ≤ B * M := mul_nonneg hB0 hM0.le
  set X := q * s * a / r with hX_def
  set Y := q ^ 2 * (B * M) / (J.card : ℝ) with hY_def
  set T := s * a + q * (M * M) + X + Y with hT_def
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg (mul_nonneg hq0 hs0.le) ha0) hr0.le
  have hY0 : 0 ≤ Y := div_nonneg (mul_nonneg (sq_nonneg _) hBM) (by linarith)
  have hsa0 : 0 ≤ s * a := mul_nonneg hs0.le ha0
  have hqMM0 : 0 ≤ q * (M * M) := mul_nonneg hq0 (mul_self_nonneg M)
  have hT1 : s * a ≤ T := by rw [hT_def]; linarith
  have hT2 : q * (M * M) ≤ T := by rw [hT_def]; linarith
  have hT3 : X ≤ T := by rw [hT_def]; linarith
  have hT4 : Y ≤ T := by rw [hT_def]; linarith
  have hTpos : 0 < T := lt_of_lt_of_le (mul_pos hs0 hapos) hT1
  have hET : 0 ≤ 4 * Real.exp 1 * Cg := mul_nonneg (by positivity) hCg.le
  set u := 4 * Real.exp 1 * Cg * T with hu_def
  have hu_ge : ∀ x : ℝ, x ≤ T → 4 * Real.exp 1 * Cg * x ≤ u := fun x hx =>
    mul_le_mul_of_nonneg_left hx hET
  have hu_pos : 0 < u := mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) hCg) hTpos
  have hh1 : 16 * Real.exp 1 ^ 2 * Cg ^ 2 * q * a ^ 2 ≤ u ^ 2 := by
    have e1 : 16 * Real.exp 1 ^ 2 * Cg ^ 2 * q * a ^ 2 = (4 * Real.exp 1 * Cg * (s * a)) ^ 2 := by
      rw [← hs2]; ring
    rw [e1]
    exact pow_le_pow_left₀ (mul_nonneg hET hsa0) (hu_ge _ hT1) 2
  have hh2 : 4 * Real.exp 1 * Cg * q * (M * M) ≤ u := by
    calc 4 * Real.exp 1 * Cg * q * (M * M) = 4 * Real.exp 1 * Cg * (q * (M * M)) := by ring
      _ ≤ u := hu_ge _ hT2
  have hh3 : 16 * Real.exp 1 ^ 2 * Cg ^ 2 * q ^ 3 * a ^ 2 ≤ (J.card : ℝ) * u ^ 2 := by
    have hXr : X * r = q * s * a := div_mul_cancel₀ _ hr0.ne'
    have e1 : (J.card : ℝ) * (4 * Real.exp 1 * Cg * X) ^ 2 =
        16 * Real.exp 1 ^ 2 * Cg ^ 2 * q ^ 3 * a ^ 2 := by
      rw [← hr2]
      calc r ^ 2 * (4 * Real.exp 1 * Cg * X) ^ 2 = 16 * Real.exp 1 ^ 2 * Cg ^ 2 * (X * r) ^ 2 := by
            ring
        _ = 16 * Real.exp 1 ^ 2 * Cg ^ 2 * (q * s * a) ^ 2 := by rw [hXr]
        _ = 16 * Real.exp 1 ^ 2 * Cg ^ 2 * q ^ 3 * a ^ 2 := by rw [← hs2]; ring
    rw [← e1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hET hX0) (hu_ge _ hT3) 2)
      (Nat.cast_nonneg _)
  have hh4 : 4 * Real.exp 1 * Cg * q ^ 2 * (B * M) ≤ (J.card : ℝ) * u := by
    have hYm : Y * (J.card : ℝ) = q ^ 2 * (B * M) := div_mul_cancel₀ _ (by linarith)
    calc 4 * Real.exp 1 * Cg * q ^ 2 * (B * M) = 4 * Real.exp 1 * Cg * (Y * (J.card : ℝ)) := by
          rw [hYm]; ring
      _ = (J.card : ℝ) * (4 * Real.exp 1 * Cg * Y) := by ring
      _ ≤ (J.card : ℝ) * u := mul_le_mul_of_nonneg_left (hu_ge _ hT4) (Nat.cast_nonneg _)
  have hprob := hsub μ (xm_G μ U) hGB N J hm1 q hq u hu_pos hh1 hh2 hh3 hh4
  have hG_le_v : ∀ z, xm_G μ U z z ≤ v := fun z => by
    have e : xm_G μ U z z = ∫ w, U w z ^ 2 ∂μ := by
      unfold xm_G; congr 1; funext w; ring
    rw [e]; exact hv2 z
  set Gs : Set (Fin N → Phase) := {Z | ∫ z, (∑ k ∈ J, U z (Z k)) ^ 2 ∂μ ≤
    (J.card : ℝ) * v + 2 * (J.card : ℝ) * u} with hGs_def
  refine ⟨Gs, ?_, ?_, ?_⟩
  · have hFm : Measurable (fun p : (Fin N → Phase) × Phase => (∑ k ∈ J, U p.2 (p.1 k)) ^ 2) := by
      have hsum : Measurable (fun p : (Fin N → Phase) × Phase => ∑ k ∈ J, U p.2 (p.1 k)) :=
        Finset.measurable_sum _ fun k _ =>
          hU.comp (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))
      exact hsum.pow_const 2
    have hmeas : Measurable (fun Z : Fin N → Phase => ∫ z, (∑ k ∈ J, U z (Z k)) ^ 2 ∂μ) :=
      xm_meas_int (μ := μ) (F := fun (Z : Fin N → Phase) (z : Phase) => (∑ k ∈ J, U z (Z k)) ^ 2) hFm
    exact measurableSet_le hmeas measurable_const
  · refine le_trans (measure_mono ?_) hprob
    intro Z hZ
    simp only [hGs_def, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hZ
    have hexp := xm_expand (μ := μ) hU hB J Z
    rw [xm_split J (fun k l => xm_G μ U (Z k) (Z l)) (fun k l => xm_G_symm μ U (Z k) (Z l))]
      at hexp
    have hdiag : ∑ k ∈ J, xm_G μ U (Z k) (Z k) ≤ (J.card : ℝ) * v := by
      calc ∑ k ∈ J, xm_G μ U (Z k) (Z k) ≤ ∑ k ∈ J, v :=
            Finset.sum_le_sum fun k _ => hG_le_v (Z k)
        _ = (J.card : ℝ) * v := by rw [Finset.sum_const, nsmul_eq_mul]
    have hSgt : (J.card : ℝ) * u < ∑ k ∈ J, ∑ l ∈ J.filter (fun l => k < l), xm_G μ U (Z k) (Z l) := by
      linarith
    have hmpos : (0 : ℝ) < (J.card : ℝ) := by linarith
    show u ≤ |((J.card : ℕ) : ℝ)⁻¹ * ∑ k ∈ J, ∑ l ∈ J.filter (fun l => k < l), xm_G μ U (Z k) (Z l)|
    calc u ≤ ((J.card : ℕ) : ℝ)⁻¹ * ∑ k ∈ J, ∑ l ∈ J.filter (fun l => k < l), xm_G μ U (Z k) (Z l) := by
          rw [inv_mul_eq_div, le_div_iff₀ hmpos]; linarith
      _ ≤ _ := le_abs_self _
  · intro Z hZ
    simp only [hGs_def, Set.mem_setOf_eq] at hZ
    have hmT : (J.card : ℝ) * T = (J.card : ℝ) * (s * a) + (J.card : ℝ) * (q * (M * M)) +
        r * (q * s * a) + q ^ 2 * (B * M) := by
      have hXr : X * r = q * s * a := div_mul_cancel₀ _ hr0.ne'
      have hYm : Y * (J.card : ℝ) = q ^ 2 * (B * M) := div_mul_cancel₀ _ (by linarith)
      rw [hT_def]
      calc (J.card : ℝ) * (s * a + q * (M * M) + X + Y)
          = (J.card : ℝ) * (s * a) + (J.card : ℝ) * (q * (M * M)) + r ^ 2 * X +
            Y * (J.card : ℝ) := by rw [← hr2]; ring
        _ = _ := by
          rw [hYm]
          have : r ^ 2 * X = r * (q * s * a) := by rw [← hXr]; ring
          rw [this]
    have hr_le : r ≤ Real.sqrt N := Real.sqrt_le_sqrt hmN
    have hkey : (J.card : ℝ) * T ≤ (N : ℝ) * s * a + (N : ℝ) * (q * (M * M)) +
        Real.sqrt N * (q * s * a) + q ^ 2 * (B * M) := by
      rw [hmT]
      have e1 : (J.card : ℝ) * (s * a) ≤ (N : ℝ) * (s * a) :=
        mul_le_mul_of_nonneg_right hmN hsa0
      have e2 : (J.card : ℝ) * (q * (M * M)) ≤ (N : ℝ) * (q * (M * M)) :=
        mul_le_mul_of_nonneg_right hmN hqMM0
      have e3 : r * (q * s * a) ≤ Real.sqrt N * (q * s * a) :=
        mul_le_mul_of_nonneg_right hr_le (by positivity)
      nlinarith [e1, e2, e3]
    have hu2 : 2 * (J.card : ℝ) * u = 8 * Real.exp 1 * Cg * ((J.card : ℝ) * T) := by
      rw [hu_def]; ring
    have hvN : (J.card : ℝ) * v ≤ (N : ℝ) * v := mul_le_mul_of_nonneg_right hmN hv0.le
    have hfin : 8 * Real.exp 1 * Cg * ((J.card : ℝ) * T) ≤
        8 * Real.exp 1 * Cg * ((N : ℝ) * s * a + (N : ℝ) * (q * (M * M)) +
          Real.sqrt N * (q * s * a) + q ^ 2 * (B * M)) :=
      mul_le_mul_of_nonneg_left hkey hK0
    have hstmt : (N : ℝ) * s * a + (N : ℝ) * (q * (M * M)) + Real.sqrt N * (q * s * a) +
        q ^ 2 * (B * M) = (N : ℝ) * Real.sqrt q * a + N * q * (M * M) +
          Real.sqrt N * (q * Real.sqrt q) * a + q ^ 2 * (B * M) := by
      rw [← hs_def]; ring
    rw [hstmt] at hfin
    linarith [hZ, hu2, hfin, hvN]


end ChaosF.Proofs
