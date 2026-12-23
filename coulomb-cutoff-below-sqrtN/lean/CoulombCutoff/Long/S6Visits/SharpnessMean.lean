module

public import CoulombCutoff.Infra.Potential.CutoffError
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import CoulombCutoff.Infra.VP.Transport
public import CoulombCutoff.Long.S1Intro.Remark9Aux
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import CoulombCutoff.Long.S6Visits.SharpnessDefs
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Metric

/-!
# Sharpness: the conditional mean of the remaining force error (rev3 §6.2, L2163-2174)

`sharp_rem_mean : SharpRemMean` is proved here. For a fixed time, the cutoff force on `q` from the
particles outside `S` is split into a centred i.i.d. fluctuation over the marks (controlled by the
second moment of the single-particle law, giving the `η` term), a bias of order `ε²` from
`norm_kernelConv_sub_cutoffConv_le`, and the cost `ε / (ε + |·|)³` whose integral is `O(√ε)`.
The constants are uniform in `f`, `φ`, `N`, `S`, `q` and `τ`.
-/

@[expose] public section

namespace CoulombCutoff

/-- Integrability of `u ↦ ((1 + ‖u‖)⁴)⁻¹` on `ℝ³`. -/
lemma sharp_H_integrable : Integrable (fun u : Pos => ((1 + ‖u‖) ^ 4)⁻¹) := by
  have h := integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Pointwise bound `‖Kε x‖² ≤ 16 (1 + C₀²) ((ε + ‖x‖)⁴)⁻¹` for a cutoff kernel (`ω = ±1`). -/
lemma sharp_kernel_sq_le {ω ε C₀ : ℝ} (hω : ω = 1 ∨ ω = -1) {Kε : Pos → Pos} (hε : 0 < ε)
    (hK : IsCutoffKernel ω ε C₀ Kε) (x : Pos) :
    ‖Kε x‖ ^ 2 ≤ 16 * (1 + C₀ ^ 2) * ((ε + ‖x‖) ^ 4)⁻¹ := by
  have hω2 : ω ^ 2 = 1 := by rcases hω with rfl | rfl <;> norm_num
  have hpos : 0 < ((ε + ‖x‖) ^ 4)⁻¹ ∨ (ε + ‖x‖) ^ 4 = 0 := by
    left; have : 0 < ε + ‖x‖ := by positivity
    positivity
  by_cases hx : ε ≤ ‖x‖
  · rw [hK.eq_outside x hx]
    have hn : 0 < ‖x‖ := lt_of_lt_of_le hε hx
    have hnorm : ‖coulombKernel ω x‖ = (‖x‖ ^ 2)⁻¹ := by
      unfold coulombKernel
      rw [norm_smul, norm_mul, norm_inv, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [abs_of_nonneg (norm_nonneg x)]
      have hω' : |ω| = 1 := by rcases hω with rfl | rfl <;> norm_num
      rw [hω', one_mul]
      field_simp
    rw [hnorm]
    have h16 : (ε + ‖x‖) ^ 4 ≤ 16 * ‖x‖ ^ 4 := by
      have h1 : ε + ‖x‖ ≤ 2 * ‖x‖ := by linarith
      have h2 : (ε + ‖x‖) ^ 4 ≤ (2 * ‖x‖) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      nlinarith [h2]
    have hA : ((16 * ‖x‖ ^ 4))⁻¹ ≤ ((ε + ‖x‖) ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) h16
    have hC : (0 : ℝ) ≤ 16 * (1 + C₀ ^ 2) := by positivity
    have heq : ((‖x‖ ^ 2)⁻¹) ^ 2 = 16 * ((16 * ‖x‖ ^ 4))⁻¹ := by
      field_simp
    rw [heq]
    have hnn : 0 ≤ ((16 * ‖x‖ ^ 4))⁻¹ := by positivity
    nlinarith [hA, hC, sq_nonneg C₀]
  · have hx' : ‖x‖ < ε := not_le.mp hx
    have hx0 : ‖x‖ ≤ ε := hx'.le
    have hb := hK.norm_le x
    have hC0 : C₀ * (ε ^ 3)⁻¹ * ‖x‖ ≤ |C₀| * (ε ^ 3)⁻¹ * ε := by
      have h1 : C₀ * (ε ^ 3)⁻¹ ≤ |C₀| * (ε ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
      have h2 : 0 ≤ |C₀| * (ε ^ 3)⁻¹ := by positivity
      calc C₀ * (ε ^ 3)⁻¹ * ‖x‖ ≤ |C₀| * (ε ^ 3)⁻¹ * ‖x‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ |C₀| * (ε ^ 3)⁻¹ * ε := mul_le_mul_of_nonneg_left hx0 h2
    have hsq : ‖Kε x‖ ^ 2 ≤ (|C₀| * (ε ^ 3)⁻¹ * ε) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hb.trans hC0) 2
    have hbig : ((16 * ε ^ 4))⁻¹ ≤ ((ε + ‖x‖) ^ 4)⁻¹ := by
      apply inv_anti₀ (by positivity)
      have h1 : ε + ‖x‖ ≤ 2 * ε := by linarith
      have h2 : (ε + ‖x‖) ^ 4 ≤ (2 * ε) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      nlinarith [h2]
    have heq : (|C₀| * (ε ^ 3)⁻¹ * ε) ^ 2 = C₀ ^ 2 * (16 * ε ^ 4)⁻¹ * 16 := by
      rw [mul_pow, mul_pow, sq_abs]; field_simp
    rw [heq] at hsq
    have hnn : 0 ≤ ((ε + ‖x‖) ^ 4)⁻¹ := by positivity
    have hC : (0 : ℝ) ≤ 16 * (1 + C₀ ^ 2) := by positivity
    have hK2 : (0 : ℝ) ≤ (16 * ε ^ 4)⁻¹ := by positivity
    nlinarith [hsq, hbig, hC, sq_nonneg C₀, mul_nonneg (sq_nonneg C₀) hK2]

/-- Scaling of the weight: `∫ ((ε + ‖x‖)⁴)⁻¹ dx = ε⁻¹ ∫ ((1 + ‖u‖)⁴)⁻¹ du`. -/
lemma sharp_weight_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ x : Pos, ((ε + ‖x‖) ^ 4)⁻¹ = ε⁻¹ * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹ := by
  have hpt : ∀ x : Pos, ((ε + ‖x‖) ^ 4)⁻¹ = (ε ^ 4)⁻¹ * ((1 + ‖ε⁻¹ • x‖) ^ 4)⁻¹ := by
    intro x
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul]
  have hs := Measure.integral_comp_smul (volume : Measure Pos)
    (fun u : Pos => ((1 + ‖u‖) ^ 4)⁻¹) ε⁻¹
  rw [hs]
  have hfr : Module.finrank ℝ Pos = 3 := by simp
  rw [hfr, abs_of_pos (by positivity : (0 : ℝ) < (ε⁻¹ ^ 3)⁻¹), smul_eq_mul]
  field_simp

/-- Polynomial inequality `a b⁵ ≤ (a² + b²)³` for `a, b ≥ 0`. -/
lemma sharp_aux_poly {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ^ 5 ≤ (a ^ 2 + b ^ 2) ^ 3 := by
  rcases le_total a b with h | h
  · have h1 : (b ^ 2) ^ 3 ≤ (a ^ 2 + b ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    have h2 : a * b ^ 5 ≤ b * b ^ 5 := mul_le_mul_of_nonneg_right h (by positivity)
    nlinarith
  · have h1 : (a ^ 2) ^ 3 ≤ (a ^ 2 + b ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    have h2 : a * b ^ 5 ≤ a * a ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h 5) ha
    nlinarith

/-- Majorant: `ε / (ε + r)³ ≤ √ε r^{-5/2}` for `ε, r > 0` (used for the cutoff correction). -/
lemma sharp_majorant {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ε / (ε + r) ^ 3 ≤ Real.sqrt ε * r ^ (-(5 / 2 : ℝ)) := by
  set u := Real.sqrt r with hu
  set s := Real.sqrt ε with hs
  have hu0 : 0 < u := Real.sqrt_pos.mpr hr
  have hs0 : 0 < s := Real.sqrt_pos.mpr hε
  have hr' : r = u ^ 2 := (Real.sq_sqrt hr.le).symm
  have hε' : ε = s ^ 2 := (Real.sq_sqrt hε.le).symm
  have hrpow : r ^ (-(5 / 2 : ℝ)) = (u ^ 5)⁻¹ := by
    rw [hr', ← Real.rpow_two, ← Real.rpow_mul hu0.le]
    have h5 : (2 : ℝ) * -(5 / 2) = -((5 : ℕ) : ℝ) := by norm_num
    rw [h5, Real.rpow_neg hu0.le, Real.rpow_natCast]
  rw [hrpow, hε', hr']
  have hp := sharp_aux_poly hs0.le hu0.le
  have hu5 : 0 < u ^ 5 := by positivity
  have hpos : 0 < (s ^ 2 + u ^ 2) ^ 3 := by positivity
  have hmain : s ^ 2 * u ^ 5 ≤ s * (s ^ 2 + u ^ 2) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hp hs0.le]
  rw [div_le_iff₀ hpos]
  rw [show s * (u ^ 5)⁻¹ * (s ^ 2 + u ^ 2) ^ 3 = (s * (s ^ 2 + u ^ 2) ^ 3) / u ^ 5 by ring]
  rw [le_div_iff₀ hu5]
  exact hmain

/-- The weight `|x|^{-5/2}` against a bounded nonnegative integrable density `ρ` on `ℝ³`:
`∫ |x|^{-5/2} ρ(x) dx ≤ 8π R + ∫ ρ`, where `0 ≤ ρ ≤ R` (used for the cutoff correction). -/
lemma sharp_rpow_integrable_bound {ρ : Pos → ℝ} {R : ℝ} (hm : Measurable ρ)
    (h0 : ∀ x, 0 ≤ ρ x) (hR : ∀ x, ρ x ≤ R) (hint : Integrable ρ) :
    Integrable (fun x : Pos => ‖x‖ ^ (-(5 / 2 : ℝ)) * ρ x) ∧
      ∫ x, ‖x‖ ^ (-(5 / 2 : ℝ)) * ρ x ≤ 8 * Real.pi * R + ∫ x, ρ x := by
  set g : Pos → ℝ := (ball (0 : Pos) 1).indicator (fun x => ‖x‖ ^ (-(5 / 2 : ℝ))) with hg
  have hgint : Integrable g :=
    (integrableOn_rpow_norm_ball (s := 5 / 2) (by norm_num) one_pos).integrable_indicator
      measurableSet_ball
  have hpt : ∀ x : Pos, ‖x‖ ^ (-(5 / 2 : ℝ)) * ρ x ≤ R * g x + ρ x := by
    intro x
    by_cases hx : ‖x‖ < 1
    · have hgx : g x = ‖x‖ ^ (-(5 / 2 : ℝ)) := by
        simp [hg, Metric.mem_ball, dist_zero_right, hx]
      rw [hgx]
      have : ‖x‖ ^ (-(5 / 2 : ℝ)) * ρ x ≤ ‖x‖ ^ (-(5 / 2 : ℝ)) * R :=
        mul_le_mul_of_nonneg_left (hR x) (Real.rpow_nonneg (norm_nonneg _) _)
      nlinarith [h0 x]
    · have hgx : g x = 0 := by
        simp [hg, Metric.mem_ball, dist_zero_right, hx]
      rw [hgx]
      have hle : ‖x‖ ^ (-(5 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (not_lt.mp hx) (by norm_num)
      have : ‖x‖ ^ (-(5 / 2 : ℝ)) * ρ x ≤ 1 * ρ x :=
        mul_le_mul_of_nonneg_right hle (h0 x)
      linarith
  have hmeas : Measurable (fun x : Pos => ‖x‖ ^ (-(5 / 2 : ℝ)) * ρ x) :=
    (measurable_norm.pow_const _).mul hm
  have hint2 : Integrable (fun x : Pos => ‖x‖ ^ (-(5 / 2 : ℝ)) * ρ x) := by
    refine Integrable.mono' ((hgint.const_mul R).add hint) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 := hpt x
    have h2 : 0 ≤ ‖x‖ ^ (-(5 / 2 : ℝ)) * ρ x :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (h0 x)
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    exact h1
  refine ⟨hint2, ?_⟩
  have hmono := integral_mono hint2 ((hgint.const_mul R).add hint)
    (fun x => hpt x)
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hgint.const_mul R) hint, integral_const_mul] at hmono
  have hG : ∫ x, g x = 8 * Real.pi := by
    rw [hg, integral_indicator measurableSet_ball]
    rw [integral_rpow_norm_ball (s := 5 / 2) (by norm_num) one_pos]
    norm_num
    ring
  rw [hG] at hmono
  linarith

/-- Evaluation marginal of a product probability measure. -/
lemma sharp_pi_integral_eval {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (i : Fin N) (h : α → ℝ) (hh : Measurable h) :
    ∫ ω, h (ω i) ∂(Measure.pi fun _ : Fin N => μ) = ∫ z, h z ∂μ := by
  have hm : Measurable (fun ω : Fin N → α => ω i) := measurable_pi_apply i
  have hmap : Measure.map (fun ω : Fin N → α => ω i) (Measure.pi fun _ : Fin N => μ) = μ := by
    rw [Measure.pi_map_eval]
    simp
  have := integral_map (μ := Measure.pi fun _ : Fin N => μ) hm.aemeasurable
    (hh.aestronglyMeasurable)
  rw [hmap] at this
  exact this.symm

/-- Real-valued second moment of a sum of centred i.i.d. bounded variables. -/
lemma sharp_pi_sum_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (G : α → ℝ) (hG : Measurable G) (B : ℝ) (hGB : ∀ z, |G z| ≤ B)
    (J : Finset (Fin N)) :
    ∫ ω, (∑ j ∈ J, (G (ω j) - ∫ z, G z ∂μ)) ^ 2 ∂(Measure.pi fun _ : Fin N => μ) =
      (J.card : ℝ) * ∫ z, (G z - ∫ z, G z ∂μ) ^ 2 ∂μ := by
  set m := ∫ z, G z ∂μ with hm
  set P := Measure.pi fun _ : Fin N => μ with hP
  have hBm : |m| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := G) (C := B)
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hGB z)
    simpa [hm, Real.norm_eq_abs] using this
  have hV : ∀ j : Fin N, Measurable (fun ω : Fin N → α => G (ω j) - m) :=
    fun j => (hG.comp (measurable_pi_apply j)).sub_const m
  have hVb : ∀ (j : Fin N) (ω : Fin N → α), |G (ω j) - m| ≤ 2 * B := fun j ω => by
    have h1 := hGB (ω j)
    have h2 := abs_sub (G (ω j)) m
    linarith
  have hGj : ∀ j : Fin N, Integrable (fun ω : Fin N → α => G (ω j)) P := fun j =>
    Integrable.of_bound (hG.comp (measurable_pi_apply j)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hGB (ω j))
  have hcentre : ∀ j : Fin N, ∫ ω, (G (ω j) - m) ∂P = 0 := by
    intro j
    rw [integral_sub (hGj j) (integrable_const m), sharp_pi_integral_eval μ j G hG]
    simp [hm]
  have hprod : ∀ i j : Fin N,
      Integrable (fun ω : Fin N → α => (G (ω i) - m) * (G (ω j) - m)) P := fun i j =>
    Integrable.of_bound ((hV i).mul (hV j)).aestronglyMeasurable (4 * B ^ 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hVb i ω
        have h2 := hVb j ω
        have h4 : |G (ω i) - m| * |G (ω j) - m| ≤ (2 * B) * (2 * B) :=
          mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
        nlinarith)
  have hind : iIndepFun (fun (j : Fin N) (ω : Fin N → α) => G (ω j)) P :=
    iIndepFun_pi (X := fun _ => G) (fun _ => hG.aemeasurable)
  have hcross : ∀ i j : Fin N, i ≠ j →
      ∫ ω, (G (ω i) - m) * (G (ω j) - m) ∂P = 0 := by
    intro i j hij
    have hi := (hind.indepFun hij).comp (measurable_sub_const m) (measurable_sub_const m)
    have key : ∫ ω, (G (ω i) - m) * (G (ω j) - m) ∂P =
        (∫ ω, (G (ω i) - m) ∂P) * ∫ ω, (G (ω j) - m) ∂P :=
      hi.integral_mul_eq_mul_integral (hV i).aestronglyMeasurable (hV j).aestronglyMeasurable
    rw [key, hcentre i, zero_mul]
  have hdiag : ∀ j : Fin N, ∫ ω, (G (ω j) - m) * (G (ω j) - m) ∂P =
      ∫ z, (G z - m) ^ 2 ∂μ := by
    intro j
    have := sharp_pi_integral_eval μ j (fun z => (G z - m) ^ 2)
      ((hG.sub_const m).pow_const 2)
    simp only [sq] at this ⊢
    exact this
  have hexp : (fun ω : Fin N → α => (∑ j ∈ J, (G (ω j) - m)) ^ 2) =
      fun ω => ∑ i ∈ J, ∑ j ∈ J, (G (ω i) - m) * (G (ω j) - m) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum]
  · have hsum : ∀ i ∈ J, ∫ ω, ∑ j ∈ J, (G (ω i) - m) * (G (ω j) - m) ∂P =
        ∫ z, (G z - m) ^ 2 ∂μ := by
      intro i hi
      rw [integral_finsetSum]
      · rw [Finset.sum_eq_single i]
        · exact hdiag i
        · intro j _ hji; exact hcross i j (Ne.symm hji)
        · intro h; exact absurd hi h
      · intro j _; exact hprod i j
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul]
  · intro i _
    exact integrable_finsetSum _ (fun j _ => hprod i j)

/-- Vector second moment of a sum of centred i.i.d. bounded `Pos`-valued variables:
`E ‖∑_{j ∈ J} (G(ω j) - E G)‖² = |J| E ‖G - E G‖²` (coordinatewise, from `sharp_pi_sum_sq`). -/
lemma sharp_pi_sum_norm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (G : α → EuclideanSpace ℝ (Fin 3))
    (hG : Measurable G) (B : ℝ) (hGB : ∀ z, ‖G z‖ ≤ B) (J : Finset (Fin N)) :
    ∫ ω, ‖∑ j ∈ J, (G (ω j) - ∫ z, G z ∂μ)‖ ^ 2 ∂(Measure.pi fun _ : Fin N => μ) =
      (J.card : ℝ) * ∫ z, ‖G z - ∫ z, G z ∂μ‖ ^ 2 ∂μ := by
  set m := ∫ z, G z ∂μ with hm
  set P := Measure.pi fun _ : Fin N => μ with hP
  have hGint : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun z => by simpa using hGB z)
  have hproj : ∀ c : Fin 3, ∀ x : EuclideanSpace ℝ (Fin 3),
      (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x = x c :=
    fun c x => by simp
  have hsq : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 = ∑ c : Fin 3, (x c) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hLbd : ∀ (c : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), |x c| ≤ ‖x‖ := fun c x => by
    have := PiLp.norm_apply_le x c
    simpa [Real.norm_eq_abs] using this
  have hmc : ∀ c : Fin 3, m c = ∫ z, G z c ∂μ := by
    intro c
    have := (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).integral_comp_comm hGint
    simp only [hproj] at this
    exact this.symm
  have hcoordB : ∀ c : Fin 3, ∀ z, |G z c| ≤ B := fun c z => (hLbd c (G z)).trans (hGB z)
  have hcoordM : ∀ c : Fin 3, Measurable (fun z => G z c) := fun c =>
    (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).measurable.comp hG
  have hreal : ∀ c : Fin 3,
      ∫ ω, (∑ j ∈ J, (G (ω j) c - ∫ z, G z c ∂μ)) ^ 2 ∂P =
        (J.card : ℝ) * ∫ z, (G z c - ∫ z, G z c ∂μ) ^ 2 ∂μ := fun c =>
    sharp_pi_sum_sq μ (fun z => G z c) (hcoordM c) B (fun z => hcoordB c z) J
  have hexp : ∀ ω : Fin N → α, ‖∑ j ∈ J, (G (ω j) - m)‖ ^ 2 =
      ∑ c : Fin 3, (∑ j ∈ J, (G (ω j) c - ∫ z, G z c ∂μ)) ^ 2 := by
    intro ω
    rw [hsq]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 : (∑ j ∈ J, (G (ω j) - m)) c = ∑ j ∈ J, (G (ω j) c - ∫ z, G z c ∂μ) := by
      rw [← hproj, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub, hproj, hproj, hmc]
    rw [h1]
  have hexpm : ∀ z, ‖G z - m‖ ^ 2 = ∑ c : Fin 3, (G z c - ∫ z, G z c ∂μ) ^ 2 := by
    intro z
    rw [hsq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [PiLp.sub_apply, hmc]
  have hbndμ : ∀ c : Fin 3, ∀ z, |G z c - ∫ z, G z c ∂μ| ≤ B + |∫ z, G z c ∂μ| :=
    fun c z => (abs_sub _ _).trans (by linarith [hcoordB c z])
  have hint_μ : ∀ c : Fin 3, Integrable (fun z => (G z c - ∫ z, G z c ∂μ) ^ 2) μ := by
    intro c
    refine Integrable.of_bound (((hcoordM c).sub_const _).pow_const 2).aestronglyMeasurable
      ((B + |∫ z, G z c ∂μ|) ^ 2) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (G z c - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbndμ c z) 2
  have hsumb : ∀ c : Fin 3, ∀ ω : Fin N → α,
      |∑ j ∈ J, (G (ω j) c - ∫ z, G z c ∂μ)| ≤ (J.card : ℝ) * (B + |∫ z, G z c ∂μ|) := by
    intro c ω
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := Finset.sum_le_sum (s := J) (fun j _ => hbndμ c (ω j))
    simpa [Finset.sum_const, nsmul_eq_mul, mul_add] using h
  have hint : ∀ c : Fin 3, Integrable
      (fun ω : Fin N → α => (∑ j ∈ J, (G (ω j) c - ∫ z, G z c ∂μ)) ^ 2) P := by
    intro c
    have hmeasS : Measurable (fun ω : Fin N → α => ∑ j ∈ J, (G (ω j) c - ∫ z, G z c ∂μ)) :=
      Finset.measurable_sum J fun j _ => ((hcoordM c).comp (measurable_pi_apply j)).sub_const _
    refine Integrable.of_bound (hmeasS.pow_const 2).aestronglyMeasurable
      (((J.card : ℝ) * (B + |∫ z, G z c ∂μ|)) ^ 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (∑ j ∈ J, _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsumb c ω) 2
  have hLHS : ∫ ω, ‖∑ j ∈ J, (G (ω j) - m)‖ ^ 2 ∂P =
      ∑ c : Fin 3, (J.card : ℝ) * ∫ z, (G z c - ∫ z, G z c ∂μ) ^ 2 ∂μ := by
    simp only [hexp]
    rw [integral_finsetSum _ fun c _ => hint c]
    refine Finset.sum_congr rfl fun c _ => hreal c
  rw [hLHS]
  simp only [hexpm]
  rw [integral_finsetSum _ fun c _ => hint_μ c, Finset.mul_sum]

/-- The field is Lipschitz on `[-1, T+1]`, from the uniform bound on its derivative. -/
lemma sharp_field_lipschitz {ω : ℝ} {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {n T C α : ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hb : VPBoundsLong ω W n f φ T C α)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) :
    LipschitzWith (Real.toNNReal C) (selfField ω f t) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ((hb.field_contDiff t ht).differentiable
    (by norm_num)) fun x => ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
  exact (hb.fderiv_field_le t ht x).trans (le_max_left _ _)

/-- Law of the position of a particle: `∫ h(φ_{t,0} z)_x dμ₀ = ∫ ρ_t(x) h(x) dx` (Liouville,
rev3 §6.2): the image of `f_in dz` under `φ_{t,0}` is `f_t dz`
    (`map_characteristic_eq_of_lipschitzOn`),
then Fubini in `(x, v)`. -/
lemma sharp_law {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {n T C α : ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hb : VPBoundsLong ω W n f φ T C α) {fin : Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ) (hf0 : f 0 = fin)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (h : Pos → E) (hh : Measurable h) (B : ℝ) (hB : ∀ x, ‖h x‖ ≤ B) :
    ∫ z, h (φ t 0 z).1 ∂(initialMeasure fin) = ∫ x, spatialDensity f t x • h x := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hmap := map_characteristic_eq_of_lipschitzOn hω hf
    (K := Real.toNNReal C) (a := -1) (b := T + 1)
    (fun s hs => sharp_field_lipschitz hb hs) hφ (s := t) (t := 0) ht h0
  have hinit : initialMeasure fin = volume.withDensity fun z => ENNReal.ofReal (f 0 z) := by
    unfold initialMeasure; rw [hf0]
  have hcont : Continuous (fun z : Phase => φ t 0 z) :=
    (IsVlasovCharacteristic.continuous hω hf hφ).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hmeash : Measurable (fun w : Phase => h w.1) := hh.comp measurable_fst
  have e1 : ∫ z, h (φ t 0 z).1 ∂(volume.withDensity fun z => ENNReal.ofReal (f 0 z)) =
      ∫ w, h w.1 ∂(Measure.map (φ t 0) (volume.withDensity fun z => ENNReal.ofReal (f 0 z))) :=
    (integral_map hcont.measurable.aemeasurable hmeash.aestronglyMeasurable).symm
  rw [hinit, e1, hmap]
  have hnn : ∀ z, 0 ≤ f t z := fun z => hf.nonneg t z
  have hfm : Measurable (fun z : Phase => f t z) :=
    (hf.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have e2 : (fun z => ENNReal.ofReal (f t z)) = fun z => ((Real.toNNReal (f t z) : NNReal) :
      ENNReal) :=
    rfl
  rw [e2, integral_withDensity_eq_integral_smul (f := fun z => Real.toNNReal (f t z))
    hfm.real_toNNReal]
  have hIg : Integrable (fun w : Phase => ‖f t w‖) volume := (hf.integrable t).norm
  have hI : Integrable (fun w : Phase => f t w • h w.1) volume := by
    have hmeasS : Measurable (fun w : Phase => f t w • h w.1) :=
      Measurable.smul hfm hmeash
    refine Integrable.mono' (hIg.const_mul B) hmeasS.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB w.1) (norm_nonneg (f t w))
  simp_rw [NNReal.smul_def, Real.coe_toNNReal _ (hnn _)]
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hI)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [spatialDensity]
  rw [integral_smul_const]

/-- The spatial density is Lipschitz on `[-1, T+1]`, from the uniform bound on its derivative. -/
lemma sharp_density_lipschitz {ω : ℝ} {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {n T C α : ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hb : VPBoundsLong ω W n f φ T C α)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) :
    LipschitzWith (Real.toNNReal C) (spatialDensity f t) := by
  obtain ⟨hC1, hbd⟩ := hb.density_grad_le t ht
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (hC1.differentiable one_ne_zero) fun x => ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
  exact (hbd x).trans (le_max_left _ _)

/-- Jensen for the square: `∫ X ≤ √(∫ X²)` for a probability measure and `X ≥ 0` bounded. -/
lemma sharp_integral_le_sqrt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure
    P]
    (X : Ω → ℝ) (hX : Measurable X) (B : ℝ) (hB : ∀ ω, |X ω| ≤ B) :
    ∫ ω, X ω ∂P ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) := by
  have hint : Integrable X P := Integrable.of_bound hX.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hB ω)
  have hint2 : Integrable (fun ω => X ω ^ 2) P := Integrable.of_bound (hX.pow_const
      2).aestronglyMeasurable
    (B ^ 2) (Filter.Eventually.of_forall fun ω => by
      have := pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rwa [sq_abs] at this)
  set c := ∫ ω, X ω ∂P with hc
  have hsq : ∫ ω, (X ω - c) ^ 2 ∂P = ∫ ω, X ω ^ 2 ∂P - c ^ 2 := by
    have e : (fun ω => (X ω - c) ^ 2) = fun ω => (X ω ^ 2 - 2 * c * X ω) + c ^ 2 := by
      funext ω; ring
    have hI1 : Integrable (fun ω => X ω ^ 2 - 2 * c * X ω) P :=
      hint2.sub (hint.const_mul (2 * c))
    rw [e, integral_add hI1 (integrable_const (c ^ 2)),
      integral_sub hint2 (hint.const_mul (2 * c)), integral_const_mul, integral_const]
    simp
    ring
  have hnn : 0 ≤ ∫ ω, (X ω - c) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hle : c ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P := by linarith
  calc c ≤ |c| := le_abs_self c
    _ = Real.sqrt (c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
    _ ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) := Real.sqrt_le_sqrt hle

/-- Fluctuation of the normalised sum of centred i.i.d. variables: `E‖N⁻¹ ∑_{j∈J}(G(ω j) − EG)‖
≤ (N⁻¹ (2 E‖G‖² + 2 ‖EG‖²))^{1/2}` (Jensen and `sharp_pi_sum_norm_sq`). -/
lemma sharp_fluct_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (G : α → EuclideanSpace ℝ (Fin 3)) (hG : Measurable G) (B : ℝ)
    (hB0 : 0 ≤ B) (hGB : ∀ z, ‖G z‖ ≤ B) (J : Finset (Fin N)) (hJ : J.card ≤ N) :
    ∫ ω, ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (G (ω j) - ∫ z, G z ∂μ)‖ ∂(Measure.pi fun _ : Fin N => μ) ≤
      Real.sqrt ((N : ℝ)⁻¹ * (2 * ∫ z, ‖G z‖ ^ 2 ∂μ + 2 * ‖∫ z, G z ∂μ‖ ^ 2)) := by
  set m := ∫ z, G z ∂μ with hm
  set P := Measure.pi fun _ : Fin N => μ with hP
  have hGint : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun z => by simpa using hGB z)
  have hmB : ‖m‖ ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := G) (C := B)
      (Filter.Eventually.of_forall fun z => by simpa using hGB z)
    simpa [hm] using this
  have hmeasV : ∀ j : Fin N, Measurable (fun ω : Fin N → α => G (ω j) - m) :=
    fun j => (hG.comp (measurable_pi_apply j)).sub_const m
  have hmeasS : Measurable (fun ω : Fin N → α => ∑ j ∈ J, (G (ω j) - m)) :=
    Finset.measurable_sum J fun j _ => hmeasV j
  have hX : Measurable (fun ω : Fin N → α => ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (G (ω j) - m)‖) :=
    (hmeasS.const_smul ((N : ℝ)⁻¹)).norm
  have hterm : ∀ (j : Fin N) (ω : Fin N → α), ‖G (ω j) - m‖ ≤ 2 * B := fun j ω => by
    have h1 := hGB (ω j)
    have h2 := norm_sub_le (G (ω j)) m
    linarith
  have hXB : ∀ ω : Fin N → α, |‖(N : ℝ)⁻¹ • ∑ j ∈ J, (G (ω j) - m)‖| ≤ 2 * B := fun ω => by
    rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hS : ‖∑ j ∈ J, (G (ω j) - m)‖ ≤ (J.card : ℝ) * (2 * B) := by
      refine (norm_sum_le _ _).trans ?_
      have := Finset.sum_le_sum (s := J) (fun j _ => hterm j ω)
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hJN : (J.card : ℝ) ≤ N := by exact_mod_cast hJ
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ J, (G (ω j) - m)‖ ≤ (N : ℝ)⁻¹ * ((J.card : ℝ) * (2 * B)) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * B)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
      _ = 2 * B := by field_simp
  -- Jensen
  have hjen := sharp_integral_le_sqrt (Measure.pi fun _ : Fin N => μ) _ hX (2 * B) hXB
  -- second moment
  have hsq : ∀ ω : Fin N → α, ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (G (ω j) - m)‖ ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * ‖∑ j ∈ J, (G (ω j) - m)‖ ^ 2 := fun ω => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hI2 : ∫ ω, ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (G (ω j) - m)‖ ^ 2 ∂P =
      (N : ℝ)⁻¹ ^ 2 * ((J.card : ℝ) * ∫ z, ‖G z - m‖ ^ 2 ∂μ) := by
    simp only [hsq]
    rw [integral_const_mul, sharp_pi_sum_norm_sq μ G hG B hGB J]
  -- pointwise and integrated bound for the variance
  have hpt : ∀ z, ‖G z - m‖ ^ 2 ≤ 2 * ‖G z‖ ^ 2 + 2 * ‖m‖ ^ 2 := fun z => by
    have h1 : ‖G z - m‖ ≤ ‖G z‖ + ‖m‖ := norm_sub_le _ _
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖G z‖ - ‖m‖)]
  have hGsq : Integrable (fun z => ‖G z‖ ^ 2) μ := Integrable.of_bound
    ((hG.norm).pow_const 2).aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hGB z) 2)
  have hVsq : ∫ z, ‖G z - m‖ ^ 2 ∂μ ≤ 2 * ∫ z, ‖G z‖ ^ 2 ∂μ + 2 * ‖m‖ ^ 2 := by
    have hmono := integral_mono (μ := μ)
      (f := fun z => ‖G z - m‖ ^ 2) (g := fun z => 2 * ‖G z‖ ^ 2 + 2 * ‖m‖ ^ 2)
      (Integrable.of_bound ((hG.sub_const m).norm.pow_const 2).aestronglyMeasurable
        ((B + ‖m‖) ^ 2) (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hGB z])) 2))
      (((hGsq.const_mul 2).add (integrable_const _)))
      (fun z => hpt z)
    rw [integral_add (hGsq.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const] at hmono
    simpa using hmono
  have hN2 : (N : ℝ)⁻¹ ^ 2 * ((J.card : ℝ) * ∫ z, ‖G z - m‖ ^ 2 ∂μ) ≤
      (N : ℝ)⁻¹ * (2 * ∫ z, ‖G z‖ ^ 2 ∂μ + 2 * ‖m‖ ^ 2) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hJN : (J.card : ℝ) ≤ N := by exact_mod_cast hJ
    have hnn : 0 ≤ ∫ z, ‖G z - m‖ ^ 2 ∂μ := integral_nonneg fun z => sq_nonneg _
    have hJ' : (N : ℝ)⁻¹ ^ 2 * (J.card : ℝ) ≤ (N : ℝ)⁻¹ := by
      rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
      have : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hNpos.ne'
      nlinarith [this]
    calc (N : ℝ)⁻¹ ^ 2 * ((J.card : ℝ) * ∫ z, ‖G z - m‖ ^ 2 ∂μ)
        = ((N : ℝ)⁻¹ ^ 2 * (J.card : ℝ)) * ∫ z, ‖G z - m‖ ^ 2 ∂μ := by ring
      _ ≤ (N : ℝ)⁻¹ * ∫ z, ‖G z - m‖ ^ 2 ∂μ := mul_le_mul_of_nonneg_right hJ' hnn
      _ ≤ (N : ℝ)⁻¹ * (2 * ∫ z, ‖G z‖ ^ 2 ∂μ + 2 * ‖m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hVsq (by positivity)
  calc ∫ ω, ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (G (ω j) - m)‖ ∂P
      ≤ Real.sqrt (∫ ω, ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (G (ω j) - m)‖ ^ 2 ∂P) := hjen
    _ ≤ Real.sqrt ((N : ℝ)⁻¹ * (2 * ∫ z, ‖G z‖ ^ 2 ∂μ + 2 * ‖m‖ ^ 2)) :=
        Real.sqrt_le_sqrt (hI2 ▸ hN2)

/-- The weight `((ε + ‖x‖)⁴)⁻¹` written through the unit weight `((1+‖u‖)⁴)⁻¹`. -/
lemma sharp_weight_eq {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ((ε + ‖x‖) ^ 4)⁻¹ = (ε ^ 4)⁻¹ * ((1 + ‖ε⁻¹ • x‖) ^ 4)⁻¹ := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
  field_simp

/-- Integrability of the weight `((ε + ‖x‖)⁴)⁻¹`. -/
lemma sharp_weight_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : Pos => ((ε + ‖x‖) ^ 4)⁻¹) := by
  have hH := sharp_H_integrable.comp_smul (R := ε⁻¹) (inv_ne_zero hε.ne')
  have := hH.const_mul (ε ^ 4)⁻¹
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [sharp_weight_eq hε x]

/-- Second moment of the cutoff kernel against a bounded density:
`∫ ‖Kε(ξ - x)‖² ρ(x) dx ≤ R · 16 (1 + C₀²) ε⁻¹ ∫ ((1+‖u‖)⁴)⁻¹` (rev3 §6.2; the bound `ε⁻¹` is the
`η²`-scale of the fluctuation). -/
lemma sharp_kernel_moment {ω ε C₀ : ℝ} (hω : ω = 1 ∨ ω = -1) (hε : 0 < ε) {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) (ξ : Pos) {ρ : Pos → ℝ} (hm : Measurable ρ)
    (h0 : ∀ x, 0 ≤ ρ x) {R : ℝ} (hR : ∀ x, ρ x ≤ R) :
    ∫ x, ‖Kε (ξ - x)‖ ^ 2 * ρ x ≤
      R * (16 * (1 + C₀ ^ 2) * (ε⁻¹ * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹)) := by
  have hRnn : 0 ≤ R := le_trans (h0 0) (hR 0)
  have hKc : Continuous Kε := hK.continuous
  set W : Pos → ℝ := fun x => ((ε + ‖x‖) ^ 4)⁻¹ with hW
  have hWint : Integrable W := sharp_weight_integrable hε
  have hWsub : Integrable (fun x => W (ξ - x)) := hWint.comp_sub_left ξ
  have hpt : ∀ x : Pos, ‖Kε (ξ - x)‖ ^ 2 * ρ x ≤ (R * (16 * (1 + C₀ ^ 2))) * W (ξ - x) := by
    intro x
    have h1 := sharp_kernel_sq_le hω hε hK (ξ - x)
    have hρ := hR x
    have hρ0 := h0 x
    have hWnn : 0 ≤ W (ξ - x) := by positivity
    calc ‖Kε (ξ - x)‖ ^ 2 * ρ x ≤ (16 * (1 + C₀ ^ 2) * W (ξ - x)) * R :=
          mul_le_mul (by simpa [hW] using h1) hρ hρ0 (by positivity)
      _ = (R * (16 * (1 + C₀ ^ 2))) * W (ξ - x) := by ring
  have hLint : Integrable (fun x => ‖Kε (ξ - x)‖ ^ 2 * ρ x) := by
    refine Integrable.mono' (hWsub.const_mul (R * (16 * (1 + C₀ ^ 2))))
      ((((hKc.comp (continuous_const.sub continuous_id)).norm.pow 2).aestronglyMeasurable).mul
        hm.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    have h2 : 0 ≤ ‖Kε (ξ - x)‖ ^ 2 * ρ x := mul_nonneg (sq_nonneg _) (h0 x)
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    exact hpt x
  have hmono := integral_mono hLint (hWsub.const_mul (R * (16 * (1 + C₀ ^ 2)))) hpt
  rw [integral_const_mul] at hmono
  have hsubW : ∫ x, W (ξ - x) = ∫ x, W x := integral_sub_left_eq_self W volume ξ
  rw [hsubW] at hmono
  have hWI : ∫ x, W x = ε⁻¹ * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹ := sharp_weight_integral hε
  rw [hWI] at hmono
  calc ∫ x, ‖Kε (ξ - x)‖ ^ 2 * ρ x ≤ (R * (16 * (1 + C₀ ^ 2))) * (ε⁻¹ * ∫ u : Pos, ((1 + ‖u‖) ^
      4)⁻¹) :=
        hmono
    _ = R * (16 * (1 + C₀ ^ 2) * (ε⁻¹ * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹)) := by ring

/-- Majorant integral: `∫ ε/(ε + ‖ξ - x‖)³ ρ(x) dx ≤ √ε (8π R + 1)` for a probability density `ρ ≤
    R`
(rev3 §6.2; the cutoff correction, replacing `O(ε|log ε|)` by `O(√ε)`). -/
lemma sharp_majorant_integral {ε R : ℝ} (hε : 0 < ε) (ξ : Pos) {ρ : Pos → ℝ}
    (hm : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (hR : ∀ x, ρ x ≤ R) (hint : Integrable ρ)
    (hmass : ∫ x, ρ x = 1) :
    ∫ x, ε / (ε + ‖ξ - x‖) ^ 3 * ρ x ≤ Real.sqrt ε * (8 * Real.pi * R + 1) := by
  have hRnn : 0 ≤ R := le_trans (h0 0) (hR 0)
  set ρt : Pos → ℝ := fun y => ρ (ξ - y) with hρt
  have hmt : Measurable ρt := hm.comp (measurable_const.sub measurable_id)
  have hpt : ∀ y, 0 ≤ ρt y := fun y => h0 _
  have hRt : ∀ y, ρt y ≤ R := fun y => hR _
  have hintt : Integrable ρt := hint.comp_sub_left ξ
  have hmasst : ∫ y, ρt y = 1 := by
    simp only [hρt]
    rw [integral_sub_left_eq_self ρ volume ξ, hmass]
  obtain ⟨hI, hIb⟩ := sharp_rpow_integrable_bound hmt hpt hRt hintt
  -- the weight in the variable `y = ξ - x`
  have hgI : Integrable (fun x : Pos => ‖ξ - x‖ ^ (-(5 / 2 : ℝ)) * ρ x) := by
    have := hI.comp_sub_left ξ
    simpa [hρt, sub_sub_cancel] using this
  have hmajInt : ∫ x : Pos, ‖ξ - x‖ ^ (-(5 / 2 : ℝ)) * ρ x =
      ∫ y : Pos, ‖y‖ ^ (-(5 / 2 : ℝ)) * ρt y := by
    have := integral_sub_left_eq_self (fun y : Pos => ‖y‖ ^ (-(5 / 2 : ℝ)) * ρt y) volume ξ
    simpa [hρt, sub_sub_cancel] using this
  have hae : ∀ᵐ x ∂(volume : Measure Pos), x ≠ ξ := by
    rw [ae_iff]; simp
  have hcomp : ∀ᵐ x ∂(volume : Measure Pos),
      ε / (ε + ‖ξ - x‖) ^ 3 * ρ x ≤ Real.sqrt ε * (‖ξ - x‖ ^ (-(5 / 2 : ℝ)) * ρ x) := by
    filter_upwards [hae] with x hx
    have hr : 0 < ‖ξ - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm)
    have hmaj := sharp_majorant hε hr
    have hρx := h0 x
    calc ε / (ε + ‖ξ - x‖) ^ 3 * ρ x ≤ (Real.sqrt ε * ‖ξ - x‖ ^ (-(5 / 2 : ℝ))) * ρ x :=
          mul_le_mul_of_nonneg_right hmaj hρx
      _ = Real.sqrt ε * (‖ξ - x‖ ^ (-(5 / 2 : ℝ)) * ρ x) := by ring
  have hLint : Integrable (fun x : Pos => ε / (ε + ‖ξ - x‖) ^ 3 * ρ x) := by
    refine Integrable.mono' (hint.const_mul (ε ^ (-2 : ℤ) * 1)) ?_ ?_
    · have hc : Continuous (fun x : Pos => ε / (ε + ‖ξ - x‖) ^ 3) := by
        refine continuous_const.div ?_ ?_
        · exact ((continuous_const.add (continuous_const.sub continuous_id).norm).pow 3)
        · intro x
          have : 0 < ε + ‖ξ - x‖ := by positivity
          positivity
      exact (hc.measurable.mul hm).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      have hρx := h0 x
      have hb : ε / (ε + ‖ξ - x‖) ^ 3 ≤ ε ^ (-2 : ℤ) * 1 := by
        rw [zpow_neg, zpow_two]
        have h1 : ε ^ 3 ≤ (ε + ‖ξ - x‖) ^ 3 := pow_le_pow_left₀ hε.le (by linarith [norm_nonneg (ξ
            - x)]) 3
        rw [mul_one]
        rw [div_le_iff₀ (by positivity)]
        have : ε * (ε ^ 2)⁻¹ = ε⁻¹ := by field_simp
        calc ε ≤ (ε ^ 2)⁻¹ * (ε + ‖ξ - x‖) ^ 3 := by
              rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
              nlinarith [h1, sq_nonneg ε, hε]
          _ = _ := by ring
      have hnn : 0 ≤ ε / (ε + ‖ξ - x‖) ^ 3 * ρ x := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right hb hρx
  have hmono : ∫ x : Pos, ε / (ε + ‖ξ - x‖) ^ 3 * ρ x ≤
      ∫ x : Pos, Real.sqrt ε * (‖ξ - x‖ ^ (-(5 / 2 : ℝ)) * ρ x) :=
    integral_mono_ae hLint (hgI.const_mul _) hcomp
  rw [integral_const_mul, hmajInt] at hmono
  have hb := hIb
  have hsq : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  calc ∫ x : Pos, ε / (ε + ‖ξ - x‖) ^ 3 * ρ x
      ≤ Real.sqrt ε * ∫ y : Pos, ‖y‖ ^ (-(5 / 2 : ℝ)) * ρt y := hmono
    _ ≤ Real.sqrt ε * (8 * Real.pi * R + ∫ y, ρt y) := mul_le_mul_of_nonneg_left hb hsq
    _ = Real.sqrt ε * (8 * Real.pi * R + 1) := by rw [hmasst]

/-- `√(N⁻¹ ε⁻¹) = (N ε)^{-1/2}`, the scale `etaScale` (rev3 §1.3). -/
lemma sharp_sqrt_inv_eq_eta {N : ℕ} {ε : ℝ} (hN : 0 < (N : ℝ)) (hε : 0 < ε) :
    Real.sqrt ((N : ℝ)⁻¹ * ε⁻¹) = ((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) := by
  have hx : 0 ≤ (N : ℝ) * ε := by positivity
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hx, ← Real.inv_rpow (by positivity) (1 / 2 : ℝ)]
  rw [mul_inv]

/-- The probability measure `f_in dz` (rev3 §1.3). -/
lemma sharp_initial_prob {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) :
    IsProbabilityMeasure (initialMeasure fin) :=
  isProbabilityMeasure_initialMeasure_of_isLongDatum hD

/-- Uniform bound on the cutoff kernel: `‖Kε y‖ ≤ 1 + 16 (1 + C₀²) ε⁻⁴`. -/
lemma sharp_kernel_norm_le {ω ε C₀ : ℝ} (hω : ω = 1 ∨ ω = -1) (hε : 0 < ε) {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) (y : Pos) :
    ‖Kε y‖ ≤ 1 + 16 * (1 + C₀ ^ 2) * (ε ^ 4)⁻¹ := by
  have h1 := sharp_kernel_sq_le hω hε hK y
  have h2 : ((ε + ‖y‖) ^ 4)⁻¹ ≤ (ε ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (by linarith [norm_nonneg y]) 4)
  have h3 : 16 * (1 + C₀ ^ 2) * ((ε + ‖y‖) ^ 4)⁻¹ ≤ 16 * (1 + C₀ ^ 2) * (ε ^ 4)⁻¹ :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsq : ‖Kε y‖ ^ 2 ≤ 16 * (1 + C₀ ^ 2) * (ε ^ 4)⁻¹ := h1.trans (by linarith)
  nlinarith [sq_nonneg (‖Kε y‖ - 1 / 2), norm_nonneg (Kε y)]

/-- A normalised sum `N⁻¹ ∑_{j∈J} a_j` with `‖a_j‖ ≤ b`, `|J| ≤ N`, is bounded by `b`. -/
lemma sharp_normalised_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (hN : 0 < N) (J : Finset (Fin N)) (hJ : J.card ≤ N) (a : Fin N → E) (b : ℝ) (hb : 0 ≤ b)
    (ha : ∀ j, ‖a j‖ ≤ b) : ‖(N : ℝ)⁻¹ • ∑ j ∈ J, a j‖ ≤ b := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hJN : (J.card : ℝ) ≤ N := by exact_mod_cast hJ
  have hsum : ‖∑ j ∈ J, a j‖ ≤ (J.card : ℝ) * b := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum (s := J) (fun j _ => ha j)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ J, a j‖ ≤ (N : ℝ)⁻¹ * ((J.card : ℝ) * b) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJN hb)
        (by positivity)
    _ = b := by field_simp

/-- Slice bound (rev3 §6.2, L2163-2174): for fixed `t ∈ [0,T]` and reference point `ξ`, the mean
over the marks outside `J` of the remaining force error and the majorant is at most
`√K₃ η + A L ε^{1/2} + (Ebd + A L) (N - |J|)/N + CK (ε^{1/2}(8π R + 1))`. -/
theorem sharp_slice_bound {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {β : ℝ} (hβ : 1 / 2 ≤ β) {T : ℝ}
    (hT : 0 < T) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) (hφ : IsVlasovCharacteristic ω f φ)
    {Cb α : ℝ} (hb : VPBoundsLong ω W n f φ T Cb α) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) {Kε : Pos → Pos} (hK : IsCutoffKernel ω (cutoffScale β N) C₀ Kε)
    {CK : ℝ} (hCK : 0 ≤ CK) (ξ : Pos) (J : Finset (Fin N))
    (K₃ : ℝ) (hK₃ : 2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹)) +
      2 * (max Cb 0 + (2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) ^ 2 ≤ K₃) :
    Integrable (fun Z' : Config N => ‖(N : ℝ)⁻¹ • ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1)
        - selfField ω f t ξ‖ +
        CK * ((N : ℝ)⁻¹ * ∑ j ∈ J, cutoffScale β N / (cutoffScale β N + ‖ξ - (φ t 0 (Z' j)).1‖) ^
            3))
      (initialLaw fin N) ∧
    ∫ Z', (‖(N : ℝ)⁻¹ • ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1) - selfField ω f t ξ‖ +
        CK * ((N : ℝ)⁻¹ * ∑ j ∈ J, cutoffScale β N / (cutoffScale β N + ‖ξ - (φ t 0 (Z' j)).1‖) ^
            3))
      ∂(initialLaw fin N) ≤
    Real.sqrt K₃ * etaScale β N +
      (2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0 * Real.sqrt (cutoffScale β N) +
      (max Cb 0 + (2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) *
        (((N : ℝ) - J.card) / N) +
      CK * (Real.sqrt (cutoffScale β N) * (8 * Real.pi * max Cb 0 + 1)) := by
  classical
  obtain ⟨ht0, htT⟩ := ht
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith, by linarith⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hε : 0 < cutoffScale β N := by
    unfold cutoffScale; exact Real.rpow_pos_of_pos hNpos _
  have hε1 : cutoffScale β N ≤ 1 := by
    unfold cutoffScale
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  set ε := cutoffScale β N with hεdef
  have : IsProbabilityMeasure (initialMeasure fin) := sharp_initial_prob hD
  unfold initialLaw
  -- the density of `f_t`
  set ρ := spatialDensity f t with hρdef
  have hρ0 : ∀ x : Pos, 0 ≤ ρ x := fun x => integral_nonneg fun v => hf.nonneg t (x, v)
  have hRmax : ∀ x : Pos, ρ x ≤ max Cb 0 :=
    fun x => (hb.density_le t ht' x).trans (le_max_left _ _)
  have hρL := sharp_density_lipschitz hb ht'
  have hρLip : ∀ x y : Pos, |ρ x - ρ y| ≤ max Cb 0 * ‖x - y‖ := by
    intro x y
    have := hρL.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal'] at this
    exact this
  have hρm : Measurable ρ := hρL.continuous.measurable
  have hρint : Integrable ρ := by
    have h := hf.integrable t
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_left
  have hmass : ∫ x, ρ x = 1 := by
    have h := sharp_law hω hb hf hφ hf0 hT ht' (fun _ : Pos => (1 : ℝ)) measurable_const 1
      (fun _ => by simp)
    simpa using h.symm
  -- measurability and bounds for the particle quantities
  have hφc : Continuous (fun z : Phase => φ t 0 z) :=
    (IsVlasovCharacteristic.continuous hω hf hφ).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hXm : Measurable (fun z : Phase => (φ t 0 z).1) := (continuous_fst.comp hφc).measurable
  have hKm : Measurable Kε := hK.continuous.measurable
  have hGm : Measurable (fun z : Phase => Kε (ξ - (φ t 0 z).1)) :=
    hKm.comp (measurable_const.sub hXm)
  set Bk : ℝ := 1 + 16 * (1 + C₀ ^ 2) * (ε ^ 4)⁻¹ with hBkdef
  have hGb : ∀ z : Phase, ‖Kε (ξ - (φ t 0 z).1)‖ ≤ Bk := fun z => sharp_kernel_norm_le hω hε hK _
  have hBk0 : 0 ≤ Bk := by positivity
  -- the mean `m` of the particle field and its comparison with the self-consistent field
  set m : Pos := ∫ z, Kε (ξ - (φ t 0 z).1) ∂(initialMeasure fin) with hmdef
  have hmeq : m = ∫ x, ρ x • Kε (ξ - x) := by
    rw [hmdef]
    exact sharp_law hω hb hf hφ hf0 hT ht' (fun x : Pos => Kε (ξ - x))
      (hKm.comp (measurable_const.sub measurable_id)) Bk (fun x => sharp_kernel_norm_le hω hε hK _)
  have hbias := norm_kernelConv_sub_cutoffConv_le hε hC₀ hK (ρ := ρ) (R := max Cb 0)
    (L := max Cb 0) hρint (fun x => by rw [abs_of_nonneg (hρ0 x)]; exact hRmax x) hρLip ξ
  have hEq : selfField ω f t ξ = kernelConv ω ρ ξ := congrFun (selfField_eq_kernelConv ω f t) ξ
  have hEm : ‖selfField ω f t ξ - m‖ ≤
      (2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0 * ε ^ 2 := by
    rw [hEq, hmeq]
    exact hbias
  have hEb : ‖selfField ω f t ξ‖ ≤ max Cb 0 := (hb.field_le t ht' ξ).trans (le_max_left _ _)
  have hA : 0 ≤ 2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀ := by
    have := Real.pi_pos
    have := abs_nonneg ω
    nlinarith
  have hL : 0 ≤ max Cb 0 := le_max_right _ _
  have hAL : 0 ≤ (2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0 := mul_nonneg hA hL
  have hmb : ‖m‖ ≤ max Cb 0 + (2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0 * ε ^ 2 := by
    have h := norm_sub_le (selfField ω f t ξ) (selfField ω f t ξ - m)
    rw [sub_sub_cancel] at h
    linarith
  have hmbB : ‖m‖ ≤ Bk := by
    have := norm_integral_le_of_norm_le_const (μ := initialMeasure fin)
      (f := fun z => Kε (ξ - (φ t 0 z).1)) (C := Bk)
      (Filter.Eventually.of_forall fun z => by simpa using hGb z)
    simpa [hmdef] using this
  clear_value m
  -- second moment and majorant of the single-particle law
  have hsec : ∫ z, ‖Kε (ξ - (φ t 0 z).1)‖ ^ 2 ∂(initialMeasure fin) ≤
      max Cb 0 * (16 * (1 + C₀ ^ 2) * (ε⁻¹ * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹)) := by
    have hsqm : Measurable (fun x : Pos => ‖Kε (ξ - x)‖ ^ 2) :=
      ((hKm.comp (measurable_const.sub measurable_id)).norm).pow_const 2
    have h := sharp_law hω hb hf hφ hf0 hT ht' (fun x : Pos => ‖Kε (ξ - x)‖ ^ 2) hsqm
      (Bk ^ 2) (fun x => by
        show ‖‖Kε (ξ - x)‖ ^ 2‖ ≤ Bk ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (sharp_kernel_norm_le hω hε hK (ξ - x)) 2)
    have h' : ∫ z, ‖Kε (ξ - (φ t 0 z).1)‖ ^ 2 ∂(initialMeasure fin) =
        ∫ x, ρ x • ‖Kε (ξ - x)‖ ^ 2 := h
    rw [h']
    have h2 := sharp_kernel_moment hω hε hK ξ hρm hρ0 hRmax
    calc ∫ x, ρ x • ‖Kε (ξ - x)‖ ^ 2 = ∫ x, ‖Kε (ξ - x)‖ ^ 2 * ρ x := by
          congr 1; funext x; rw [smul_eq_mul, mul_comm]
      _ ≤ _ := h2
  have hhm : Measurable (fun x : Pos => ε / (ε + ‖ξ - x‖) ^ 3) := by
    have hc : Continuous (fun x : Pos => ε / (ε + ‖ξ - x‖) ^ 3) :=
      continuous_const.div ((continuous_const.add (continuous_const.sub continuous_id).norm).pow 3)
        (fun x => (pow_pos (add_pos_of_pos_of_nonneg hε (norm_nonneg _)) 3).ne')
    exact hc.measurable
  have hhB : ∀ x : Pos, ‖ε / (ε + ‖ξ - x‖) ^ 3‖ ≤ (ε ^ 2)⁻¹ := by
    intro x
    have hpos : 0 < ε + ‖ξ - x‖ := add_pos_of_pos_of_nonneg hε (norm_nonneg _)
    have h3 : ε ^ 3 ≤ (ε + ‖ξ - x‖) ^ 3 :=
      pow_le_pow_left₀ hε.le (by linarith [norm_nonneg (ξ - x)]) 3
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ε / (ε + ‖ξ - x‖) ^ 3 ≤ ε / ε ^ 3 := div_le_div_of_nonneg_left hε.le (by positivity) h3
      _ = (ε ^ 2)⁻¹ := by field_simp
  have hmaj : ∫ z, ε / (ε + ‖ξ - (φ t 0 z).1‖) ^ 3 ∂(initialMeasure fin) ≤
      Real.sqrt ε * (8 * Real.pi * max Cb 0 + 1) := by
    have h := sharp_law hω hb hf hφ hf0 hT ht' (fun x : Pos => ε / (ε + ‖ξ - x‖) ^ 3) hhm
      ((ε ^ 2)⁻¹) hhB
    have h' : ∫ z, ε / (ε + ‖ξ - (φ t 0 z).1‖) ^ 3 ∂(initialMeasure fin) =
        ∫ x, ρ x • (ε / (ε + ‖ξ - x‖) ^ 3) := h
    rw [h']
    have h2 := sharp_majorant_integral hε ξ hρm hρ0 hRmax hρint hmass
    calc ∫ x, ρ x • (ε / (ε + ‖ξ - x‖) ^ 3) = ∫ x, ε / (ε + ‖ξ - x‖) ^ 3 * ρ x := by
          congr 1; funext x; rw [smul_eq_mul, mul_comm]
      _ ≤ _ := h2
  -- the fluctuation, via the i.i.d. second moment
  have hN0 : 0 < N := by omega
  have hJc : J.card ≤ N := by simpa using Finset.card_le_univ J
  have hJN : (J.card : ℝ) ≤ N := by exact_mod_cast hJc
  have hFl := sharp_fluct_mean (initialMeasure fin) hN0 (fun z : Phase => Kε (ξ - (φ t 0 z).1))
    hGm Bk hBk0 hGb J hJc
  -- measurability and bounds of the two sums over the marks
  have hGmZ : ∀ j : Fin N, Measurable (fun Z' : Config N => Kε (ξ - (φ t 0 (Z' j)).1)) :=
    fun j => hGm.comp (measurable_pi_apply j)
  have hsumm : Measurable (fun Z' : Config N =>
      ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m)) :=
    Finset.measurable_sum J fun j _ => (hGmZ j).sub_const m
  have hFlm : Measurable (fun Z' : Config N =>
      ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m)‖) :=
    (hsumm.const_smul ((N : ℝ)⁻¹)).norm
  have hMjm : Measurable (fun Z' : Config N =>
      (N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3) :=
    measurable_const.mul (Finset.measurable_sum J fun j _ =>
      ((hhm.comp hXm).comp (measurable_pi_apply j)))
  have hFlB : ∀ Z' : Config N,
      ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m)‖ ≤ 2 * Bk := fun Z' =>
    sharp_normalised_sum_le hN0 J hJc _ (2 * Bk) (by linarith) fun j => by
      have h1 := hGb (Z' j)
      have h2 := norm_sub_le (Kε (ξ - (φ t 0 (Z' j)).1)) m
      linarith
  have hMjB : ∀ Z' : Config N,
      ‖(N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3‖ ≤ (ε ^ 2)⁻¹ := fun Z' => by
    have h := sharp_normalised_sum_le (E := ℝ) hN0 J hJc
      (fun j => ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3) ((ε ^ 2)⁻¹) (by positivity)
      (fun j => hhB _)
    rwa [smul_eq_mul] at h
  have hFlI : Integrable (fun Z' : Config N =>
      ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m)‖)
      (Measure.pi fun _ : Fin N => initialMeasure fin) :=
    Integrable.of_bound hFlm.aestronglyMeasurable (2 * Bk)
      (Filter.Eventually.of_forall fun Z' => by simpa only [norm_norm] using hFlB Z')
  have hMjI : Integrable (fun Z' : Config N =>
      (N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3)
      (Measure.pi fun _ : Fin N => initialMeasure fin) :=
    Integrable.of_bound hMjm.aestronglyMeasurable ((ε ^ 2)⁻¹)
      (Filter.Eventually.of_forall hMjB)
  -- final assembly
  set AL : ℝ := (2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0 with hALdef
  have hsq1 : ε ^ 2 ≤ 1 := by nlinarith
  have hsqrt : ε ^ 2 ≤ Real.sqrt ε := by
    have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
    have hs1 : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε1
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have h4 : ε ^ 2 = Real.sqrt ε ^ 4 := by
      have h' : Real.sqrt ε ^ 4 = (Real.sqrt ε ^ 2) ^ 2 := by ring
      rw [h', hsq]
    have h3 : Real.sqrt ε ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
    rw [h4]
    calc Real.sqrt ε ^ 4 = Real.sqrt ε * Real.sqrt ε ^ 3 := by ring
      _ ≤ Real.sqrt ε * 1 := mul_le_mul_of_nonneg_left h3 hs0
      _ = Real.sqrt ε := mul_one _
  have hmsF : ‖m - selfField ω f t ξ‖ ≤ AL * Real.sqrt ε := by
    rw [norm_sub_rev]
    exact hEm.trans (mul_le_mul_of_nonneg_left hsqrt hAL)
  have hmb' : ‖m‖ ≤ max Cb 0 + AL := by
    have h := mul_le_of_le_one_right hAL hsq1
    linarith [hmb]
  have hcoef : (J.card : ℝ) / N = 1 - ((N : ℝ) - J.card) / N := by
    rw [sub_div, div_self hNpos.ne']; ring
  have hc0 : 0 ≤ ((N : ℝ) - J.card) / N := div_nonneg (by linarith [hJN]) hNpos.le
  set Cv : Pos := ((J.card : ℝ) / N) • m - selfField ω f t ξ with hCvdef
  have hCvb : ‖Cv‖ ≤ AL * Real.sqrt ε + ((N : ℝ) - J.card) / N * (max Cb 0 + AL) := by
    have hid : Cv = (m - selfField ω f t ξ) - (((N : ℝ) - J.card) / N) • m := by
      rw [hCvdef, hcoef]; module
    rw [hid]
    calc ‖(m - selfField ω f t ξ) - (((N : ℝ) - J.card) / N) • m‖
        ≤ ‖m - selfField ω f t ξ‖ + ‖(((N : ℝ) - J.card) / N) • m‖ := norm_sub_le _ _
      _ = ‖m - selfField ω f t ξ‖ + ((N : ℝ) - J.card) / N * ‖m‖ := by
          rw [norm_smul, Real.norm_of_nonneg hc0]
      _ ≤ AL * Real.sqrt ε + ((N : ℝ) - J.card) / N * (max Cb 0 + AL) :=
          add_le_add hmsF (mul_le_mul_of_nonneg_left hmb' hc0)
  have hsplit : ∀ Z' : Config N, (N : ℝ)⁻¹ • ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1)
      - selfField ω f t ξ
      = (N : ℝ)⁻¹ • ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m) + Cv := by
    intro Z'
    rw [hCvdef, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    module
  have hptw : ∀ Z' : Config N, ‖(N : ℝ)⁻¹ • ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1)
      - selfField ω f t ξ‖ ≤
      ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m)‖ + ‖Cv‖ := fun Z' => by
    rw [hsplit Z']; exact norm_add_le _ _
  -- fluctuation term
  have hI0 : 0 ≤ ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹ := integral_nonneg fun u => by positivity
  have hT1 : 0 ≤ max Cb 0 * (16 * (1 + C₀ ^ 2) * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹) :=
    mul_nonneg (le_max_right _ _) (mul_nonneg (by positivity) hI0)
  have hK3n : 0 ≤ K₃ := by linarith [hK₃, sq_nonneg (max Cb 0 + AL)]
  have hεinv : 1 ≤ ε⁻¹ := by simpa using inv_anti₀ hε hε1
  have hX : 2 * (∫ z, ‖Kε (ξ - (φ t 0 z).1)‖ ^ 2 ∂(initialMeasure fin)) + 2 * ‖m‖ ^ 2
      ≤ ε⁻¹ * K₃ := by
    have e1 : 2 * (∫ z, ‖Kε (ξ - (φ t 0 z).1)‖ ^ 2 ∂(initialMeasure fin)) ≤
        ε⁻¹ * (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹))) := by
      have e : max Cb 0 * (16 * (1 + C₀ ^ 2) * (ε⁻¹ * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹)) =
          ε⁻¹ * (max Cb 0 * (16 * (1 + C₀ ^ 2) * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹)) := by ring
      linarith [hsec, e]
    have hm2 : ‖m‖ ^ 2 ≤ (max Cb 0 + AL) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmb' 2
    have e2 : 2 * ‖m‖ ^ 2 ≤ ε⁻¹ * (2 * (max Cb 0 + AL) ^ 2) := by
      have h1 : 2 * (max Cb 0 + AL) ^ 2 ≤ ε⁻¹ * (2 * (max Cb 0 + AL) ^ 2) :=
        le_mul_of_one_le_left (by positivity) hεinv
      linarith [hm2, h1]
    calc 2 * (∫ z, ‖Kε (ξ - (φ t 0 z).1)‖ ^ 2 ∂(initialMeasure fin)) + 2 * ‖m‖ ^ 2
        ≤ ε⁻¹ * (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹)))
          + ε⁻¹ * (2 * (max Cb 0 + AL) ^ 2) := by linarith [e1, e2]
      _ = ε⁻¹ * (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * ∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹))
          + 2 * (max Cb 0 + AL) ^ 2) := by ring
      _ ≤ ε⁻¹ * K₃ := mul_le_mul_of_nonneg_left (by linarith [hK₃]) (by positivity)
  have hFl' : ∫ Z', ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m)‖
      ∂(Measure.pi fun _ : Fin N => initialMeasure fin) ≤
      Real.sqrt ((N : ℝ)⁻¹ * (2 * (∫ z, ‖Kε (ξ - (φ t 0 z).1)‖ ^ 2 ∂(initialMeasure fin))
        + 2 * ‖m‖ ^ 2)) := by
    rw [hmdef]; exact hFl
  have hF : ∫ Z', ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m)‖
      ∂(Measure.pi fun _ : Fin N => initialMeasure fin) ≤
      Real.sqrt K₃ * etaScale β N := by
    have hF1 : Real.sqrt ((N : ℝ)⁻¹ * (2 * (∫ z, ‖Kε (ξ - (φ t 0 z).1)‖ ^ 2 ∂(initialMeasure fin))
        + 2 * ‖m‖ ^ 2)) ≤ Real.sqrt (K₃ * ((N : ℝ)⁻¹ * ε⁻¹)) :=
      Real.sqrt_le_sqrt (by
        calc (N : ℝ)⁻¹ * (2 * (∫ z, ‖Kε (ξ - (φ t 0 z).1)‖ ^ 2 ∂(initialMeasure fin))
              + 2 * ‖m‖ ^ 2) ≤ (N : ℝ)⁻¹ * (ε⁻¹ * K₃) :=
              mul_le_mul_of_nonneg_left hX (inv_nonneg.2 hNpos.le)
          _ = K₃ * ((N : ℝ)⁻¹ * ε⁻¹) := by ring)
    have hF2 : Real.sqrt (K₃ * ((N : ℝ)⁻¹ * ε⁻¹)) = Real.sqrt K₃ * Real.sqrt ((N : ℝ)⁻¹ * ε⁻¹) :=
      Real.sqrt_mul hK3n _
    have hF3 : Real.sqrt ((N : ℝ)⁻¹ * ε⁻¹) = etaScale β N := by
      unfold etaScale; exact sharp_sqrt_inv_eq_eta hNpos hε
    exact hFl'.trans (hF1.trans (le_of_eq (by rw [hF2, hF3])))
  -- majorant term
  have hhz : Measurable (fun z : Phase => ε / (ε + ‖ξ - (φ t 0 z).1‖) ^ 3) := hhm.comp hXm
  have hint : ∀ j : Fin N, Integrable (fun Z' : Config N => ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3)
      (Measure.pi fun _ : Fin N => initialMeasure fin) := fun j =>
    Integrable.of_bound ((hhz.comp (measurable_pi_apply j))).aestronglyMeasurable ((ε ^ 2)⁻¹)
      (Filter.Eventually.of_forall fun Z' => hhB _)
  have hsumEq := integral_finsetSum (μ := Measure.pi fun _ : Fin N => initialMeasure fin) J
    (f := fun j (Z' : Config N) => ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3) (fun j _ => hint j)
  beta_reduce at hsumEq
  have hcj : ∀ j : Fin N, ∫ Z', ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3
      ∂(Measure.pi fun _ : Fin N => initialMeasure fin) =
      ∫ z, ε / (ε + ‖ξ - (φ t 0 z).1‖) ^ 3 ∂(initialMeasure fin) :=
    fun j => sharp_pi_integral_eval (initialMeasure fin) j _ hhz
  have hMs : ∫ Z', (N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3
      ∂(Measure.pi fun _ : Fin N => initialMeasure fin) =
      (N : ℝ)⁻¹ * ∑ j ∈ J, ∫ z, ε / (ε + ‖ξ - (φ t 0 z).1‖) ^ 3 ∂(initialMeasure fin) := by
    rw [integral_const_mul, hsumEq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hcj j
  have hc0' : 0 ≤ ∫ z, ε / (ε + ‖ξ - (φ t 0 z).1‖) ^ 3 ∂(initialMeasure fin) :=
    integral_nonneg fun z => by positivity
  have hM : ∫ Z', (N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3
      ∂(Measure.pi fun _ : Fin N => initialMeasure fin) ≤
      Real.sqrt ε * (8 * Real.pi * max Cb 0 + 1) := by
    rw [hMs, Finset.sum_const, nsmul_eq_mul]
    have hsum : (N : ℝ)⁻¹ * ((J.card : ℝ) * ∫ z, ε / (ε + ‖ξ - (φ t 0 z).1‖) ^ 3
        ∂(initialMeasure fin)) ≤ ∫ z, ε / (ε + ‖ξ - (φ t 0 z).1‖) ^ 3 ∂(initialMeasure fin) := by
      calc (N : ℝ)⁻¹ * ((J.card : ℝ) * ∫ z, ε / (ε + ‖ξ - (φ t 0 z).1‖) ^ 3 ∂(initialMeasure fin))
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ∫ z, ε / (ε + ‖ξ - (φ t 0 z).1‖) ^ 3 ∂(initialMeasure fin)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJN hc0') (inv_nonneg.2 hNpos.le)
        _ = ∫ z, ε / (ε + ‖ξ - (φ t 0 z).1‖) ^ 3 ∂(initialMeasure fin) := by
            rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    exact hsum.trans hmaj
  -- integrability and the integral estimate
  have hnn : ∀ Z' : Config N, 0 ≤ ‖(N : ℝ)⁻¹ • ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1)
      - selfField ω f t ξ‖ + CK * ((N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3) :=
    fun Z' => add_nonneg (norm_nonneg _) (mul_nonneg hCK
      (mul_nonneg (inv_nonneg.2 hNpos.le) (Finset.sum_nonneg fun j _ => by positivity)))
  have hpt : ∀ Z' : Config N, ‖(N : ℝ)⁻¹ • ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1)
      - selfField ω f t ξ‖ + CK * ((N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3) ≤
      ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m)‖ + (‖Cv‖ + CK *
        ((N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3)) := fun Z' => by
    have := hptw Z'
    linarith
  have hI23 : Integrable (fun Z' : Config N => ‖Cv‖ + CK *
      ((N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3))
      (Measure.pi fun _ : Fin N => initialMeasure fin) :=
    (integrable_const _).add (hMjI.const_mul CK)
  have hRHS : Integrable (fun Z' : Config N =>
      ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m)‖ + (‖Cv‖ + CK *
        ((N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3)))
      (Measure.pi fun _ : Fin N => initialMeasure fin) :=
    hFlI.add hI23
  have hS1 : Measurable (fun Z' : Config N => ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1)) :=
    Finset.measurable_sum J fun j _ => hGmZ j
  have hS2 : Measurable (fun Z' : Config N => (N : ℝ)⁻¹ • ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1)) :=
    hS1.const_smul ((N : ℝ)⁻¹)
  have hS3 : Measurable (fun Z' : Config N => (N : ℝ)⁻¹ • ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1)
      - selfField ω f t ξ) := hS2.sub_const _
  have hS4 : Measurable (fun Z' : Config N => ‖(N : ℝ)⁻¹ • ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1)
      - selfField ω f t ξ‖) := hS3.norm
  have hS5 : Measurable (fun Z' : Config N => CK * ((N : ℝ)⁻¹ * ∑ j ∈ J,
      ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3)) := measurable_const.mul hMjm
  have hFm : Measurable (fun Z' : Config N => ‖(N : ℝ)⁻¹ • ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1)
      - selfField ω f t ξ‖ + CK * ((N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3)) :=
    hS4.add hS5
  refine ⟨Integrable.mono' hRHS hFm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun Z' => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hnn Z')]
    exact hpt Z'
  calc ∫ Z', (‖(N : ℝ)⁻¹ • ∑ j ∈ J, Kε (ξ - (φ t 0 (Z' j)).1) - selfField ω f t ξ‖ +
        CK * ((N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3))
      ∂(Measure.pi fun _ : Fin N => initialMeasure fin)
      ≤ ∫ Z', (‖(N : ℝ)⁻¹ • ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m)‖ + (‖Cv‖ + CK *
        ((N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3)))
      ∂(Measure.pi fun _ : Fin N => initialMeasure fin) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hRHS (Filter.Eventually.of_forall
            hpt)
    _ = (∫ Z', ‖(N : ℝ)⁻¹ • ∑ j ∈ J, (Kε (ξ - (φ t 0 (Z' j)).1) - m)‖
          ∂(Measure.pi fun _ : Fin N => initialMeasure fin))
        + (‖Cv‖ + CK * ∫ Z', (N : ℝ)⁻¹ * ∑ j ∈ J, ε / (ε + ‖ξ - (φ t 0 (Z' j)).1‖) ^ 3
          ∂(Measure.pi fun _ : Fin N => initialMeasure fin)) := by
        rw [integral_add hFlI hI23, integral_add (integrable_const _) (hMjI.const_mul CK),
          integral_const, integral_const_mul]
        simp only [probReal_univ, one_smul]
    _ ≤ Real.sqrt K₃ * etaScale β N + (AL * Real.sqrt ε + ((N : ℝ) - J.card) / N * (max Cb 0 + AL))
          + CK * (Real.sqrt ε * (8 * Real.pi * max Cb 0 + 1)) := by
        have hCM := mul_le_mul_of_nonneg_left hM hCK
        linarith [hF, hCvb, hCM]
    _ = Real.sqrt K₃ * etaScale β N + AL * Real.sqrt ε
          + (max Cb 0 + AL) * (((N : ℝ) - J.card) / N)
          + CK * (Real.sqrt ε * (8 * Real.pi * max Cb 0 + 1)) := by ring

/-- The cutoff constant is nonnegative (the Lipschitz bound with a negative constant is
  impossible). -/
lemma sharp_C0_nonneg {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hK : IsCutoffKernel ω ε C₀ Kε) : 0 ≤ C₀ := by
  by_contra hneg
  have hneg' : C₀ < 0 := not_le.mp hneg
  have h1 := hK.lipschitz 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hn : ‖(0 : Pos) - EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  rw [hn, mul_one] at h1
  have hpos : 0 < (ε ^ 3)⁻¹ := by positivity
  have h2 : C₀ * (ε ^ 3)⁻¹ < 0 := mul_neg_of_neg_of_pos hneg' hpos
  linarith [norm_nonneg (Kε 0 - Kε (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))]

/-- The integrand of `sharpRem` is jointly continuous in the configuration and the time. -/
lemma sharp_integrand_continuous {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : IsClassicalVPSolution ω f)
    (hφ : IsVlasovCharacteristic ω f φ) {Kε : Pos → Pos} (hKc : Continuous Kε) (CK ε : ℝ)
    (hε : 0 < ε) {N : ℕ} (S : Finset (Fin N)) (q : Fin N) :
    Continuous (fun p : Config N × ℝ => sharpIntegrand ω f φ Kε CK ε S q p.1 p.2) := by
  have hφc := IsVlasovCharacteristic.continuous hω hf hφ
  have hX : ∀ j : Fin N, Continuous (fun p : Config N × ℝ => (φ p.2 0 (p.1 j)).1) := fun j =>
    continuous_fst.comp (hφc.comp (continuous_snd.prodMk
      (continuous_const.prodMk ((continuous_apply j).comp continuous_fst))))
  have hfield : Continuous (fun p : Config N × ℝ => selfField ω f p.2 (φ p.2 0 (p.1 q)).1) :=
    hf.field_continuous.comp (continuous_snd.prodMk (hX q))
  have hsum1 : Continuous (fun p : Config N × ℝ =>
      ∑ j ∈ Sᶜ, Kε ((φ p.2 0 (p.1 q)).1 - (φ p.2 0 (p.1 j)).1)) :=
    continuous_finsetSum _ fun j _ => hKc.comp ((hX q).sub (hX j))
  have hsum2 : Continuous (fun p : Config N × ℝ =>
      ∑ j ∈ Sᶜ, ε / (ε + ‖(φ p.2 0 (p.1 q)).1 - (φ p.2 0 (p.1 j)).1‖) ^ 3) :=
    continuous_finsetSum _ fun j _ => continuous_const.div
      ((continuous_const.add ((hX q).sub (hX j)).norm).pow 3)
      (fun p => by positivity)
  have hA : Continuous (fun p : Config N × ℝ => ((N : ℝ)⁻¹) •
      ∑ j ∈ Sᶜ, Kε ((φ p.2 0 (p.1 q)).1 - (φ p.2 0 (p.1 j)).1)) :=
    hsum1.const_smul ((N : ℝ)⁻¹)
  have hB : Continuous (fun p : Config N × ℝ => ‖((N : ℝ)⁻¹) •
      ∑ j ∈ Sᶜ, Kε ((φ p.2 0 (p.1 q)).1 - (φ p.2 0 (p.1 j)).1) -
        selfField ω f p.2 (φ p.2 0 (p.1 q)).1‖) :=
    (hA.sub hfield).norm
  have hC : Continuous (fun p : Config N × ℝ => CK * ((N : ℝ)⁻¹ *
      ∑ j ∈ Sᶜ, ε / (ε + ‖(φ p.2 0 (p.1 q)).1 - (φ p.2 0 (p.1 j)).1‖) ^ 3)) :=
    continuous_const.mul (continuous_const.mul hsum2)
  exact hB.add hC

/-- `sharpRem` is measurable in the configuration. -/
lemma sharp_rem_measurable {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    {Kε : Pos → Pos} {CK ε : ℝ} {N : ℕ} (S : Finset (Fin N)) (q : Fin N) (τ : ℝ)
    (hcont : Continuous (fun p : Config N × ℝ => sharpIntegrand ω f φ Kε CK ε S q p.1 p.2)) :
    Measurable (sharpRem ω f φ Kε CK ε τ S q) := by
  have h : Measurable (fun p : Config N × ℝ =>
      ENNReal.ofReal (sharpIntegrand ω f φ Kε CK ε S q p.1 p.2)) :=
    ENNReal.continuous_ofReal.measurable.comp hcont.measurable
  exact h.lintegral_prod_right'

/-- The conditional mean of the remaining force error, given the marks in `S` (rev3 L2163-2174,
B.6.7), and its measurability: a uniform constant times `τ (η + √ε + |S|/N)` bounds the lower
Lebesgue integral over the marks outside `S`. -/
theorem sharp_rem_mean : SharpRemMean := by
  intro ω hω T hT β hβ C₀ W n fin hD CK hCK
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨Cb, α, hbnd⟩ := vp_bounds_long ω hω T hT W n fin hD
  have hR0 : 0 ≤ max Cb 0 := le_max_right _ _
  have hI0 : 0 ≤ (∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹) := integral_nonneg fun u => by positivity
  have hA0 : 0 ≤ (2 * Real.pi * |ω| + 4 * Real.pi / 5 * |C₀|) := by positivity
  have hAL0 : 0 ≤ ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * |C₀|) * max Cb 0) := mul_nonneg hA0 hR0
  have hd0 : 0 ≤ CK * (8 * Real.pi * max Cb 0 + 1) :=
    mul_nonneg hCK (by linarith [mul_nonneg Real.pi_pos.le hR0])
  have hC0nn : 0 ≤ (Real.sqrt (2 * (max Cb 0 * (16 * (1 + |C₀| ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^
      4)⁻¹))) + 2 * (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * |C₀|) * max Cb 0)) ^ 2) +
      (((2 * Real.pi * |ω| + 4 * Real.pi / 5 * |C₀|) * max Cb 0) + CK * (8 * Real.pi * max Cb 0 +
      1)) + (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * |C₀|) * max Cb 0))) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg _) (add_nonneg hAL0 hd0)) (add_nonneg hR0 hAL0)
  refine ⟨(Real.sqrt (2 * (max Cb 0 * (16 * (1 + |C₀| ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹))) + 2 *
      (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * |C₀|) * max Cb 0)) ^ 2) + (((2 * Real.pi
      * |ω| + 4 * Real.pi / 5 * |C₀|) * max Cb 0) + CK * (8 * Real.pi * max Cb 0 + 1)) + (max Cb 0
      + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * |C₀|) * max Cb 0))), hC0nn, ?_⟩
  intro f hf hf0 φ hφ N hN Kε hK S q hq τ hτ
  have hb := hbnd f hf hf0 φ hφ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < cutoffScale β N := by
    unfold cutoffScale
    exact Real.rpow_pos_of_pos hNpos _
  have hC0 : 0 ≤ C₀ := sharp_C0_nonneg hε hK
  have hAbs : |C₀| = C₀ := abs_of_nonneg hC0
  rw [hAbs] at hAL0 hC0nn ⊢
  have hτT : τ ≤ T := hτ.2
  have hN1 : 1 ≤ N := by omega
  have hβ1 : (1 / 2 : ℝ) ≤ β := hβ.1
  have hKc : Continuous Kε := hK.continuous
  have hcont := sharp_integrand_continuous hω' hf hφ hKc CK (cutoffScale β N) hε S q
  refine ⟨sharp_rem_measurable S q τ hcont, ?_⟩
  intro Z
  have : IsProbabilityMeasure (initialMeasure fin) := sharp_initial_prob hD
  have : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw
    infer_instance
  have hpw : Continuous (fun Z' : Config N => S.piecewise Z Z') := by
    apply continuous_pi
    intro j
    by_cases hj : j ∈ S
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hj]
      exact continuous_const
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hj]
      exact continuous_apply j
  have hjoint : Continuous (fun p : Config N × ℝ =>
      sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q (S.piecewise Z p.1) p.2) :=
    Continuous.comp (g := fun p : Config N × ℝ => sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q
        p.1 p.2)
      (f := fun p : Config N × ℝ => (S.piecewise Z p.1, p.2)) hcont
      ((hpw.comp continuous_fst).prodMk continuous_snd)
  have hmeasJ : Measurable (fun p : Config N × ℝ =>
      ENNReal.ofReal (sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q (S.piecewise Z p.1) p.2)) :=
    ENNReal.continuous_ofReal.measurable.comp hjoint.measurable
  have hswap : ∫⁻ Z', sharpRem ω f φ Kε CK (cutoffScale β N) τ S q (S.piecewise Z Z')
      ∂(initialLaw fin N) = ∫⁻ t in Set.Icc (0 : ℝ) τ, ∫⁻ Z',
        ENNReal.ofReal (sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q (S.piecewise Z Z') t)
          ∂(initialLaw fin N) := by
    unfold sharpRem
    exact lintegral_lintegral_swap (f := fun (Z' : Config N) (t : ℝ) =>
      ENNReal.ofReal (sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q (S.piecewise Z Z') t))
      hmeasJ.aemeasurable
  have hcard : (N : ℝ) - ((Sᶜ).card : ℝ) = (S.card : ℝ) := by
    have hSN : S.card ≤ N := by simpa using Finset.card_le_univ S
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hSN]
    ring
  have hη0 : 0 ≤ etaScale β N := by
    unfold etaScale
    exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hε.le) _
  have hs0 : 0 ≤ (S.card : ℝ) / N := by positivity
  have hr0 : 0 ≤ Real.sqrt (cutoffScale β N) := Real.sqrt_nonneg _
  have hC0' : 0 ≤ (Real.sqrt (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹)))
      + 2 * (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) ^ 2) + (((2 *
      Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) + CK * (8 * Real.pi * max Cb 0 + 1)) + (max
      Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0))) * (etaScale β N + Real.sqrt
      (cutoffScale β N) + (S.card : ℝ) / N) :=
    mul_nonneg hC0nn (add_nonneg (add_nonneg hη0 hr0) hs0)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∫⁻ Z', ENNReal.ofReal
      (sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q (S.piecewise Z Z') t)
        ∂(initialLaw fin N) ≤ ENNReal.ofReal ((Real.sqrt (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * (∫ u
            : Pos, ((1 + ‖u‖) ^ 4)⁻¹))) + 2 * (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 *
            C₀) * max Cb 0)) ^ 2) + (((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) + CK *
            (8 * Real.pi * max Cb 0 + 1)) + (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀)
            * max Cb 0))) * (etaScale β N + Real.sqrt (cutoffScale β N) + (S.card : ℝ) / N)) := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hτT⟩
    have hfeq : ∀ Z' : Config N, sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q
        (S.piecewise Z Z') t =
        ‖(N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((φ t 0 (Z q)).1 - (φ t 0 (Z' j)).1)
          - selfField ω f t (φ t 0 (Z q)).1‖ +
        CK * ((N : ℝ)⁻¹ * ∑ j ∈ Sᶜ,
          cutoffScale β N / (cutoffScale β N + ‖(φ t 0 (Z q)).1 - (φ t 0 (Z' j)).1‖) ^ 3) := by
      intro Z'
      unfold sharpIntegrand
      rw [Finset.piecewise_eq_of_mem _ _ _ hq]
      have hs1 : ∑ j ∈ Sᶜ, Kε ((φ t 0 (Z q)).1 - (φ t 0 (S.piecewise Z Z' j)).1) =
          ∑ j ∈ Sᶜ, Kε ((φ t 0 (Z q)).1 - (φ t 0 (Z' j)).1) :=
        Finset.sum_congr rfl fun j hj => by
          rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.1 hj)]
      have hs2 : ∑ j ∈ Sᶜ, cutoffScale β N /
          (cutoffScale β N + ‖(φ t 0 (Z q)).1 - (φ t 0 (S.piecewise Z Z' j)).1‖) ^ 3 =
          ∑ j ∈ Sᶜ, cutoffScale β N /
          (cutoffScale β N + ‖(φ t 0 (Z q)).1 - (φ t 0 (Z' j)).1‖) ^ 3 :=
        Finset.sum_congr rfl fun j hj => by
          rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.1 hj)]
      rw [hs1, hs2]
    have hsl := sharp_slice_bound hω' hβ1 hT hC0 hD hf hf0 hφ hb ht' hN1 hK hCK
      (φ t 0 (Z q)).1 Sᶜ (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹))) + 2
          * (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) ^ 2) le_rfl
    have hint := hsl.1
    have hbd := hsl.2
    rw [hcard] at hbd
    have hintg : Integrable (fun Z' : Config N => sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q
        (S.piecewise Z Z') t) (initialLaw fin N) := by
      simp only [hfeq]
      exact hint
    have hnn : 0 ≤ᵐ[initialLaw fin N] (fun Z' : Config N =>
        sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q (S.piecewise Z Z') t) :=
      Filter.Eventually.of_forall fun Z' => by
        show (0 : ℝ) ≤ sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q (S.piecewise Z Z') t
        rw [hfeq Z']
        exact add_nonneg (norm_nonneg _) (mul_nonneg hCK (mul_nonneg
          (inv_nonneg.2 (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun j _ => div_nonneg hε.le
            (pow_nonneg (add_nonneg hε.le (norm_nonneg _)) 3))))
    have key : Real.sqrt (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹))) + 2
        * (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) ^ 2) * etaScale β N
        + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) * Real.sqrt (cutoffScale β N) +
        (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) * ((S.card : ℝ) / N) +
        CK * (Real.sqrt (cutoffScale β N) * (8 * Real.pi * max Cb 0 + 1)) ≤ (Real.sqrt (2 * (max Cb
        0 * (16 * (1 + C₀ ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹))) + 2 * (max Cb 0 + ((2 * Real.pi *
        |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) ^ 2) + (((2 * Real.pi * |ω| + 4 * Real.pi / 5 *
        C₀) * max Cb 0) + CK * (8 * Real.pi * max Cb 0 + 1)) + (max Cb 0 + ((2 * Real.pi * |ω| + 4
        * Real.pi / 5 * C₀) * max Cb 0))) * (etaScale β N + Real.sqrt (cutoffScale β N) + (S.card :
        ℝ) / N) := by
      have ha0 : 0 ≤ Real.sqrt (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^
          4)⁻¹))) + 2 * (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) ^ 2)
          := Real.sqrt_nonneg _
      have hc0 : 0 ≤ max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) :=
          add_nonneg hR0 hAL0
      nlinarith [mul_nonneg (add_nonneg (add_nonneg hAL0 hd0) hc0) hη0,
        mul_nonneg (add_nonneg ha0 hc0) hr0,
        mul_nonneg (add_nonneg (add_nonneg ha0 hAL0) hd0) hs0]
    have hgeq : ∫ Z', sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q (S.piecewise Z Z') t
        ∂(initialLaw fin N) ≤ (Real.sqrt (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * (∫ u : Pos, ((1 +
            ‖u‖) ^ 4)⁻¹))) + 2 * (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb
            0)) ^ 2) + (((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) + CK * (8 * Real.pi
            * max Cb 0 + 1)) + (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb
            0))) * (etaScale β N + Real.sqrt (cutoffScale β N) + (S.card : ℝ) / N) := by
      calc ∫ Z', sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q (S.piecewise Z Z') t
            ∂(initialLaw fin N)
          = ∫ Z', ‖(N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((φ t 0 (Z q)).1 - (φ t 0 (Z' j)).1)
              - selfField ω f t (φ t 0 (Z q)).1‖ +
            CK * ((N : ℝ)⁻¹ * ∑ j ∈ Sᶜ,
              cutoffScale β N / (cutoffScale β N + ‖(φ t 0 (Z q)).1 - (φ t 0 (Z' j)).1‖) ^ 3)
              ∂(initialLaw fin N) := by
            simp only [hfeq]
        _ ≤ Real.sqrt (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹))) + 2 *
            (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) ^ 2) * etaScale β
            N + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) * Real.sqrt (cutoffScale β
            N) + (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) * ((S.card :
            ℝ) / N) + CK * (Real.sqrt (cutoffScale β N) * (8 * Real.pi * max Cb 0 + 1)) := hbd
        _ ≤ (Real.sqrt (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹))) + 2 *
            (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) ^ 2) + (((2 *
            Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) + CK * (8 * Real.pi * max Cb 0 + 1))
            + (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0))) * (etaScale β N
            + Real.sqrt (cutoffScale β N) + (S.card : ℝ) / N) := key
    rw [← ofReal_integral_eq_lintegral_ofReal hintg hnn]
    exact ENNReal.ofReal_le_ofReal hgeq
  rw [hswap]
  calc ∫⁻ t in Set.Icc (0 : ℝ) τ, ∫⁻ Z', ENNReal.ofReal
        (sharpIntegrand ω f φ Kε CK (cutoffScale β N) S q (S.piecewise Z Z') t)
          ∂(initialLaw fin N)
      ≤ ∫⁻ t in Set.Icc (0 : ℝ) τ, ENNReal.ofReal ((Real.sqrt (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) *
          (∫ u : Pos, ((1 + ‖u‖) ^ 4)⁻¹))) + 2 * (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5
          * C₀) * max Cb 0)) ^ 2) + (((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) + CK *
          (8 * Real.pi * max Cb 0 + 1)) + (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) *
          max Cb 0))) * (etaScale β N + Real.sqrt (cutoffScale β N) + (S.card : ℝ) / N)) :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal ((Real.sqrt (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^
        4)⁻¹))) + 2 * (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) ^ 2) +
        (((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) + CK * (8 * Real.pi * max Cb 0 +
        1)) + (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0))) * (etaScale β N
        + Real.sqrt (cutoffScale β N) + (S.card : ℝ) / N)) * ENNReal.ofReal (τ - 0) := by
        rw [setLIntegral_const, Real.volume_Icc]
    _ = ENNReal.ofReal (((Real.sqrt (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^
        4)⁻¹))) + 2 * (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) ^ 2) +
        (((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) + CK * (8 * Real.pi * max Cb 0 +
        1)) + (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0))) * (etaScale β N
        + Real.sqrt (cutoffScale β N) + (S.card : ℝ) / N)) * (τ - 0)) := (ENNReal.ofReal_mul
        hC0').symm
    _ = ENNReal.ofReal ((Real.sqrt (2 * (max Cb 0 * (16 * (1 + C₀ ^ 2) * (∫ u : Pos, ((1 + ‖u‖) ^
        4)⁻¹))) + 2 * (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0)) ^ 2) +
        (((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0) + CK * (8 * Real.pi * max Cb 0 +
        1)) + (max Cb 0 + ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * max Cb 0))) * τ * (etaScale
        β N + Real.sqrt (cutoffScale β N) + (S.card : ℝ) / N)) := by
        congr 1; ring

end CoulombCutoff
