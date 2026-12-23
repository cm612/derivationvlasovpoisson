module

public import VPFPChaos.Hierarchy.EnergyMoll

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace VPFPChaos.Hierarchy

/-- A sequence of real numbers converges to `L` as soon as the error is small along `δ_n = 1/(n+1)`
for all small `δ`. -/
theorem ei_tendsto_of_delta {F : ℕ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∃ δ0 > 0, ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ0 → |F n - L| ≤ ε) :
    Tendsto F atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ0, hδ0, hF⟩ := h (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ0
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
  linarith [hF n (hle.trans hN.le)]

/-- Power difference bound for numbers in `[0, C]`. -/
theorem ei_pow_diff {x y C : ℝ} {m : ℕ} (hm : 1 ≤ m) (hx0 : 0 ≤ x) (hxC : x ≤ C)
    (hy0 : 0 ≤ y) (hyC : y ≤ C) :
    |x ^ m - y ^ m| ≤ (m : ℝ) * C ^ (m - 1) * |x - y| := by
  have hC0 : 0 ≤ C := hx0.trans hxC
  rw [← geom_sum₂_mul x y m, abs_mul]
  have hS : |∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)| ≤ (m : ℝ) * C ^ (m - 1) := by
    calc |∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)|
        ≤ ∑ i ∈ Finset.range m, |x ^ i * y ^ (m - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range m, C ^ (m - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < m := Finset.mem_range.mp hi
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hy0 _))]
          calc x ^ i * y ^ (m - 1 - i) ≤ C ^ i * C ^ (m - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ hx0 hxC _) (pow_le_pow_left₀ hy0 hyC _)
                  (pow_nonneg hy0 _) (pow_nonneg hC0 _)
            _ = C ^ (m - 1) := by rw [← pow_add]; congr 1; omega
      _ = (m : ℝ) * C ^ (m - 1) := by simp
  exact mul_le_mul_of_nonneg_right hS (abs_nonneg _)

/-- The `L¹` distance between a mollification and its function tends to zero along `δ_n`. -/
theorem ei_L1_mollConv {k : ℕ} {f : (Fin k → Phase) → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ z, ‖mollConv (mollifier (E := Fin k → Phase)
      (1 / ((n : ℝ) + 1)) (by positivity)) f z - f z‖) atTop (𝓝 0) := by
  refine ei_tendsto_of_delta fun ε hε => ?_
  obtain ⟨δ0, hδ0, hδ⟩ := exists_integral_norm_mollConv_sub_le (V := ℝ) hf hε
  refine ⟨δ0, hδ0, fun n hn => ?_⟩
  have h0 : 0 ≤ ∫ z, ‖mollConv (mollifier (E := Fin k → Phase)
      (1 / ((n : ℝ) + 1)) (by positivity)) f z - f z‖ :=
    integral_nonneg fun z => norm_nonneg _
  rw [sub_zero, abs_of_nonneg h0]
  exact hδ _ (by positivity) hn

/-- Weighted square-norm limit: if the weights converge in `L¹` and the vector fields converge in
`L²`, then `∫ a_n ‖f_n‖²` converges to `∫ a ‖f‖²`. -/
theorem ei_tendsto_weighted_sq {k : ℕ} {a : ℕ → (Fin k → Phase) → ℝ} {a0 : (Fin k → Phase) → ℝ}
    {M : ℝ} {f : ℕ → (Fin k → Phase) → Pos} {f0 : (Fin k → Phase) → Pos}
    (ha : ∀ n, Measurable (a n)) (hai : ∀ n, Integrable (a n)) (hai0 : Integrable a0)
    (hab : ∀ n z, 0 ≤ a n z ∧ a n z ≤ M) (ha0 : ∀ z, 0 ≤ a0 z ∧ a0 z ≤ M)
    (hfm : ∀ n, Measurable (f n)) (hfm0 : Measurable f0)
    (hf2 : ∀ n, Integrable (fun z => ‖f n z‖ ^ 2)) (hf02 : Integrable (fun z => ‖f0 z‖ ^ 2))
    (hL1 : Tendsto (fun n => ∫ z, |a n z - a0 z|) atTop (𝓝 0))
    (hL2 : Tendsto (fun n => ∫ z, ‖f n z - f0 z‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, a n z * ‖f n z‖ ^ 2) atTop (𝓝 (∫ z, a0 z * ‖f0 z‖ ^ 2)) := by
  have hM0 : 0 ≤ M := (hab 0 0).1.trans (hab 0 0).2
  have hu2 : ∀ n, Integrable (fun z => ‖f n z - f0 z‖ ^ 2) := by
    intro n
    refine Integrable.mono' (((hf2 n).add hf02).const_mul 2) ?_ (ae_of_all _ fun z => ?_)
    · exact (((hfm n).sub hfm0).norm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      have h1 : ‖f n z - f0 z‖ ≤ ‖f n z‖ + ‖f0 z‖ := norm_sub_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖f n z‖ - ‖f0 z‖)]
  have hint : ∀ n, Integrable (fun z => ‖f n z - f0 z‖ * ‖f0 z‖) := by
    intro n
    refine Integrable.mono' (((hu2 n).add hf02).const_mul (1 / 2)) ?_ (ae_of_all _ fun z => ?_)
    · exact (((hfm n).sub hfm0).norm.mul hfm0.norm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖f n z - f0 z‖ - ‖f0 z‖)]
  have hdiff : ∀ n z, |a n z - a0 z| ≤ M := fun n z => by
    have h1 := hab n z
    have h2 := ha0 z
    rw [abs_sub_le_iff]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hA : ∀ n, Integrable (fun z => |a n z - a0 z| * ‖f0 z‖ ^ 2) := by
    intro n
    refine Integrable.mono' (hf02.const_mul M) ?_ (ae_of_all _ fun z => ?_)
    · exact ((((hai n).sub hai0).abs).aestronglyMeasurable).mul
        (hfm0.norm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hdiff n z) (sq_nonneg _)
  have I1 : ∀ n, Integrable (fun z => a n z * ‖f n z‖ ^ 2) := by
    intro n
    refine Integrable.mono' ((hf2 n).const_mul M) ?_ (ae_of_all _ fun z => ?_)
    · exact ((ha n).mul ((hfm n).norm.pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hab n z).1 (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hab n z).2 (sq_nonneg _)
  have I0 : Integrable (fun z => a0 z * ‖f0 z‖ ^ 2) := by
    refine Integrable.mono' (hf02.const_mul M) ?_ (ae_of_all _ fun z => ?_)
    · exact (hai0.aestronglyMeasurable).mul (hfm0.norm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha0 z).1 (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (ha0 z).2 (sq_nonneg _)
  -- the pointwise majorant
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ → (Fin k → Phase) → ℝ, E = fun n z => |a n z - a0 z| * ‖f0 z‖ ^ 2
      + M * (‖f n z - f0 z‖ ^ 2 + 2 * (‖f n z - f0 z‖ * ‖f0 z‖)) := ⟨_, rfl⟩
  have hI : ∀ n, Integrable (fun z => ‖f n z - f0 z‖ ^ 2 + 2 * (‖f n z - f0 z‖ * ‖f0 z‖)) :=
    fun n => (hu2 n).add ((hint n).const_mul 2)
  have hEint : ∀ n, Integrable (E n) := fun n => by
    rw [hEdef]
    exact (hA n).add ((hI n).const_mul M)
  have hpt : ∀ n z, |a n z * ‖f n z‖ ^ 2 - a0 z * ‖f0 z‖ ^ 2| ≤ E n z := by
    intro n z
    have hsq : ‖f n z‖ ^ 2 = ‖f n z - f0 z‖ ^ 2 + 2 * inner ℝ (f n z - f0 z) (f0 z)
        + ‖f0 z‖ ^ 2 := by
      have hx : f n z = (f n z - f0 z) + f0 z := (sub_add_cancel _ _).symm
      conv_lhs => rw [hx]
      rw [norm_add_sq_real]
    have hid : a n z * ‖f n z‖ ^ 2 - a0 z * ‖f0 z‖ ^ 2
        = (a n z - a0 z) * ‖f0 z‖ ^ 2
          + a n z * (‖f n z - f0 z‖ ^ 2 + 2 * inner ℝ (f n z - f0 z) (f0 z)) := by
      rw [hsq]; ring
    have hB : |a n z * (‖f n z - f0 z‖ ^ 2 + 2 * inner ℝ (f n z - f0 z) (f0 z))|
        ≤ M * (‖f n z - f0 z‖ ^ 2 + 2 * (‖f n z - f0 z‖ * ‖f0 z‖)) := by
      rw [abs_mul, abs_of_nonneg (hab n z).1]
      have h1 : |‖f n z - f0 z‖ ^ 2 + 2 * inner ℝ (f n z - f0 z) (f0 z)|
          ≤ ‖f n z - f0 z‖ ^ 2 + 2 * (‖f n z - f0 z‖ * ‖f0 z‖) := by
        calc |‖f n z - f0 z‖ ^ 2 + 2 * inner ℝ (f n z - f0 z) (f0 z)|
            ≤ |‖f n z - f0 z‖ ^ 2| + |2 * inner ℝ (f n z - f0 z) (f0 z)| := abs_add_le _ _
          _ = ‖f n z - f0 z‖ ^ 2 + 2 * |inner ℝ (f n z - f0 z) (f0 z)| := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f n z - f0 z‖), abs_two]
          _ ≤ ‖f n z - f0 z‖ ^ 2 + 2 * (‖f n z - f0 z‖ * ‖f0 z‖) := by
              linarith [abs_real_inner_le_norm (f n z - f0 z) (f0 z)]
      exact mul_le_mul (hab n z).2 h1 (abs_nonneg _) hM0
    have hA' : |(a n z - a0 z) * ‖f0 z‖ ^ 2| = |a n z - a0 z| * ‖f0 z‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f0 z‖)]
    rw [hid]
    calc |(a n z - a0 z) * ‖f0 z‖ ^ 2
          + a n z * (‖f n z - f0 z‖ ^ 2 + 2 * inner ℝ (f n z - f0 z) (f0 z))|
        ≤ |(a n z - a0 z) * ‖f0 z‖ ^ 2|
          + |a n z * (‖f n z - f0 z‖ ^ 2 + 2 * inner ℝ (f n z - f0 z) (f0 z))| := abs_add_le _ _
      _ ≤ |a n z - a0 z| * ‖f0 z‖ ^ 2
          + M * (‖f n z - f0 z‖ ^ 2 + 2 * (‖f n z - f0 z‖ * ‖f0 z‖)) := by
          rw [hA']; linarith [hB]
      _ = E n z := by rw [hEdef]
  -- the majorant tends to zero
  have hLA : Tendsto (fun n => ∫ z, |a n z - a0 z| * ‖f0 z‖ ^ 2) atTop (𝓝 0) :=
    tendsto_integral_mul_of_L1 (u := fun n z => |a n z - a0 z|) hM0
      (fun n z => abs_nonneg _) (fun n z => hdiff n z) (fun n => ((hai n).sub hai0).abs) hL1
      (hfm0.norm.pow_const 2) (fun z => sq_nonneg _) (hf02)
  have hLB : Tendsto (fun n => ∫ z, ‖f n z - f0 z‖ * ‖f0 z‖) atTop (𝓝 0) :=
    tendsto_integral_mul_of_sq (u := fun n z => ‖f n z - f0 z‖) (H := fun z => ‖f0 z‖)
      (fun n z => norm_nonneg _) (fun z => norm_nonneg _) hu2 hf02 hL2
  have hsum := hLA.add (((hL2.add (hLB.const_mul 2))).const_mul M)
  rw [show (0:ℝ) + M * (0 + 2 * 0) = 0 by ring] at hsum
  have hEval : ∀ n, ∫ z, E n z = (∫ z, |a n z - a0 z| * ‖f0 z‖ ^ 2)
      + M * ((∫ z, ‖f n z - f0 z‖ ^ 2) + 2 * ∫ z, ‖f n z - f0 z‖ * ‖f0 z‖) := by
    intro n
    rw [hEdef, integral_add (hA n) ((hI n).const_mul M), integral_const_mul,
      integral_add (hu2 n) ((hint n).const_mul 2), integral_const_mul]
  have hE0 : Tendsto (fun n => ∫ z, E n z) atTop (𝓝 0) :=
    Tendsto.congr (fun n => (hEval n).symm) hsum
  have hbound : ∀ n, ‖(∫ z, a n z * ‖f n z‖ ^ 2) - ∫ z, a0 z * ‖f0 z‖ ^ 2‖ ≤ ∫ z, E n z := by
    intro n
    rw [Real.norm_eq_abs, ← integral_sub (I1 n) I0]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono ((I1 n).sub I0).abs (hEint n) (hpt n))
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) hbound hE0)

/-- Measurability of the mollification of a measurable function. -/
theorem ei_measurable_mollConv {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (δ : ℝ) (hδ : 0 < δ) {f : (Fin k → Phase) → V} (hf : Measurable f) :
    Measurable (mollConv (mollifier (E := Fin k → Phase) δ hδ) f) := by
  have hφ : Measurable (mollifier (E := Fin k → Phase) δ hδ) :=
    (mollifier_contDiff 0 δ hδ).continuous.measurable
  have hF : Measurable (fun p : (Fin k → Phase) × (Fin k → Phase) =>
      mollifier (E := Fin k → Phase) δ hδ (p.1 - p.2) • f p.2) :=
    (hφ.comp (measurable_fst.sub measurable_snd)).smul (hf.comp measurable_snd)
  unfold mollConv
  exact measurable_integral_param hF

/-- The mollification of a bounded measurable function supported in `𝒦` is integrable. -/
theorem ei_mollConv_integrable {k : ℕ} (δ : ℝ) (hδ : 0 < δ) {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {g : (Fin k → Phase) → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    {Cg : ℝ} (hgC : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0) :
    Integrable (mollConv (mollifier (E := Fin k → Phase) δ hδ) g) := by
  refine integrable_of_bdd_compact (ei_measurable_mollConv δ hδ hgm) (C := Cg)
    (fun y => ?_) h𝒦.cthickening (fun y hy => mollConv_eq_zero_of_far δ hδ hgs hy)
  rw [abs_of_nonneg (mollConv_nonneg_real δ hδ hg0 y)]
  exact mollConv_le_real δ hδ hgm hg0 hgC y

/-- Squares and powers: `x² ≤ 1 + x²⁵⁶` for `x ≥ 0`. -/
theorem ei_sq_le_one_add_pow256 (x : ℝ) (hx : 0 ≤ x) : x ^ 2 ≤ 1 + x ^ (256 : ℕ) := by
  rcases le_total x 1 with h | h
  · nlinarith [pow_nonneg hx 256]
  · have h2 : x ^ 2 ≤ x ^ (256 : ℕ) := pow_le_pow_right₀ h (by norm_num)
    nlinarith [pow_nonneg hx 256]

/-- Generic limit of a product when both factors converge in `L¹` and are uniformly bounded. -/
theorem ei_tendsto_prod_L1 {k : ℕ} {x h : ℕ → (Fin k → Phase) → ℝ}
    {x0 h0 : (Fin k → Phase) → ℝ} {M H : ℝ} (hM : 0 ≤ M)
    (hx0 : ∀ z, |x0 z| ≤ M)
    (hh : ∀ n z, |h n z| ≤ H) (hh0 : ∀ z, |h0 z| ≤ H)
    (hxi : ∀ n, Integrable (x n)) (hxi0 : Integrable x0)
    (hhi : ∀ n, Integrable (h n)) (hhi0 : Integrable h0)
    (hx1 : Tendsto (fun n => ∫ z, |x n z - x0 z|) atTop (𝓝 0))
    (hh1 : Tendsto (fun n => ∫ z, |h n z - h0 z|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, x n z * h n z) atTop (𝓝 (∫ z, x0 z * h0 z)) := by
  have hint : ∀ n, Integrable (fun z => x n z * h n z) := fun n =>
    Integrable.mono' ((hxi n).abs.const_mul H)
      ((hxi n).aestronglyMeasurable.mul (hhi n).aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm H]
        exact mul_le_mul_of_nonneg_left (hh n z) (abs_nonneg _))
  have hint0 : Integrable (fun z => x0 z * h0 z) :=
    Integrable.mono' ((hxi0.abs).const_mul H)
      (hxi0.aestronglyMeasurable.mul hhi0.aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm H]
        exact mul_le_mul_of_nonneg_left (hh0 z) (abs_nonneg _))
  have hdx : ∀ n, Integrable (fun z => |x n z - x0 z|) := fun n => ((hxi n).sub hxi0).abs
  have hdh : ∀ n, Integrable (fun z => |h n z - h0 z|) := fun n => ((hhi n).sub hhi0).abs
  have key : ∀ n, ‖(∫ z, x n z * h n z) - ∫ z, x0 z * h0 z‖
      ≤ H * (∫ z, |x n z - x0 z|) + M * (∫ z, |h n z - h0 z|) := by
    intro n
    rw [Real.norm_eq_abs, ← integral_sub (hint n) hint0]
    calc |∫ z, (x n z * h n z - x0 z * h0 z)|
        ≤ ∫ z, |x n z * h n z - x0 z * h0 z| := abs_integral_le_integral_abs
      _ ≤ ∫ z, (H * |x n z - x0 z| + M * |h n z - h0 z|) := by
          refine integral_mono ((hint n).sub hint0).abs (((hdx n).const_mul H).add
            ((hdh n).const_mul M)) (fun z => ?_)
          have e : x n z * h n z - x0 z * h0 z
              = (x n z - x0 z) * h n z + x0 z * (h n z - h0 z) := by ring
          rw [e]
          calc |(x n z - x0 z) * h n z + x0 z * (h n z - h0 z)|
              ≤ |(x n z - x0 z) * h n z| + |x0 z * (h n z - h0 z)| := abs_add_le _ _
            _ = |x n z - x0 z| * |h n z| + |x0 z| * |h n z - h0 z| := by rw [abs_mul, abs_mul]
            _ ≤ |x n z - x0 z| * H + M * |h n z - h0 z| :=
                add_le_add (mul_le_mul_of_nonneg_left (hh n z) (abs_nonneg _))
                  (mul_le_mul (hx0 z) le_rfl (abs_nonneg _) hM)
            _ = H * |x n z - x0 z| + M * |h n z - h0 z| := by ring
      _ = H * (∫ z, |x n z - x0 z|) + M * (∫ z, |h n z - h0 z|) := by
          rw [integral_add ((hdx n).const_mul H) ((hdh n).const_mul M), integral_const_mul,
            integral_const_mul]
  have hbd : Tendsto (fun n => H * (∫ z, |x n z - x0 z|) + M * (∫ z, |h n z - h0 z|)) atTop
      (𝓝 0) := by
    have := (hx1.const_mul H).add (hh1.const_mul M)
    rwa [mul_zero, mul_zero, add_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) key hbd

/-- Replacing `J` by its restriction to `cthickening 2 𝒦` does not change the mollification
at points of `cthickening δ 𝒦` for `δ ≤ 1`. -/
theorem ei_mollConv_indicator {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {𝒦 : Set (Fin k → Phase)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : (Fin k → Phase) → V} {z : Fin k → Phase} (hz : z ∈ cthickening δ 𝒦) :
    mollConv (mollifier (E := Fin k → Phase) δ hδ) ((cthickening 2 𝒦).indicator J) z
      = mollConv (mollifier (E := Fin k → Phase) δ hδ) J z := by
  unfold mollConv
  congr 1
  funext y
  by_cases hy : y ∈ cthickening 2 𝒦
  · rw [indicator_of_mem hy]
  · have h0 : mollifier (E := Fin k → Phase) δ hδ (z - y) = 0 := by
      by_contra hne
      have hlt : ‖z - y‖ < δ := lt_of_not_ge fun h => hne (mollifier_eq_zero δ hδ h)
      have hdist : dist y z ≤ δ := by rw [dist_comm, dist_eq_norm]; exact hlt.le
      have hy' : y ∈ cthickening δ (cthickening δ 𝒦) :=
        mem_cthickening_of_dist_le y z δ _ hz hdist
      exact hy (cthickening_mono (by linarith) 𝒦
        (cthickening_cthickening_subset hδ.le hδ.le 𝒦 hy'))
    simp [h0, indicator_of_notMem hy]

/-- Weighted power limit in `L¹`: `∫ |G_δ^m w − g^m w| → 0` for the mollified `G_δ = φ_δ ⋆ g`. -/
theorem ei_pow_weight_L1 {k : ℕ} {g w : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {Cg W : ℝ} (m : ℕ) (hm : 1 ≤ m) (hCg : 0 ≤ Cg)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hw : ∀ z, |w z| ≤ W) :
    Tendsto (fun n : ℕ => ∫ z, |mollConv (mollifier (E := Fin k → Phase)
      (1 / ((n : ℝ) + 1)) (by positivity)) g z ^ m * w z - g z ^ m * w z|) atTop (𝓝 0) := by
  have hgI : Integrable g := integrable_of_bdd_compact hgm (C := Cg)
    (fun y => by rw [abs_of_nonneg (hg0 y)]; exact hgC y) h𝒦 hgs
  have hL := (ei_L1_mollConv (k := k) (f := g) hgI).const_mul ((m : ℝ) * Cg ^ (m - 1) * W)
  rw [mul_zero] at hL
  refine squeeze_zero (fun n => integral_nonneg fun z => abs_nonneg _) (fun n => ?_) hL
  have hGI := ei_mollConv_integrable (1 / ((n : ℝ) + 1)) (by positivity) h𝒦 hgm hg0 hgC hgs
  have hR : Integrable (fun z => ((m : ℝ) * Cg ^ (m - 1) * W) *
      ‖mollConv (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) (by positivity)) g z - g z‖) :=
    ((hGI.sub hgI).norm).const_mul _
  refine le_of_le_of_eq (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) hR
    (ae_of_all _ fun z => ?_)) (integral_const_mul _ _)
  dsimp only
  have hG0 := mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
  have hGC := mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
  have hp := ei_pow_diff hm hG0 hGC (hg0 z) (hgC z)
  have e : mollConv (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) (by positivity)) g z ^ m
      * w z - g z ^ m * w z = (mollConv (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1))
        (by positivity)) g z ^ m - g z ^ m) * w z := by ring
  rw [e, abs_mul, Real.norm_eq_abs]
  calc |mollConv (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) (by positivity)) g z ^ m
        - g z ^ m| * |w z|
      ≤ ((m : ℝ) * Cg ^ (m - 1) * |mollConv (mollifier (E := Fin k → Phase)
          (1 / ((n : ℝ) + 1)) (by positivity)) g z - g z|) * W :=
        mul_le_mul hp (hw z) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hCg _)) (abs_nonneg _))
    _ = ((m : ℝ) * Cg ^ (m - 1) * W) * |mollConv (mollifier (E := Fin k → Phase)
          (1 / ((n : ℝ) + 1)) (by positivity)) g z - g z| := by ring

/-- The sequential mollifier `φ_n` with `δ_n = 1/(n+1)`. -/
noncomputable abbrev eiφ {k : ℕ} (n : ℕ) : (Fin k → Phase) → ℝ :=
  mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) (by positivity)

/-- The sequential radii satisfy `δ_n ≤ 1`. -/
theorem ei_delta_le_one (n : ℕ) : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The mollification of `g` vanishes outside `cthickening 1 𝒦`. -/
theorem ei_G_zero_off {k : ℕ} {g : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)}
    (n : ℕ) (hgs : ∀ z, z ∉ 𝒦 → g z = 0) {z : Fin k → Phase}
    (hz : z ∉ cthickening 1 𝒦) : mollConv (eiφ n) g z = 0 :=
  mollConv_eq_zero_of_far (1 / ((n : ℝ) + 1)) (by positivity) hgs
    (fun hc => hz (cthickening_mono (ei_delta_le_one n) 𝒦 hc))

/-- Integrability of a power of a bounded function supported in a compact set. -/
theorem ei_pow_integrable {k : ℕ} {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    {g : (Fin k → Phase) → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    {Cg : ℝ} (hgC : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun z => g z ^ m) := by
  refine integrable_of_bdd_compact (hgm.pow_const m) (C := Cg ^ m) (fun y => ?_) h𝒦
    (fun y hy => ?_)
  · rw [abs_of_nonneg (pow_nonneg (hg0 y) m)]
    exact pow_le_pow_left₀ (hg0 y) (hgC y) m
  · rw [hgs y hy, zero_pow (by omega)]

/-- Integrability of a power of a mollification of a function supported in `𝒦`. -/
theorem ei_pow_mollConv_integrable {k : ℕ} (n : ℕ) {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {g : (Fin k → Phase) → ℝ} (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    {Cg : ℝ} (hgC : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun z => mollConv (eiφ n) g z ^ m) := by
  have hKc : IsCompact (cthickening (1 / ((n : ℝ) + 1)) 𝒦) := h𝒦.cthickening
  refine integrable_of_bdd_compact
    ((ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hgm).pow_const m)
    (C := Cg ^ m) (fun y => ?_) hKc (fun y hy => ?_)
  · rw [abs_of_nonneg (pow_nonneg (mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 y) m)]
    exact pow_le_pow_left₀ (mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 y)
      (mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC y) m
  · show mollConv (eiφ n) g y ^ m = 0
    rw [mollConv_eq_zero_of_far (1 / ((n : ℝ) + 1)) (by positivity) hgs hy, zero_pow (by omega)]

/-- `L²` convergence of the sequential mollifications. -/
theorem ei_tendsto_L2_mollConv {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {f : (Fin k → Phase) → V} (hf : Integrable f)
    (hf2 : Integrable (fun y => ‖f y‖ ^ 2)) :
    Tendsto (fun n : ℕ => ∫ z, ‖mollConv (eiφ n) f z - f z‖ ^ 2) atTop (𝓝 0) := by
  refine ei_tendsto_of_delta fun ε hε => ?_
  obtain ⟨δ0, hδ0, hδ⟩ := exists_integral_norm_sq_mollConv_sub_le hf hf2 hε
  refine ⟨δ0, hδ0, fun n hn => ?_⟩
  have h0 : 0 ≤ ∫ z, ‖mollConv (eiφ n) f z - f z‖ ^ 2 :=
    integral_nonneg fun z => by positivity
  rw [sub_zero, abs_of_nonneg h0]
  exact hδ _ (by positivity) hn

/-- Measurability of the commutator term for a fixed time. -/
theorem ei_measurable_commK {k : ℕ} (δ : ℝ) (hδ : 0 < δ) {T : (Fin k → Phase) → (Fin k → Phase)}
    (hT : Continuous T) {g : (Fin k → Phase) → ℝ} (hg : Measurable g) :
    Measurable (commK δ hδ T g) := by
  have h := measurable_commK_joint δ hδ hT (g := fun p : ℝ × (Fin k → Phase) => g p.2)
    (hg.comp measurable_snd)
  exact h.comp (measurable_const.prodMk measurable_id :
    Measurable fun z : Fin k → Phase => ((0 : ℝ), z))

/-- The `L¹` norm of the commutator term tends to zero along `δ_n`. -/
theorem ei_tendsto_commK_L1 {k : ℕ} {T : (Fin k → Phase) → (Fin k → Phase)} (hTc : Continuous T)
    (hdiv : ∀ χ : (Fin k → Phase) → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ →
      ∫ y, fderiv ℝ χ y (T y) = 0)
    {L : ℝ} (hL : 0 ≤ L) (hTL : ∀ y z, ‖T y - T z‖ ≤ L * ‖y - z‖)
    {g : (Fin k → Phase) → ℝ} (hgm : Measurable g) (hgI : Integrable g) :
    Tendsto (fun n : ℕ => ∫ z, ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖) atTop
      (𝓝 0) := by
  refine ei_tendsto_of_delta fun ε hε => ?_
  obtain ⟨δ0, hδ0, hδ⟩ := exists_integral_norm_commK_le hTc hdiv hL hTL hgm hgI hε
  refine ⟨δ0, hδ0, fun n hn => ?_⟩
  have h0 : 0 ≤ ∫ z, ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖ :=
    integral_nonneg fun z => norm_nonneg _
  rw [sub_zero, abs_of_nonneg h0]
  exact hδ _ (by positivity) hn

/-- Fixed-time limit of `∫ G_δ^256 c` for a bounded integrable weight `c`. -/
theorem ei_tendsto_pow_weight {k : ℕ} {g c : (Fin k → Phase) → ℝ} {𝒦 K : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {Cg H : ℝ} (hCg : 0 ≤ Cg) (hH : 0 ≤ H) (hgm : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0)
    (hcm : Measurable c) (hcb : ∀ z, |c z| ≤ H) (hK : IsCompact K) (hcs : ∀ z, z ∉ K → c z = 0) :
    Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) g z ^ 256 * c z) atTop
      (𝓝 (∫ z, g z ^ 256 * c z)) := by
  have hcI : Integrable c := integrable_of_bdd_compact hcm (C := H) hcb hK hcs
  have hL1 : Tendsto (fun n : ℕ => ∫ z, |mollConv (eiφ n) g z ^ 256 - g z ^ 256|) atTop
      (𝓝 0) := by
    have := ei_pow_weight_L1 h𝒦 256 (by norm_num) hCg hgm hg0 hgC hgs
      (w := fun _ => 1) (W := 1) (fun z => by simp)
    simpa only [mul_one] using this
  have := ei_tendsto_prod_L1 (x := fun n z => mollConv (eiφ n) g z ^ 256)
    (h := fun _ => c) (x0 := fun z => g z ^ 256) (h0 := c) (M := Cg ^ 256) (H := H)
    (pow_nonneg hCg 256)
    (fun z => by
      rw [abs_of_nonneg (pow_nonneg (hg0 z) 256)]
      exact pow_le_pow_left₀ (hg0 z) (hgC z) 256)
    (fun n z => hcb z) hcb
    (fun n => ei_pow_mollConv_integrable n h𝒦 hgm hg0 hgC hgs 256 (by norm_num))
    (ei_pow_integrable h𝒦 hgm hg0 hgC hgs 256 (by norm_num))
    (fun n => hcI) hcI hL1 (by simp only [sub_self, abs_zero, integral_zero]; exact tendsto_const_nhds)
  exact this

/-- Fixed-time limit of the `J`-term `∫ G_δ^254 ‖φ_δ ⋆ J‖² w`. -/
theorem ei_tendsto_sq_term {k : ℕ} {g w : (Fin k → Phase) → ℝ} {J : (Fin k → Phase) → Pos}
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) {Cg W CJ : ℝ} (hCg : 0 ≤ Cg) (hW : 0 ≤ W)
    (hCJ : 0 ≤ CJ) (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hwm : Measurable w) (hw0 : ∀ z, 0 < w z)
    (hwW : ∀ z ∈ cthickening 1 𝒦, |w z| ≤ W) (hJm : Measurable J)
    (hJl : ∫⁻ z, (‖J z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ) :
    Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) g z ^ 254 * ‖mollConv (eiφ n) J z‖ ^ 2 * w z)
      atTop (𝓝 (∫ z, g z ^ 254 * ‖J z‖ ^ 2 * w z)) := by
  have hKc1 : IsCompact (cthickening 1 𝒦) := h𝒦.cthickening
  have hKc2 : IsCompact (cthickening 2 𝒦) := h𝒦.cthickening
  have hm1 : MeasurableSet (cthickening 1 𝒦) := hKc1.isClosed.measurableSet
  have hm2 : MeasurableSet (cthickening 2 𝒦) := hKc2.isClosed.measurableSet
  obtain ⟨Jp, hJp⟩ : ∃ f : (Fin k → Phase) → Pos, f = (cthickening 2 𝒦).indicator J :=
    ⟨_, rfl⟩
  obtain ⟨wp, hwp⟩ : ∃ f : (Fin k → Phase) → ℝ, f = (cthickening 1 𝒦).indicator w :=
    ⟨_, rfl⟩
  have hJpm : Measurable Jp := by rw [hJp]; exact hJm.indicator hm2
  have hwpm : Measurable wp := by rw [hwp]; exact hwm.indicator hm1
  have hwpb : ∀ z, |wp z| ≤ W := by
    intro z
    rw [hwp]
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]; exact hwW z hz
    · rw [indicator_of_notMem hz, abs_zero]; exact hW
  have hwp0 : ∀ z, 0 ≤ wp z := by
    intro z
    rw [hwp]
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]; exact (hw0 z).le
    · rw [indicator_of_notMem hz]
  -- integrability of `Jp`
  have hJ256 := integrable_pow256_of_lint hJm hCJ hJl
  have hJp256 : Integrable (fun z => ‖Jp z‖ ^ (256 : ℕ)) := by
    have h := hJ256.1.indicator hm2
    rw [hJp]
    convert h using 1
    funext z
    by_cases hz : z ∈ cthickening 2 𝒦
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]
  have hJpb1 : ∀ z, ‖Jp z‖ ≤ (cthickening 2 𝒦).indicator (fun _ => (1 : ℝ)) z
      + ‖Jp z‖ ^ (256 : ℕ) := by
    intro z
    by_cases hz : z ∈ cthickening 2 𝒦
    · simp only [indicator_of_mem hz]
      exact le_one_add_pow256 _ (norm_nonneg _)
    · have h0 : Jp z = 0 := by rw [hJp, indicator_of_notMem hz]
      simp [h0, indicator_of_notMem hz]
  have hJpb2 : ∀ z, ‖Jp z‖ ^ 2 ≤ (cthickening 2 𝒦).indicator (fun _ => (1 : ℝ)) z
      + ‖Jp z‖ ^ (256 : ℕ) := by
    intro z
    by_cases hz : z ∈ cthickening 2 𝒦
    · simp only [indicator_of_mem hz]
      exact ei_sq_le_one_add_pow256 _ (norm_nonneg _)
    · have h0 : Jp z = 0 := by rw [hJp, indicator_of_notMem hz]
      simp [h0, indicator_of_notMem hz]
  have hIind := integrable_indicator_const_of_isCompact hKc2 (1 : ℝ)
  have hJp1 : Integrable (fun z => ‖Jp z‖) :=
    Integrable.mono' (hIind.add hJp256) hJpm.norm.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hJpb1 z)
  have hJp2 : Integrable (fun z => ‖Jp z‖ ^ 2) :=
    Integrable.mono' (hIind.add hJp256) (hJpm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hJpb2 z)
  have hJpI : Integrable Jp := (integrable_norm_iff hJpm.aestronglyMeasurable).1 hJp1
  -- the bounded weights and the pointwise identities
  have hbd : ∀ n z, 0 ≤ mollConv (eiφ n) g z ^ 254 * wp z
      ∧ mollConv (eiφ n) g z ^ 254 * wp z ≤ Cg ^ 254 * W := by
    intro n z
    have hG0 : 0 ≤ mollConv (eiφ n) g z :=
      mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
    have hGC : mollConv (eiφ n) g z ≤ Cg :=
      mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
    have hG2 : mollConv (eiφ n) g z ^ 254 ≤ Cg ^ 254 := pow_le_pow_left₀ hG0 hGC 254
    exact ⟨mul_nonneg (pow_nonneg hG0 254) (hwp0 z),
      mul_le_mul hG2 ((le_abs_self _).trans (hwpb z)) (hwp0 z) (pow_nonneg hCg 254)⟩
  have hbd0 : ∀ z, 0 ≤ g z ^ 254 * wp z ∧ g z ^ 254 * wp z ≤ Cg ^ 254 * W := by
    intro z
    have hG2 : g z ^ 254 ≤ Cg ^ 254 := pow_le_pow_left₀ (hg0 z) (hgC z) 254
    exact ⟨mul_nonneg (pow_nonneg (hg0 z) 254) (hwp0 z),
      mul_le_mul hG2 ((le_abs_self _).trans (hwpb z)) (hwp0 z) (pow_nonneg hCg 254)⟩
  have hai : ∀ n, Integrable (fun z => mollConv (eiφ n) g z ^ 254 * wp z) := by
    intro n
    have hKc : IsCompact (cthickening 1 𝒦) := hKc1
    refine integrable_of_bdd_compact
      (((ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hgm).pow_const 254).mul hwpm)
      (C := Cg ^ 254 * W) (fun z => ?_) hKc (fun z hz => ?_)
    · rw [abs_of_nonneg (hbd n z).1]; exact (hbd n z).2
    · show mollConv (eiφ n) g z ^ 254 * wp z = 0
      rw [ei_G_zero_off n hgs hz, zero_pow (by norm_num), zero_mul]
  have hai0 : Integrable (fun z => g z ^ 254 * wp z) :=
    integrable_of_bdd_compact ((hgm.pow_const 254).mul hwpm) (C := Cg ^ 254 * W)
      (fun z => by rw [abs_of_nonneg (hbd0 z).1]; exact (hbd0 z).2) h𝒦
      (fun z hz => by show g z ^ 254 * wp z = 0; rw [hgs z hz, zero_pow (by norm_num), zero_mul])
  have P1 : ∀ n z, mollConv (eiφ n) g z ^ 254 * ‖mollConv (eiφ n) J z‖ ^ 2 * w z
      = mollConv (eiφ n) g z ^ 254 * wp z * ‖mollConv (eiφ n) Jp z‖ ^ 2 := by
    intro n z
    by_cases hz : z ∈ cthickening (1 / ((n : ℝ) + 1)) 𝒦
    · have hzK1 : z ∈ cthickening 1 𝒦 := cthickening_mono (ei_delta_le_one n) 𝒦 hz
      rw [hJp, ei_mollConv_indicator (by positivity) (ei_delta_le_one n) hz, hwp,
        indicator_of_mem hzK1]
      ring
    · rw [mollConv_eq_zero_of_far (1 / ((n : ℝ) + 1)) (by positivity) hgs hz]
      simp
  have P2 : ∀ z, g z ^ 254 * ‖J z‖ ^ 2 * w z = g z ^ 254 * wp z * ‖Jp z‖ ^ 2 := by
    intro z
    by_cases hz : z ∈ 𝒦
    · have hzK1 : z ∈ cthickening 1 𝒦 := mem_cthickening_of_dist_le z z 1 _ hz (by simp)
      have hzK2 : z ∈ cthickening 2 𝒦 := mem_cthickening_of_dist_le z z 2 _ hz (by simp)
      rw [hJp, indicator_of_mem hzK2, hwp, indicator_of_mem hzK1]
      ring
    · rw [hgs z hz]; simp
  have hf2 : ∀ n, Integrable (fun z => ‖mollConv (eiφ n) Jp z‖ ^ 2) := by
    intro n
    have hδn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨Cφ, hCφ⟩ := mollifier_abs_le (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) hδn
    have hφc : Continuous (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) hδn) :=
      (mollifier_contDiff (E := Fin k → Phase) 0 _ hδn).continuous
    have hφi : Integrable (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) hδn) :=
      hφc.integrable_of_hasCompactSupport
        (mollifier_hasCompactSupport (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) hδn)
    exact integrable_norm_sq_mollConv (fun x => mollifier_nonneg _ hδn x) hCφ hφi
      (mollifier_integral _ hδn) hφc hJpI hJp1 hJp2
  have key := ei_tendsto_weighted_sq (a := fun n z => mollConv (eiφ n) g z ^ 254 * wp z)
    (a0 := fun z => g z ^ 254 * wp z) (M := Cg ^ 254 * W)
    (f := fun n z => mollConv (eiφ n) Jp z) (f0 := Jp)
    (fun n => ((ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hgm).pow_const 254).mul hwpm)
    hai hai0 (fun n z => hbd n z) hbd0
    (fun n => ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hJpm) hJpm hf2 hJp2
    (ei_pow_weight_L1 h𝒦 254 (by norm_num) hCg hgm hg0 hgC hgs hwpb)
    (ei_tendsto_L2_mollConv hJpI hJp2)
  rw [integral_congr_ae (ae_of_all _ fun z => P2 z)]
  exact Tendsto.congr (fun n => integral_congr_ae (ae_of_all _ fun z => (P1 n z).symm)) key

/-- Fixed-time limit of the commutator term `∫ 256 G_δ^255 c (R_δ + φ_δ ⋆ (Wf g))`. -/
theorem ei_tendsto_comm_term {k : ℕ} {T : (Fin k → Phase) → (Fin k → Phase)}
    (hTc : Continuous T) {L : ℝ} (hL : 0 ≤ L) (hTL : ∀ y z, ‖T y - T z‖ ≤ L * ‖y - z‖)
    (hdiv : ∀ χ : (Fin k → Phase) → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ →
      ∫ y, fderiv ℝ χ y (T y) = 0)
    {g Wf : (Fin k → Phase) → ℝ} {𝒦 K : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    (hK : IsCompact K) {Cg CW W : ℝ} (hCg : 0 ≤ Cg) (hCW : 0 ≤ CW) (hW : 0 ≤ W)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z)
    (hWb : ∀ z, Wf z ≤ CW)
    {c : (Fin k → Phase) → ℝ} (hcm : Measurable c) (hcb : ∀ z, |c z| ≤ W)
    (hcs : ∀ z, z ∉ K → c z = 0) :
    Tendsto (fun n : ℕ => ∫ z, 256 * mollConv (eiφ n) g z ^ 255 * c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z))
      atTop (𝓝 (∫ z, 256 * g z ^ 255 * c z * (Wf z * g z))) := by
  have hgI : Integrable g :=
    integrable_of_bdd_compact (C := Cg) hgm (fun y => by rw [abs_of_nonneg (hg0 y)]; exact hgC y)
      h𝒦 hgs
  have hWgm : Measurable (fun z => Wf z * g z) := hWm.mul hgm
  have hWg0 : ∀ z, 0 ≤ Wf z * g z := fun z => mul_nonneg (hW0 z) (hg0 z)
  have hWgC : ∀ z, Wf z * g z ≤ CW * Cg := fun z => mul_le_mul (hWb z) (hgC z) (hg0 z) hCW
  have hWgs : ∀ z, z ∉ 𝒦 → Wf z * g z = 0 := fun z hz => by rw [hgs z hz, mul_zero]
  have hWgI : Integrable (fun z => Wf z * g z) :=
    integrable_of_bdd_compact (C := CW * Cg) hWgm
      (fun y => by rw [abs_of_nonneg (hWg0 y)]; exact hWgC y) h𝒦 hWgs
  have hXb : ∀ n z, |256 * mollConv (eiφ n) g z ^ 255 * c z| ≤ 256 * Cg ^ 255 * W := by
    intro n z
    have hG0 := mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
    have hGC := mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 256), abs_pow,
      abs_of_nonneg hG0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hGC 255) (by norm_num))
      (hcb z) (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCg 255))
  have hX0b : ∀ z, |256 * g z ^ 255 * c z| ≤ 256 * Cg ^ 255 * W := by
    intro z
    have hG0 := hg0 z
    have hGC := hgC z
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 256), abs_pow,
      abs_of_nonneg hG0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hGC 255) (by norm_num))
      (hcb z) (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCg 255))
  have hmb : ∀ n z, |mollConv (eiφ n) (fun y => Wf y * g y) z| ≤ CW * Cg := by
    intro n z
    rw [abs_of_nonneg (mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hWg0 z)]
    exact mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hWgm hWg0 hWgC z
  have hXm : ∀ n, Measurable (fun z => 256 * mollConv (eiφ n) g z ^ 255 * c z) := fun n =>
    (measurable_const.mul
      ((ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hgm).pow_const 255)).mul hcm
  have hmeas : ∀ n, Measurable (mollConv (eiφ n) (fun y => Wf y * g y)) := fun n =>
    ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hWgm
  have hLn : ∀ n : ℕ, Integrable (fun z => ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖) :=
    fun n => integrable_norm_commK hTc hL hTL _ (by positivity) hgm hgI
  have hsplit : ∀ n : ℕ, ∫ z, 256 * mollConv (eiφ n) g z ^ 255 * c z *
      (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
        + mollConv (eiφ n) (fun y => Wf y * g y) z)
      = (∫ z, (256 * mollConv (eiφ n) g z ^ 255 * c z)
          * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z)
        + ∫ z, mollConv (eiφ n) (fun y => Wf y * g y) z
          * (256 * mollConv (eiφ n) g z ^ 255 * c z) := by
    intro n
    have hI1 : Integrable (fun z => (256 * mollConv (eiφ n) g z ^ 255 * c z)
        * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z) := by
      refine Integrable.mono' ((hLn n).const_mul (256 * Cg ^ 255 * W))
        ((hXm n).mul (ei_measurable_commK _ (by positivity) hTc hgm)).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hXb n z) (norm_nonneg _)
    have hI2 : Integrable (fun z => mollConv (eiφ n) (fun y => Wf y * g y) z
        * (256 * mollConv (eiφ n) g z ^ 255 * c z)) := by
      refine integrable_of_bdd_compact ((hmeas n).mul (hXm n))
        (C := CW * Cg * (256 * Cg ^ 255 * W)) (fun z => ?_) hK (fun z hz => ?_)
      · rw [abs_mul]
        exact mul_le_mul (hmb n z) (hXb n z) (abs_nonneg _)
          (mul_nonneg hCW hCg)
      · show mollConv (eiφ n) (fun y => Wf y * g y) z * (256 * mollConv (eiφ n) g z ^ 255 * c z) = 0
        rw [hcs z hz, mul_zero, mul_zero]
    rw [← integral_add hI1 hI2]
    congr 1
    funext z
    ring
  have hZ : Tendsto (fun n : ℕ => ∫ z, (256 * mollConv (eiφ n) g z ^ 255 * c z)
      * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z) atTop (𝓝 0) := by
    have hbd : ∀ n : ℕ, ‖∫ z, (256 * mollConv (eiφ n) g z ^ 255 * c z)
        * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖
        ≤ (256 * Cg ^ 255 * W) * ∫ z, ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖ := by
      intro n
      rw [Real.norm_eq_abs]
      calc |∫ z, (256 * mollConv (eiφ n) g z ^ 255 * c z)
            * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z|
          ≤ ∫ z, |(256 * mollConv (eiφ n) g z ^ 255 * c z)
            * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z| := abs_integral_le_integral_abs
        _ ≤ ∫ z, (256 * Cg ^ 255 * W) * ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _)
            ((hLn n).const_mul _) (ae_of_all _ fun z => ?_)
          dsimp only
          rw [abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hXb n z) (abs_nonneg _)
        _ = (256 * Cg ^ 255 * W) * ∫ z, ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖ :=
          integral_const_mul _ _
    have hT0 : Tendsto (fun n : ℕ => (256 * Cg ^ 255 * W)
        * ∫ z, ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖) atTop (𝓝 0) := by
      have := (ei_tendsto_commK_L1 hTc hdiv hL hTL hgm hgI).const_mul (256 * Cg ^ 255 * W)
      rwa [mul_zero] at this
    exact squeeze_zero_norm hbd hT0
  have hmI : ∀ n, Integrable (mollConv (eiφ n) (fun y => Wf y * g y)) := fun n =>
    ei_mollConv_integrable (1 / ((n : ℝ) + 1)) (by positivity) h𝒦 hWgm hWg0 hWgC hWgs
  have hXI : ∀ n, Integrable (fun z => 256 * mollConv (eiφ n) g z ^ 255 * c z) := fun n =>
    integrable_of_bdd_compact (hXm n) (C := 256 * Cg ^ 255 * W) (fun z => hXb n z) hK
      (fun z hz => by show 256 * mollConv (eiφ n) g z ^ 255 * c z = 0; rw [hcs z hz, mul_zero])
  have hX0I : Integrable (fun z => 256 * g z ^ 255 * c z) :=
    integrable_of_bdd_compact
      ((measurable_const.mul ((hgm.pow_const 255))).mul hcm) (C := 256 * Cg ^ 255 * W)
      (fun z => hX0b z) hK
      (fun z hz => by show 256 * g z ^ 255 * c z = 0; rw [hcs z hz, mul_zero])
  have e : ∀ a b c' : ℝ, |256 * a * c' - 256 * b * c'| = 256 * |a * c' - b * c'| := by
    intro a b c'
    rw [show 256 * a * c' - 256 * b * c' = 256 * (a * c' - b * c') by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 256)]
  have hh1 : Tendsto (fun n : ℕ => ∫ z, |256 * mollConv (eiφ n) g z ^ 255 * c z
      - 256 * g z ^ 255 * c z|) atTop (𝓝 0) := by
    have hpw := (ei_pow_weight_L1 h𝒦 255 (by norm_num) hCg hgm hg0 hgC hgs hcb).const_mul 256
    rw [mul_zero] at hpw
    refine hpw.congr (fun n => ?_)
    rw [← integral_const_mul]
    congr 1
    funext z
    rw [e]
  have hW' := ei_tendsto_prod_L1 (x := fun n => mollConv (eiφ n) (fun y => Wf y * g y))
    (h := fun n z => 256 * mollConv (eiφ n) g z ^ 255 * c z)
    (x0 := fun z => Wf z * g z) (h0 := fun z => 256 * g z ^ 255 * c z)
    (M := CW * Cg) (H := 256 * Cg ^ 255 * W) (mul_nonneg hCW hCg)
    (fun z => by rw [abs_of_nonneg (hWg0 z)]; exact hWgC z)
    (fun n z => hX0b z |> fun _ => hXb n z) (fun z => hX0b z) hmI hWgI hXI hX0I
    (by simpa only [Real.norm_eq_abs] using ei_L1_mollConv (k := k) hWgI) hh1
  have hsum := hZ.add hW'
  have hlim : ∫ z, Wf z * g z * (256 * g z ^ 255 * c z)
      = ∫ z, 256 * g z ^ 255 * c z * (Wf z * g z) :=
    integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [zero_add, hlim] at hsum
  exact Tendsto.congr (fun n => (hsplit n).symm) hsum

/-- The energy bracket `B(u,z)` multiplying `G^256 w` in `energy_moll`, as a function of `(u,z)`. -/
noncomputable def eiBracket {k : ℕ} (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (w : ℝ → (Fin k → Phase) → ℝ) (q : ℝ × (Fin k → Phase)) : ℝ :=
  (fderiv ℝ (fun r : ℝ => w r q.2) q.1 1 + (∑ i : Fin k,
      (inner ℝ (q.2 i).2 (gradient (fun x => w q.1 (Function.update q.2 i (x, (q.2 i).2))) (q.2 i).1)
        + inner ℝ (b q.2 i) (gradient (fun v => w q.1 (Function.update q.2 i ((q.2 i).1, v))) (q.2 i).2)
        + σ * Laplacian.laplacian (fun v => w q.1 (Function.update q.2 i ((q.2 i).1, v))) (q.2 i).2)))
    / w q.1 q.2
    + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w q.1 (Function.update q.2 i ((q.2 i).1, v))))
      (q.2 i).2‖ ^ 2

/-- Joint continuity of the energy bracket. -/
theorem ei_bracket_continuous {k : ℕ} (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    {Lb : ℝ≥0} (hb : LipschitzWith Lb b) (w : ℝ → (Fin k → Phase) → ℝ)
    (hw : ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) => w q.1 q.2) (hw0 : ∀ t z, 0 < w t z) :
    Continuous (eiBracket σ b w) := by
  have hWd : ∀ q : ℝ × (Fin k → Phase), DifferentiableAt ℝ (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) q :=
    fun q => hw.differentiable (by norm_num) q
  have e : eiBracket σ b w = fun q : ℝ × (Fin k → Phase) =>
      (fderiv ℝ (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) q (1, 0) + (∑ i : Fin k,
        (inner ℝ (q.2 i).2 (gradient (fun x => w q.1 (Function.update q.2 i (x, (q.2 i).2))) (q.2 i).1)
          + inner ℝ (b q.2 i) (gradient (fun v => w q.1 (Function.update q.2 i ((q.2 i).1, v))) (q.2 i).2)
          + σ * Laplacian.laplacian (fun v => w q.1 (Function.update q.2 i ((q.2 i).1, v))) (q.2 i).2)))
      / w q.1 q.2
      + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w q.1 (Function.update q.2 i ((q.2 i).1, v))))
        (q.2 i).2‖ ^ 2 := by
    funext q
    unfold eiBracket
    rw [fderiv_slice_fst (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) q.1 q.2 (hWd (q.1, q.2))]
  rw [e]
  exact (((continuous_joint_dw (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) hw).add
    (continuous_joint_S (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) hw b hb.continuous σ)).div
    hw.continuous (fun q => (hw0 q.1 q.2).ne')).add
    (continuous_const.mul (continuous_joint_Q (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) hw
      (fun q => hw0 q.1 q.2)))

/-- Integrability and an `L²` bound for the restriction of `J` to `cthickening 2 𝒦`. -/
theorem ei_Jp_facts {k : ℕ} {J : (Fin k → Phase) → Pos} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {CJ : ℝ} (hCJ : 0 ≤ CJ) (hJm : Measurable J)
    (hJl : ∫⁻ z, (‖J z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ) :
    Integrable (fun z => ‖(cthickening 2 𝒦).indicator J z‖ ^ 2)
    ∧ Integrable (fun z => ‖(cthickening 2 𝒦).indicator J z‖)
    ∧ Integrable ((cthickening 2 𝒦).indicator J)
    ∧ ∫ z, ‖(cthickening 2 𝒦).indicator J z‖ ^ 2
      ≤ (volume (cthickening 2 𝒦)).toReal + CJ := by
  have hKc2 : IsCompact (cthickening 2 𝒦) := h𝒦.cthickening
  have hm2 : MeasurableSet (cthickening 2 𝒦) := hKc2.isClosed.measurableSet
  have hJpm : Measurable ((cthickening 2 𝒦).indicator J) := hJm.indicator hm2
  have hl : ∫⁻ z, (‖(cthickening 2 𝒦).indicator J z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ := by
    refine (lintegral_mono fun z => ?_).trans hJl
    by_cases hz : z ∈ cthickening 2 𝒦
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, nnnorm_zero, ENNReal.coe_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 256)]
      exact zero_le
  obtain ⟨hP, hPle⟩ := integrable_pow256_of_lint hJpm hCJ hl
  have hpb1 : ∀ z, ‖(cthickening 2 𝒦).indicator J z‖ ≤ (cthickening 2 𝒦).indicator (fun _ => (1 : ℝ)) z
      + ‖(cthickening 2 𝒦).indicator J z‖ ^ (256 : ℕ) := by
    intro z
    by_cases hz : z ∈ cthickening 2 𝒦
    · simp only [indicator_of_mem hz]
      exact le_one_add_pow256 _ (norm_nonneg _)
    · simp [indicator_of_notMem hz]
  have hpb2 : ∀ z, ‖(cthickening 2 𝒦).indicator J z‖ ^ 2 ≤ (cthickening 2 𝒦).indicator (fun _ => (1 : ℝ)) z
      + ‖(cthickening 2 𝒦).indicator J z‖ ^ (256 : ℕ) := by
    intro z
    by_cases hz : z ∈ cthickening 2 𝒦
    · simp only [indicator_of_mem hz]
      exact ei_sq_le_one_add_pow256 _ (norm_nonneg _)
    · simp [indicator_of_notMem hz]
  have hIind := integrable_indicator_const_of_isCompact hKc2 (1 : ℝ)
  have h2 : Integrable (fun z => ‖(cthickening 2 𝒦).indicator J z‖ ^ 2) :=
    Integrable.mono' (hIind.add hP) (hJpm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpb2 z)
  have h1 : Integrable (fun z => ‖(cthickening 2 𝒦).indicator J z‖) :=
    Integrable.mono' (hIind.add hP) hJpm.norm.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpb1 z)
  have h0 : Integrable ((cthickening 2 𝒦).indicator J) :=
    (integrable_norm_iff hJpm.aestronglyMeasurable).1 h1
  refine ⟨h2, h1, h0, ?_⟩
  calc ∫ z, ‖(cthickening 2 𝒦).indicator J z‖ ^ 2
      ≤ ∫ z, ((cthickening 2 𝒦).indicator (fun _ => (1 : ℝ)) z
          + ‖(cthickening 2 𝒦).indicator J z‖ ^ (256 : ℕ)) :=
        integral_mono h2 (hIind.add hP) hpb2
    _ = (volume (cthickening 2 𝒦)).toReal
          + ∫ z, ‖(cthickening 2 𝒦).indicator J z‖ ^ (256 : ℕ) := by
        rw [integral_add hIind hP, integral_indicator_const (1 : ℝ) hm2]
        simp [Measure.real]
    _ ≤ (volume (cthickening 2 𝒦)).toReal + CJ := by linarith

/-- Integrability of the sequential mollifier. -/
theorem ei_mollifier_integrable {k : ℕ} (n : ℕ) : Integrable (eiφ (k := k) n) := by
  have hδn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact (mollifier_contDiff (E := Fin k → Phase) 0 _ hδn).continuous.integrable_of_hasCompactSupport
    (mollifier_hasCompactSupport (E := Fin k → Phase) _ hδn)

/-- Uniform `L²` bound for the sequential mollification of a square integrable function. -/
theorem ei_sq_mollConv_bound {k : ℕ} (n : ℕ) {Jp : (Fin k → Phase) → Pos}
    (hJpI : Integrable Jp) (hJp1 : Integrable (fun z => ‖Jp z‖))
    (hJp2 : Integrable (fun z => ‖Jp z‖ ^ 2)) :
    Integrable (fun z => ‖mollConv (eiφ n) Jp z‖ ^ 2)
      ∧ ∫ z, ‖mollConv (eiφ n) Jp z‖ ^ 2 ≤ ∫ z, ‖Jp z‖ ^ 2 := by
  have hδn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨Cφ, hCφ⟩ := mollifier_abs_le (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) hδn
  have hφc : Continuous (eiφ (k := k) n) :=
    (mollifier_contDiff (E := Fin k → Phase) 0 _ hδn).continuous
  exact ⟨integrable_norm_sq_mollConv (fun x => mollifier_nonneg _ hδn x) hCφ
      (ei_mollifier_integrable n) (mollifier_integral _ hδn) hφc hJpI hJp1 hJp2,
    integral_norm_sq_mollConv_le (fun x => mollifier_nonneg _ hδn x) hCφ
      (ei_mollifier_integrable n) (mollifier_integral _ hδn) hφc.measurable Jp hJp1 hJp2⟩

/-- Pointwise identity moving the weight and the `J`-cutoff inside the mollification. -/
theorem ei_sq_identity {k : ℕ} {g w : (Fin k → Phase) → ℝ} {J : (Fin k → Phase) → Pos}
    {𝒦 : Set (Fin k → Phase)} (n : ℕ) (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (z : Fin k → Phase) :
    mollConv (eiφ n) g z ^ 254 * ‖mollConv (eiφ n) J z‖ ^ 2 * w z
      = mollConv (eiφ n) g z ^ 254 * ((cthickening 1 𝒦).indicator w z)
        * ‖mollConv (eiφ n) ((cthickening 2 𝒦).indicator J) z‖ ^ 2 := by
  by_cases hz : z ∈ cthickening (1 / ((n : ℝ) + 1)) 𝒦
  · have hzK1 : z ∈ cthickening 1 𝒦 := cthickening_mono (ei_delta_le_one n) 𝒦 hz
    rw [ei_mollConv_indicator (by positivity) (ei_delta_le_one n) hz,
      indicator_of_mem hzK1]
    ring
  · rw [mollConv_eq_zero_of_far (1 / ((n : ℝ) + 1)) (by positivity) hgs hz]
    simp

/-- Uniform bound for the `J`-term: `∫ G_δ^254 ‖φ_δ ⋆ J‖² w ≤ Cg^254 W (vol + CJ)` for all `δ_n`. -/
theorem ei_sq_bound {k : ℕ} {g w : (Fin k → Phase) → ℝ} {J : (Fin k → Phase) → Pos}
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) {Cg W CJ : ℝ} (hCg : 0 ≤ Cg) (hW : 0 ≤ W)
    (hCJ : 0 ≤ CJ) (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hwm : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (hwW : ∀ z ∈ cthickening 1 𝒦, |w z| ≤ W) (hJm : Measurable J)
    (hJl : ∫⁻ z, (‖J z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ) (n : ℕ) :
    ∫ z, mollConv (eiφ n) g z ^ 254 * ‖mollConv (eiφ n) J z‖ ^ 2 * w z
      ≤ Cg ^ 254 * W * ((volume (cthickening 2 𝒦)).toReal + CJ) := by
  obtain ⟨hK2a, hK2b, hK2c, hK2d⟩ := ei_Jp_facts h𝒦 hCJ hJm hJl
  have hsq := ei_sq_mollConv_bound n hK2c hK2b hK2a
  have hwp0 : ∀ z, 0 ≤ (cthickening 1 𝒦).indicator w z := fun z => by
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]; exact hw0 z
    · rw [indicator_of_notMem hz]
  have hwpW : ∀ z, (cthickening 1 𝒦).indicator w z ≤ W := fun z => by
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]; exact (le_abs_self _).trans (hwW z hz)
    · rw [indicator_of_notMem hz]; exact hW
  have hGb : ∀ z, 0 ≤ mollConv (eiφ n) g z ∧ mollConv (eiφ n) g z ≤ Cg := fun z =>
    ⟨mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z,
      mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z⟩
  calc ∫ z, mollConv (eiφ n) g z ^ 254 * ‖mollConv (eiφ n) J z‖ ^ 2 * w z
      = ∫ z, mollConv (eiφ n) g z ^ 254 * ((cthickening 1 𝒦).indicator w z)
        * ‖mollConv (eiφ n) ((cthickening 2 𝒦).indicator J) z‖ ^ 2 :=
        integral_congr_ae (ae_of_all _ fun z => ei_sq_identity n hgs z)
    _ ≤ ∫ z, (Cg ^ 254 * W) * ‖mollConv (eiφ n) ((cthickening 2 𝒦).indicator J) z‖ ^ 2 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_) (hsq.1.const_mul _)
          (ae_of_all _ fun z => ?_)
        · exact mul_nonneg (mul_nonneg (pow_nonneg (hGb z).1 254) (hwp0 z)) (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ (hGb z).1 (hGb z).2 254) (hwpW z)
              (hwp0 z) (pow_nonneg hCg 254)) (sq_nonneg _)
    _ = Cg ^ 254 * W * ∫ z, ‖mollConv (eiφ n) ((cthickening 2 𝒦).indicator J) z‖ ^ 2 :=
        integral_const_mul _ _
    _ ≤ Cg ^ 254 * W * ∫ z, ‖(cthickening 2 𝒦).indicator J z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq.2 (mul_nonneg (pow_nonneg hCg 254) hW)
    _ ≤ Cg ^ 254 * W * ((volume (cthickening 2 𝒦)).toReal + CJ) :=
        mul_le_mul_of_nonneg_left hK2d (mul_nonneg (pow_nonneg hCg 254) hW)

/-- Uniform bound for the `A`-term `∫ G_δ^256 c` on `cthickening 1 𝒦` for all `δ_n`. -/
theorem ei_A_bound {k : ℕ} {g c : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {Cg H : ℝ} (hCg : 0 ≤ Cg) (hH : 0 ≤ H) (hgm : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0)
    (hcb : ∀ z ∈ cthickening 1 𝒦, |c z| ≤ H) (n : ℕ) :
    |∫ z, mollConv (eiφ n) g z ^ 256 * c z|
      ≤ Cg ^ 256 * H * (volume (cthickening 1 𝒦)).toReal := by
  refine (abs_integral_le_integral_abs).trans (integral_le_of_support_le h𝒦.cthickening
    (c := Cg ^ 256 * H) (fun z => abs_nonneg _) (fun z hz => ?_) (fun z hz => ?_))
  · have hG0 := mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
    have hGC := mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
    rw [abs_mul, abs_pow, abs_of_nonneg hG0]
    exact mul_le_mul (pow_le_pow_left₀ hG0 hGC 256) (hcb z hz) (abs_nonneg _) (pow_nonneg hCg 256)
  · simp [ei_G_zero_off n hgs hz]

/-- Uniform bound for the commutator term `∫ 256 G_δ^255 c (R_δ + φ_δ ⋆ (Wf g))`
on `cthickening 1 𝒦` for all `δ_n`. -/
theorem ei_comm_bound {k : ℕ} {T : (Fin k → Phase) → (Fin k → Phase)} (hTc : Continuous T)
    {L : ℝ} (hL : 0 ≤ L) (hTL : ∀ y z, ‖T y - T z‖ ≤ L * ‖y - z‖)
    {g Wf c : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    {Cg CW H : ℝ} (hCg : 0 ≤ Cg) (hCW : 0 ≤ CW) (hH : 0 ≤ H)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z)
    (hWb : ∀ z, Wf z ≤ CW) (hcb : ∀ z ∈ cthickening 1 𝒦, |c z| ≤ H) (n : ℕ) :
    |∫ z, 256 * mollConv (eiφ n) g z ^ 255 * c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z)|
      ≤ 256 * Cg ^ 255 * H * (L * (∫ u : Fin k → Phase, ‖u‖ *
            ‖fderiv ℝ (mollifier (E := Fin k → Phase) 1 one_pos) u‖) * (∫ z, ‖g z‖)
          + (∫ z, ‖Wf z * g z‖)) := by
  have hgI : Integrable g :=
    integrable_of_bdd_compact (C := Cg) hgm (fun y => by rw [abs_of_nonneg (hg0 y)]; exact hgC y)
      h𝒦 hgs
  have hWgm : Measurable (fun z => Wf z * g z) := hWm.mul hgm
  have hWg0 : ∀ z, 0 ≤ Wf z * g z := fun z => mul_nonneg (hW0 z) (hg0 z)
  have hWgC : ∀ z, Wf z * g z ≤ CW * Cg := fun z => mul_le_mul (hWb z) (hgC z) (hg0 z) hCW
  have hWgs : ∀ z, z ∉ 𝒦 → Wf z * g z = 0 := fun z hz => by rw [hgs z hz, mul_zero]
  have hWgI : Integrable (fun z => Wf z * g z) :=
    integrable_of_bdd_compact (C := CW * Cg) hWgm
      (fun y => by rw [abs_of_nonneg (hWg0 y)]; exact hWgC y) h𝒦 hWgs
  have hmI : Integrable (mollConv (eiφ n) (fun y => Wf y * g y)) :=
    ei_mollConv_integrable (1 / ((n : ℝ) + 1)) (by positivity) h𝒦 hWgm hWg0 hWgC hWgs
  have hLn : Integrable (fun z => ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖) :=
    integrable_norm_commK hTc hL hTL _ (by positivity) hgm hgI
  have hC0 : 0 ≤ 256 * Cg ^ 255 * H :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCg 255)) hH
  have hpt : ∀ z, ‖256 * mollConv (eiφ n) g z ^ 255 * c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z)‖
      ≤ (256 * Cg ^ 255 * H) * (‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖
          + ‖mollConv (eiφ n) (fun y => Wf y * g y) z‖) := by
    intro z
    by_cases hz : z ∈ cthickening 1 𝒦
    · have hG0 := mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
      have hGC := mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
      have hX : |256 * mollConv (eiφ n) g z ^ 255 * c z| ≤ 256 * Cg ^ 255 * H := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 256), abs_pow,
          abs_of_nonneg hG0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hGC 255) (by norm_num))
          (hcb z hz) (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCg 255))
      have hsum := abs_add_le (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z)
        (mollConv (eiφ n) (fun y => Wf y * g y) z)
      rw [norm_mul, Real.norm_eq_abs (256 * mollConv (eiφ n) g z ^ 255 * c z),
        Real.norm_eq_abs (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z),
        Real.norm_eq_abs (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z),
        Real.norm_eq_abs (mollConv (eiφ n) (fun y => Wf y * g y) z)]
      exact mul_le_mul hX hsum (abs_nonneg _) hC0
    · have hG : mollConv (eiφ n) g z = 0 := ei_G_zero_off n hgs hz
      rw [hG]
      have hnn : 0 ≤ (256 * Cg ^ 255 * H) * (‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖
          + ‖mollConv (eiφ n) (fun y => Wf y * g y) z‖) :=
        mul_nonneg hC0 (add_nonneg (norm_nonneg _) (norm_nonneg _))
      simpa using hnn
  have hbd := (abs_integral_le_integral_abs).trans
    (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _)
      (((hLn).add hmI.norm).const_mul (256 * Cg ^ 255 * H))
      (ae_of_all _ fun z => hpt z))
  refine hbd.trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hLn hmI.norm]
  have h1 := integral_norm_commK_le (1 / ((n : ℝ) + 1)) (by positivity) T hL hTL hgm hgI
  have hδn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h2 := integral_norm_mollConv_le (φ := eiφ (k := k) n) (fun x => mollifier_nonneg _ hδn x)
    (ei_mollifier_integrable n) (mollifier_integral _ hδn) (fun y => Wf y * g y) hWgI
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC0

/-- Dominated convergence on an interval with a uniform bound and pointwise limits on `[s,t]`. -/
theorem ei_dct_interval {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s t Bd : ℝ} (hst : s ≤ t)
    (hmeas : ∀ n, Measurable (F n)) (hbd : ∀ n, ∀ u ∈ Icc s t, |F n u| ≤ Bd)
    (hlim : ∀ u ∈ Icc s t, Tendsto (fun n => F n u) atTop (𝓝 (f u))) :
    Tendsto (fun n => ∫ u in s..t, F n u) atTop (𝓝 (∫ u in s..t, f u)) := by
  have hsub : Set.uIoc s t ⊆ Icc s t := by
    rw [Set.uIoc_of_le hst]
    exact Ioc_subset_Icc_self
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Bd)
    (Filter.Eventually.of_forall fun n => (hmeas n).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun n => ae_of_all _ fun u hu => ?_)
    intervalIntegrable_const (ae_of_all _ fun u hu => hlim u (hsub hu))
  rw [Real.norm_eq_abs]
  exact hbd n u (hsub hu)

/-- Fixed-time limit of the `A`-term for a continuous weight. -/
theorem ei_pow_cont {k : ℕ} {g : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {Cg : ℝ} (hCg : 0 ≤ Cg) (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgC : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0) {c : (Fin k → Phase) → ℝ}
    (hc : Continuous c) :
    Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) g z ^ 256 * c z) atTop
      (𝓝 (∫ z, g z ^ 256 * c z)) := by
  have hK1 : IsCompact (cthickening 1 𝒦) := h𝒦.cthickening
  obtain ⟨H0, hH0⟩ := hK1.exists_bound_of_continuousOn hc.continuousOn
  have hcm : Measurable ((cthickening 1 𝒦).indicator c) :=
    hc.measurable.indicator hK1.isClosed.measurableSet
  have hcb : ∀ z, |(cthickening 1 𝒦).indicator c z| ≤ max H0 0 := fun z => by
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz, ← Real.norm_eq_abs]
      exact (hH0 z hz).trans (le_max_left _ _)
    · rw [indicator_of_notMem hz, abs_zero]
      exact le_max_right _ _
  have hcs : ∀ z, z ∉ cthickening 1 𝒦 → (cthickening 1 𝒦).indicator c z = 0 :=
    fun z hz => indicator_of_notMem hz _
  have hLim := ei_tendsto_pow_weight h𝒦 hCg (le_max_right _ _) hgm hg0 hgC hgs hcm hcb hK1 hcs
  have e1 : ∀ n : ℕ, (∫ z, mollConv (eiφ n) g z ^ 256 * c z)
      = ∫ z, mollConv (eiφ n) g z ^ 256 * (cthickening 1 𝒦).indicator c z := by
    intro n
    congr 1
    funext z
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, ei_G_zero_off n hgs hz]
      simp
  have e2 : (∫ z, g z ^ 256 * c z) = ∫ z, g z ^ 256 * (cthickening 1 𝒦).indicator c z := by
    congr 1
    funext z
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hgs z (fun h => hz (self_subset_cthickening 𝒦 h))]
      simp
  rw [e2]
  exact Tendsto.congr (fun n => (e1 n).symm) hLim

/-- Fixed-time limit of the commutator term for a continuous weight. -/
theorem ei_comm_cont {k : ℕ} {T : (Fin k → Phase) → (Fin k → Phase)}
    (hTc : Continuous T) {L : ℝ} (hL : 0 ≤ L) (hTL : ∀ y z, ‖T y - T z‖ ≤ L * ‖y - z‖)
    (hdiv : ∀ χ : (Fin k → Phase) → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ →
      ∫ y, fderiv ℝ χ y (T y) = 0)
    {g Wf : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    {Cg CW : ℝ} (hCg : 0 ≤ Cg) (hCW : 0 ≤ CW)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z)
    (hWb : ∀ z, Wf z ≤ CW) {c : (Fin k → Phase) → ℝ} (hc : Continuous c) :
    Tendsto (fun n : ℕ => ∫ z, 256 * mollConv (eiφ n) g z ^ 255 * c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z))
      atTop (𝓝 (∫ z, 256 * g z ^ 255 * c z * (Wf z * g z))) := by
  have hK1 : IsCompact (cthickening 1 𝒦) := h𝒦.cthickening
  obtain ⟨H0, hH0⟩ := hK1.exists_bound_of_continuousOn hc.continuousOn
  have hcm : Measurable ((cthickening 1 𝒦).indicator c) :=
    hc.measurable.indicator hK1.isClosed.measurableSet
  have hcb : ∀ z, |(cthickening 1 𝒦).indicator c z| ≤ max H0 0 := fun z => by
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz, ← Real.norm_eq_abs]
      exact (hH0 z hz).trans (le_max_left _ _)
    · rw [indicator_of_notMem hz, abs_zero]
      exact le_max_right _ _
  have hcs : ∀ z, z ∉ cthickening 1 𝒦 → (cthickening 1 𝒦).indicator c z = 0 :=
    fun z hz => indicator_of_notMem hz _
  have hLim := ei_tendsto_comm_term hTc hL hTL hdiv h𝒦 hK1 hCg hCW (le_max_right _ _) hgm hg0
    hgC hgs hWm hW0 hWb hcm hcb hcs
  have e1 : ∀ n : ℕ, (∫ z, 256 * mollConv (eiφ n) g z ^ 255 * c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z))
      = ∫ z, 256 * mollConv (eiφ n) g z ^ 255 * (cthickening 1 𝒦).indicator c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z) := by
    intro n
    congr 1
    funext z
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, ei_G_zero_off n hgs hz]
      simp
  have e2 : (∫ z, 256 * g z ^ 255 * c z * (Wf z * g z))
      = ∫ z, 256 * g z ^ 255 * (cthickening 1 𝒦).indicator c z * (Wf z * g z) := by
    congr 1
    funext z
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hgs z (fun h => hz (self_subset_cthickening 𝒦 h))]
      simp
  rw [e2]
  exact Tendsto.congr (fun n => (e1 n).symm) hLim

/-- Integrability of a function vanishing off a compact set and bounded on it. -/
theorem ei_int_of_bound {k : ℕ} {f : (Fin k → Phase) → ℝ} (hfm : Measurable f)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) {C : ℝ} (hfb : ∀ z ∈ 𝒦, |f z| ≤ C)
    (hfs : ∀ z, z ∉ 𝒦 → f z = 0) : Integrable f := by
  refine integrable_of_bdd_compact hfm (C := max C 0) (fun y => ?_) h𝒦 hfs
  by_cases hy : y ∈ 𝒦
  · exact (hfb y hy).trans (le_max_left _ _)
  · rw [hfs y hy, abs_zero]
    exact le_max_right _ _

/-- The `n`-th regularised right-hand side of `energy_moll` at time `u` (`δ = 1/(n+1)`). -/
noncomputable def eiF {k : ℕ} (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (w : ℝ → (Fin k → Phase) → ℝ) (Wf : (Fin k → Phase) → ℝ) (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (g : ℝ → (Fin k → Phase) → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (∫ z, mollConv (eiφ n) (g u) z ^ (256 : ℕ) * w u z * eiBracket σ b w (u, z))
    + (256 * 255 / (2 * σ) + 256 / 2) * ∑ i : Fin k,
        (∫ z, mollConv (eiφ n) (g u) z ^ (254 : ℕ) * ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z)
    - ∫ z, 256 * mollConv (eiφ n) (g u) z ^ (255 : ℕ) * w u z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (g u) z
          + mollConv (eiφ n) (fun y => Wf y * g u y) z)

/-- The limit integrand of `energy_inequality` at time `u`. -/
noncomputable def eiT {k : ℕ} (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (w : ℝ → (Fin k → Phase) → ℝ) (Wf : (Fin k → Phase) → ℝ) (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (g : ℝ → (Fin k → Phase) → ℝ) (u : ℝ) : ℝ :=
  (∫ z, g u z ^ (256 : ℕ) * w u z * (eiBracket σ b w (u, z) - 256 * Wf z))
    + (256 * 255 / (2 * σ) + 256 / 2) * ∑ i : Fin k, ∫ z, g u z ^ (254 : ℕ) * ‖J u i z‖ ^ 2 * w u z

/-- **`L^p(w)` energy inequality for measure-valued weak subsolutions** (paper `eq:test` with its integrated-form justification, L470-497).
Data: `b` globally Lipschitz drift of the first `k` particles (the internal force with the regularised kernel, `b_i` depends only on positions),
`W ≥ 0` bounded measurable, `J_i` flux densities, `g_t ≥ 0` bounded, compactly supported densities (`μ_t = g_t dz`), a weight `w > 0`
of class `C²`. Hypothesis (HI): for every `ψ ∈ C_c^∞`, `ψ ≥ 0` and `s ≤ t` in `[0,T]`
`∫ψ g_t ≤ ∫ψ g_s + ∫_s^t (∫ (𝒢ψ - Wψ) g_u dz + ∑_i ∫ ⟨J_i(u,z), ∇_{v_i}ψ⟩ dz) du`. Conclusion: with `Y(t) = ∫ g_t^p w_t`,
`Y(t) - Y(s) ≤ ∫_s^t [∫ g^p w ((∂_u w + b·∇_z w + σΔ_v w)/w + (p/2)|∇_v log w|² - pW) + C_{p,σ} ∑_i ∫ g^{p-2}|J_i|² w] du`,
`C_{p,σ} = p(p-1)/(2σ) + p/2`, `p = 256`, `|∇_v log w|² = ∑_i|∇_{v_i} log w|²`. -/
theorem energy_inequality {k : ℕ} (σ : ℝ) (hσ : 0 < σ) (b : (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0}
    (hb : LipschitzWith Lb b) (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z')
    (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z) {CW : ℝ} (hWb : ∀ z, Wf z ≤ CW)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos) (hJ : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2)
    (g : ℝ → (Fin k → Phase) → ℝ) (hg : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2)
    (hg0 : ∀ t z, 0 ≤ g t z) {T : ℝ} (hT : 0 ≤ T) {Cg : ℝ} (𝒦 : Set (Fin k → Phase)) (h𝒦 : IsCompact 𝒦)
    (hgb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, g t z ≤ Cg) (hgs : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, z ∉ 𝒦 → g t z = 0)
    (w : ℝ → (Fin k → Phase) → ℝ) (hw : ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) => w q.1 q.2) (hw0 : ∀ t z, 0 < w t z)
    (hJp : ∀ i, ∃ CJ : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∫⁻ z, (‖J t i z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ)
    (HI : ∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ∫ z, ψ z * g t z ≤ (∫ z, ψ z * g s z)
          + ∫ u in s..t, ((∫ z, (genK σ ψ z (b z) - Wf z * ψ z) * g u z)
            + ∑ i : Fin k, ∫ z, inner ℝ (J u i z)
                (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2))) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∫ z, g t z ^ (256 : ℕ) * w t z ≤ (∫ z, g s z ^ (256 : ℕ) * w s z)
        + ∫ u in s..t, ((∫ z, g u z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
              - 256 * Wf z))
          + (256 * 255 / (2 * σ) + 256 / 2) * ∑ i : Fin k,
              ∫ z, g u z ^ (254 : ℕ) * ‖J u i z‖ ^ 2 * w u z) := by
  classical
  intro s t hs hst htT
  obtain ⟨CJ, hCJ⟩ : ∃ CJ : Fin k → ℝ, ∀ i, ∀ u ∈ Icc (0 : ℝ) T,
      ∫⁻ z, (‖J u i z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal (CJ i) :=
    ⟨fun i => (hJp i).choose, fun i => (hJp i).choose_spec⟩
  have hCJ' : ∀ i u, u ∈ Icc s t → ∫⁻ z, (‖J u i z‖₊ : ℝ≥0∞) ^ (256 : ℝ)
      ≤ ENNReal.ofReal (max (CJ i) 0) := fun i u hu =>
    (hCJ i u (⟨hs.trans hu.1, hu.2.trans htT⟩)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  have huI : ∀ u ∈ Icc s t, u ∈ Icc (0 : ℝ) T := fun u hu => ⟨hs.trans hu.1, hu.2.trans htT⟩
  have hCg0 : 0 ≤ Cg := (hg0 s 0).trans (hgb s hsT 0)
  have hCW0 : 0 ≤ CW := (hW0 0).trans (hWb 0)
  have hgm : ∀ u, Measurable (g u) := fun u => hg.comp (measurable_const.prodMk measurable_id)
  have hgC' : ∀ u ∈ Icc s t, ∀ z, g u z ≤ Cg := fun u hu z => hgb u (huI u hu) z
  have hgs' : ∀ u ∈ Icc s t, ∀ z, z ∉ 𝒦 → g u z = 0 := fun u hu => hgs u (huI u hu)
  have hK1 : IsCompact (cthickening 1 𝒦) := h𝒦.cthickening
  have hsub : 𝒦 ⊆ cthickening 1 𝒦 := self_subset_cthickening 𝒦
  have hwc : Continuous (fun q : ℝ × (Fin k → Phase) => w q.1 q.2) := hw.continuous
  have hwu : ∀ u, Continuous (w u) := fun u =>
    (hwc.comp (continuous_const.prodMk continuous_id) : Continuous fun z => w u z)
  have hBc : Continuous (eiBracket σ b w) := ei_bracket_continuous σ b hb w hw hw0
  have hBu : ∀ u, Continuous (fun z => eiBracket σ b w (u, z)) := fun u =>
    (hBc.comp (continuous_const.prodMk continuous_id) : Continuous fun z => eiBracket σ b w (u, z))
  have hTc : Continuous (Tfield b) := continuous_Tfield hb
  have hL0 : (0 : ℝ) ≤ 1 + (Lb : ℝ) := by positivity
  have hTL : ∀ y z, ‖Tfield b y - Tfield b z‖ ≤ (1 + (Lb : ℝ)) * ‖y - z‖ :=
    fun y z => Tfield_lipschitz b hb y z
  have hdiv := Tfield_hdiv b hb hbx
  have hwpos : ∀ u z, 0 < w u z := hw0
  have hJu : ∀ i u, Measurable (J u i) := fun i u =>
    (hJ i).comp (measurable_const.prodMk measurable_id)
  obtain ⟨MA, hMA0, hMA⟩ := bound_on_box (Φ := fun q : ℝ × (Fin k → Phase) =>
    w q.1 q.2 * eiBracket σ b w q) (hwc.mul hBc) s t (cthickening 1 𝒦) hK1
  obtain ⟨MW, hMW0, hMW⟩ := bound_on_box (Φ := fun q : ℝ × (Fin k → Phase) => w q.1 q.2)
    hwc s t (cthickening 1 𝒦) hK1
  -- Uniform bounds for the three pieces of the right-hand side.
  obtain ⟨PA, hPA⟩ : ∃ P : ℝ, P = Cg ^ 256 * MA * (volume (cthickening 1 𝒦)).toReal := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ P : ℝ, P = ∑ i : Fin k,
      Cg ^ 254 * MW * ((volume (cthickening 2 𝒦)).toReal + max (CJ i) 0) := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ P : ℝ, P = 256 * Cg ^ 255 * MW *
      ((1 + (Lb : ℝ)) * (∫ u : Fin k → Phase, ‖u‖ *
        ‖fderiv ℝ (mollifier (E := Fin k → Phase) 1 one_pos) u‖) * (Cg * (volume 𝒦).toReal)
        + CW * Cg * (volume 𝒦).toReal) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ c : ℝ, c = 256 * 255 / (2 * σ) + 256 / 2 := ⟨_, rfl⟩
  have hcc0 : 0 ≤ cc := by
    rw [hcc]
    exact add_nonneg (div_nonneg (by norm_num) (by linarith)) (by norm_num)
  have hPB0 : 0 ≤ PB := by
    rw [hPB]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (pow_nonneg hCg0 _) hMW0)
      (add_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
  have hA_bd : ∀ n : ℕ, ∀ u ∈ Icc s t,
      |∫ z, mollConv (eiφ n) (g u) z ^ 256 * w u z * eiBracket σ b w (u, z)| ≤ PA := by
    intro n u hu
    have e : (∫ z, mollConv (eiφ n) (g u) z ^ 256 * w u z * eiBracket σ b w (u, z))
        = ∫ z, mollConv (eiφ n) (g u) z ^ 256 * (w u z * eiBracket σ b w (u, z)) := by
      simp only [mul_assoc]
    rw [e, hPA]
    exact ei_A_bound h𝒦 hCg0 hMA0 (hgm u) (hg0 u) (hgC' u hu) (hgs' u hu)
      (fun z hz => hMA u hu z hz) n
  have hB_bd : ∀ i : Fin k, ∀ n : ℕ, ∀ u ∈ Icc s t,
      0 ≤ (∫ z, mollConv (eiφ n) (g u) z ^ 254 * ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z) ∧
      (∫ z, mollConv (eiφ n) (g u) z ^ 254 * ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z)
        ≤ Cg ^ 254 * MW * ((volume (cthickening 2 𝒦)).toReal + max (CJ i) 0) := by
    intro i n u hu
    constructor
    · exact integral_nonneg fun z => mul_nonneg (mul_nonneg
        (pow_nonneg (mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) (hg0 u) z) 254)
        (sq_nonneg _)) (hwpos u z).le
    · exact ei_sq_bound h𝒦 hCg0 hMW0 (le_max_right (CJ i) 0) (hgm u) (hg0 u) (hgC' u hu)
        (hgs' u hu) (hwu u).measurable (fun z => (hwpos u z).le) (fun z hz => hMW u hu z hz)
        (hJu i u) (hCJ' i u hu) n
  have hS1 : ∀ n : ℕ, ∀ u ∈ Icc s t, ∑ i : Fin k,
      (∫ z, mollConv (eiφ n) (g u) z ^ 254 * ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z) ≤ PB := by
    intro n u hu
    rw [hPB]
    exact Finset.sum_le_sum fun i _ => (hB_bd i n u hu).2
  have hS0 : ∀ n : ℕ, ∀ u ∈ Icc s t, 0 ≤ ∑ i : Fin k,
      (∫ z, mollConv (eiφ n) (g u) z ^ 254 * ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z) :=
    fun n u hu => Finset.sum_nonneg fun i _ => (hB_bd i n u hu).1
  have hC_bd : ∀ n : ℕ, ∀ u ∈ Icc s t,
      |∫ z, 256 * mollConv (eiφ n) (g u) z ^ 255 * w u z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (g u) z
          + mollConv (eiφ n) (fun y => Wf y * g u y) z)| ≤ PC := by
    intro n u hu
    have hI0 : 0 ≤ ∫ u : Fin k → Phase, ‖u‖ *
        ‖fderiv ℝ (mollifier (E := Fin k → Phase) 1 one_pos) u‖ :=
      integral_nonneg fun u => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hgn : ∫ z, ‖g u z‖ ≤ Cg * (volume 𝒦).toReal :=
      integral_le_of_support_le h𝒦 (fun z => norm_nonneg _)
        (fun z _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 u z)]; exact hgC' u hu z)
        (fun z hz => by rw [hgs' u hu z hz, norm_zero])
    have hWgn : ∫ z, ‖Wf z * g u z‖ ≤ CW * Cg * (volume 𝒦).toReal :=
      integral_le_of_support_le h𝒦 (fun z => norm_nonneg _)
        (fun z _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 z) (hg0 u z))]
          exact mul_le_mul (hWb z) (hgC' u hu z) (hg0 u z) hCW0)
        (fun z hz => by rw [hgs' u hu z hz, mul_zero, norm_zero])
    rw [hPC]
    refine (ei_comm_bound hTc hL0 hTL h𝒦 hCg0 hCW0 hMW0 (hgm u) (hg0 u) (hgC' u hu)
      (hgs' u hu) hWm hW0 hWb (c := w u) (fun z hz => hMW u hu z hz) n).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCg0 255)) hMW0)
    exact add_le_add (mul_le_mul_of_nonneg_left hgn (mul_nonneg hL0 hI0)) hWgn
  -- Uniform bound on the regularised integrand.
  have hbd : ∀ n : ℕ, ∀ u ∈ Icc s t, |eiF σ b w Wf J g n u| ≤ PA + cc * PB + PC := by
    intro n u hu
    have hA := abs_le.mp (hA_bd n u hu)
    have hC := abs_le.mp (hC_bd n u hu)
    have hcS1 := mul_le_mul_of_nonneg_left (hS1 n u hu) hcc0
    have hcS0 := mul_nonneg hcc0 (hS0 n u hu)
    have hcP := mul_nonneg hcc0 hPB0
    unfold eiF
    rw [← hcc, abs_le]
    constructor <;> linarith [hA.1, hA.2, hC.1, hC.2]
  -- Measurability in `u` for each `n`.
  have hmeas : ∀ n : ℕ, Measurable (eiF σ b w Wf J g n) := by
    intro n
    have hGJ : Measurable (fun p : ℝ × (Fin k → Phase) => mollConv (eiφ n) (g p.1) p.2) :=
      measurable_mollConv_joint (1 / ((n : ℝ) + 1)) (by positivity) hg
    have hwJ : Measurable (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) := hwc.measurable
    have hBJ : Measurable (fun p : ℝ × (Fin k → Phase) => eiBracket σ b w (p.1, p.2)) :=
      hBc.measurable
    have hAm : Measurable (fun u : ℝ => ∫ z, mollConv (eiφ n) (g u) z ^ 256 * w u z *
        eiBracket σ b w (u, z)) :=
      measurable_integral_param (((hGJ.pow_const 256).mul hwJ).mul hBJ)
    have hBi : ∀ i : Fin k, Measurable (fun u : ℝ => ∫ z, mollConv (eiφ n) (g u) z ^ 254 *
        ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z) := by
      intro i
      have hJi : Measurable (fun p : ℝ × (Fin k → Phase) => mollConv (eiφ n) (J p.1 i) p.2) :=
        measurable_mollConv_joint (1 / ((n : ℝ) + 1)) (by positivity) (hJ i)
      exact measurable_integral_param (((hGJ.pow_const 254).mul ((hJi.norm).pow_const 2)).mul hwJ)
    have hWgJ : Measurable (fun q : ℝ × (Fin k → Phase) => Wf q.2 * g q.1 q.2) :=
      (hWm.comp measurable_snd).mul hg
    have hCm : Measurable (fun p : ℝ × (Fin k → Phase) => 256 * mollConv (eiφ n) (g p.1) p.2 ^ 255
        * w p.1 p.2 * (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (fun y => g p.1 y) p.2
          + mollConv (eiφ n) (fun y => Wf y * g p.1 y) p.2)) :=
      ((measurable_const.mul (hGJ.pow_const 255)).mul hwJ).mul
        ((measurable_commK_joint (1 / ((n : ℝ) + 1)) (by positivity) hTc hg).add
          (measurable_mollConv_joint (1 / ((n : ℝ) + 1)) (by positivity) hWgJ))
    have hCmeas : Measurable (fun u : ℝ => ∫ z, 256 * mollConv (eiφ n) (g u) z ^ 255 * w u z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (g u) z
          + mollConv (eiφ n) (fun y => Wf y * g u y) z)) :=
      measurable_integral_param hCm
    exact (hAm.add (measurable_const.mul (Finset.measurable_sum _ fun i _ => hBi i))).sub hCmeas
  -- Pointwise limit in `n` at each fixed `u`.
  have hlim : ∀ u ∈ Icc s t, Tendsto (fun n : ℕ => eiF σ b w Wf J g n u) atTop
      (𝓝 (eiT σ b w Wf J g u)) := by
    intro u hu
    have hgmu := hgm u
    have hgCu := hgC' u hu
    have hgsu := hgs' u hu
    have hg0u := hg0 u
    have hA : Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) (g u) z ^ 256 * w u z *
        eiBracket σ b w (u, z)) atTop
        (𝓝 (∫ z, g u z ^ 256 * (w u z * eiBracket σ b w (u, z)))) :=
      Tendsto.congr (fun n => by simp only [mul_assoc])
        (ei_pow_cont h𝒦 hCg0 hgmu hg0u hgCu hgsu ((hwu u).mul (hBu u)))
    have hB : ∀ i : Fin k, Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) (g u) z ^ 254 *
        ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z) atTop
        (𝓝 (∫ z, g u z ^ 254 * ‖J u i z‖ ^ 2 * w u z)) := fun i =>
      ei_tendsto_sq_term h𝒦 hCg0 hMW0 (le_max_right (CJ i) 0) hgmu hg0u hgCu hgsu
        (hwu u).measurable (hwpos u) (fun z hz => hMW u hu z hz) (hJu i u) (hCJ' i u hu)
    have hS : Tendsto (fun n : ℕ => ∑ i : Fin k, ∫ z, mollConv (eiφ n) (g u) z ^ 254 *
        ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z) atTop
        (𝓝 (∑ i : Fin k, ∫ z, g u z ^ 254 * ‖J u i z‖ ^ 2 * w u z)) :=
      tendsto_finsetSum _ fun i _ => hB i
    have hC : Tendsto (fun n : ℕ => ∫ z, 256 * mollConv (eiφ n) (g u) z ^ 255 * w u z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (g u) z
          + mollConv (eiφ n) (fun y => Wf y * g u y) z)) atTop
        (𝓝 (∫ z, 256 * g u z ^ 255 * w u z * (Wf z * g u z))) :=
      ei_comm_cont hTc hL0 hTL hdiv h𝒦 hCg0 hCW0 hgmu hg0u hgCu hgsu hWm hW0 hWb (hwu u)
    have hint1 : Integrable (fun z => g u z ^ 256 * (w u z * eiBracket σ b w (u, z))) := by
      refine ei_int_of_bound ((hgmu.pow_const 256).mul ((hwu u).measurable.mul (hBu u).measurable))
        h𝒦 (C := Cg ^ 256 * MA) (fun z hz => ?_) (fun z hz => by simp [hgsu z hz])
      rw [abs_mul, abs_of_nonneg (pow_nonneg (hg0u z) 256)]
      exact mul_le_mul (pow_le_pow_left₀ (hg0u z) (hgCu z) 256) (hMA u hu z (hsub hz))
        (abs_nonneg _) (pow_nonneg hCg0 256)
    have hint2 : Integrable (fun z => 256 * g u z ^ 255 * w u z * (Wf z * g u z)) := by
      refine ei_int_of_bound (((measurable_const.mul (hgmu.pow_const 255)).mul (hwu u).measurable).mul
        (hWm.mul hgmu)) h𝒦 (C := 256 * Cg ^ 255 * MW * (CW * Cg)) (fun z hz => ?_)
        (fun z hz => by simp [hgsu z hz])
      have hnn : 0 ≤ 256 * g u z ^ 255 * w u z * (Wf z * g u z) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hg0u z) 255))
          (hwpos u z).le) (mul_nonneg (hW0 z) (hg0u z))
      rw [abs_of_nonneg hnn]
      have h1 : 256 * g u z ^ 255 ≤ 256 * Cg ^ 255 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg0u z) (hgCu z) 255) (by norm_num)
      have h2 : w u z ≤ MW := le_trans (le_abs_self _) (hMW u hu z (hsub hz))
      have h3 : Wf z * g u z ≤ CW * Cg := mul_le_mul (hWb z) (hgCu z) (hg0u z) hCW0
      exact mul_le_mul (mul_le_mul h1 h2 (hwpos u z).le
        (mul_nonneg (by norm_num) (pow_nonneg hCg0 255))) h3 (mul_nonneg (hW0 z) (hg0u z))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCg0 255)) hMW0)
    have hsplit : (∫ z, g u z ^ 256 * w u z * (eiBracket σ b w (u, z) - 256 * Wf z))
        = (∫ z, g u z ^ 256 * (w u z * eiBracket σ b w (u, z)))
          - ∫ z, 256 * g u z ^ 255 * w u z * (Wf z * g u z) := by
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (ae_of_all _ fun z => by beta_reduce; ring)
    have heT : eiT σ b w Wf J g u
        = (∫ z, g u z ^ 256 * (w u z * eiBracket σ b w (u, z)))
          + (256 * 255 / (2 * σ) + 256 / 2) * (∑ i : Fin k,
              ∫ z, g u z ^ 254 * ‖J u i z‖ ^ 2 * w u z)
          - ∫ z, 256 * g u z ^ 255 * w u z * (Wf z * g u z) := by
      unfold eiT
      rw [hsplit]
      ring
    rw [heT]
    exact (hA.add ((hS.const_mul (256 * 255 / (2 * σ) + 256 / 2)))).sub hC
  -- Dominated convergence on `[s,t]`.
  have hI := ei_dct_interval hst hmeas hbd hlim
  -- Fixed-time limits at `s` and `t`.
  have hLt : Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) (g t) z ^ 256 * w t z) atTop
      (𝓝 (∫ z, g t z ^ 256 * w t z)) :=
    ei_pow_cont h𝒦 hCg0 (hgm t) (hg0 t) (hgC' t ⟨hst, le_rfl⟩) (hgs' t ⟨hst, le_rfl⟩) (hwu t)
  have hLs : Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) (g s) z ^ 256 * w s z) atTop
      (𝓝 (∫ z, g s z ^ 256 * w s z)) :=
    ei_pow_cont h𝒦 hCg0 (hgm s) (hg0 s) (hgC' s ⟨le_rfl, hst⟩) (hgs' s ⟨le_rfl, hst⟩) (hwu s)
  have hn : ∀ n : ℕ, (∫ z, mollConv (eiφ n) (g t) z ^ 256 * w t z)
      ≤ (∫ z, mollConv (eiφ n) (g s) z ^ 256 * w s z)
        + ∫ u in s..t, eiF σ b w Wf J g n u := fun n =>
    energy_moll σ hσ b hb hbx Wf hWm hW0 hWb J hJ g hg hg0 hT 𝒦 h𝒦 hgb hgs w hw hw0 hJp HI
      (1 / ((n : ℝ) + 1)) (by positivity) s t hs hst htT
  have hR := hLs.add hI
  show ∫ z, g t z ^ 256 * w t z ≤ (∫ z, g s z ^ 256 * w s z) + ∫ u in s..t, eiT σ b w Wf J g u
  exact le_of_tendsto_of_tendsto' hLt hR hn

end VPFPChaos.Hierarchy
