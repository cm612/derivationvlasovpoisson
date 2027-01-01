module

public import VPFPChaos.Tracking.M7.Chebyshev
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic

/-!
# Block L (m7): Chebyshev tail for the truncated centred kernel sum

This file proves `trkM7_sum_tail`: under `μ^{⊗ι}` the probability that
`‖∑ k, g (ω k)‖ ≥ S` is bounded by an explicit rational expression.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- **Chebyshev tail of the truncated centred kernel sum.** On `μ^{⊗ι}` the probability
that `‖∑ k, g (ω k)‖ ≥ S` is bounded by an explicit rational expression in the moments. -/
theorem trkM7_sum_tail {ι : Type*} [Fintype ι]
    {μ : Measure Pos} [IsProbabilityMeasure μ]
    {B : Set Pos} (hB : MeasurableSet B)
    {x E : Pos} {p C_E A₁ A₂ Kb S : ℝ}
    (hp0 : 0 ≤ p) (hp_eq : μ B = ENNReal.ofReal p)
    (hCE : 0 ≤ C_E) (hE : ‖E‖ ≤ C_E)
    (_hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (_hKb : 0 ≤ Kb) (hgbdd : ∀ y : Pos, ‖trkM7_g B x E y‖ ≤ Kb)
    (hEeq : E = ∫ y : Pos, kC (x - y) ∂μ)
    (hEint : Integrable (fun y : Pos => kC (x - y)) μ)
    (hBall : ‖∫ y in B, kC (x - y) ∂μ‖ ≤ A₁)
    (hOut : ∫⁻ y in Bᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂μ ≤ ENNReal.ofReal A₂)
    (_hS : 0 < S)
    (hgap : 0 < S / 3 - (Fintype.card ι : ℝ) * (p * C_E + A₁)) :
    (Measure.pi fun _ : ι => μ)
        {ω | S ≤ ‖∑ k : ι, trkM7_g B x E (ω k)‖}
      ≤ ENNReal.ofReal
          (3 * (((Fintype.card ι : ℝ) * (2 * A₂ + 2 * C_E ^ 2)) /
            (S / 3 - (Fintype.card ι : ℝ) * (p * C_E + A₁)) ^ 2)) := by
  classical
  set ν : Measure (ι → Pos) := Measure.pi fun _ : ι => μ with hν
  set c : ℝ := (Fintype.card ι : ℝ) with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set g : Pos → Pos := trkM7_g B x E with hgdef
  set ga : Fin 3 → Pos → ℝ := fun a y => (g y) a with hgadef
  set T : Fin 3 → (ι → Pos) → ℝ := fun a ω => ∑ k : ι, ga a (ω k) with hTdef
  set mean : Fin 3 → ℝ := fun a => ∫ ω, T a ω ∂ν with hmeandef
  set thr : ℝ := S / 3 - c * (p * C_E + A₁) with hthrdef
  have hgap' : 0 < thr := by rw [hthrdef, hc]; exact hgap
  -- boundedness and measurability of the coordinates
  have hga_meas : ∀ a : Fin 3, Measurable (ga a) := by
    intro a
    have hg_meas : Measurable g := trkM7_g_measurable hB x E
    have hcoord : Measurable (fun z : Pos => z a) := by fun_prop
    exact hcoord.comp hg_meas
  have hga_bound : ∀ (a : Fin 3) (y : Pos), |ga a y| ≤ Kb := by
    intro a y
    exact (trkM7_abs_coord_le_norm (g y) a).trans (hgbdd y)
  have hga_mem : ∀ a : Fin 3, MemLp (ga a) 2 μ := by
    intro a
    refine MemLp.of_bound (hga_meas a).aestronglyMeasurable Kb ?_
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact hga_bound a y
  have hga_int : ∀ a : Fin 3, Integrable (ga a) μ := by
    intro a
    exact (hga_mem a).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  -- second moment of the truncated function
  have hg_l2 : ∫ y, ‖g y‖ ^ 2 ∂μ ≤ 2 * A₂ + 2 * C_E ^ 2 :=
    trkM7_g_l2_bound hB hA₂ hCE hE hOut
  have hg2_meas : AEStronglyMeasurable (fun y : Pos => ‖g y‖ ^ 2) μ := by
    have hg_meas : Measurable g := trkM7_g_measurable hB x E
    exact (((continuous_norm.pow 2).measurable).comp hg_meas).aestronglyMeasurable
  have hg2_mem : MemLp (fun y : Pos => ‖g y‖ ^ 2) 2 μ := by
    refine MemLp.of_bound hg2_meas (Kb ^ 2) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgbdd y) 2
  have hg2_int : Integrable (fun y : Pos => ‖g y‖ ^ 2) μ :=
    hg2_mem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hga_l2 : ∀ a : Fin 3, ∫ y, (ga a y) ^ 2 ∂μ ≤ 2 * A₂ + 2 * C_E ^ 2 := by
    intro a
    have hsq_meas : Measurable (fun y : Pos => (ga a y) ^ 2) :=
      ((by fun_prop : Measurable fun t : ℝ => t ^ 2).comp (hga_meas a))
    have hga2_meas : AEStronglyMeasurable (fun y : Pos => (ga a y) ^ 2) μ :=
      hsq_meas.aestronglyMeasurable
    have hstep : ∫ y, (ga a y) ^ 2 ∂μ ≤ ∫ y, ‖g y‖ ^ 2 ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _)
        hg2_int (Filter.Eventually.of_forall fun y => ?_)
      have h1 := trkM7_abs_coord_le_norm (g y) a
      calc (ga a y) ^ 2 = |ga a y| ^ 2 := (sq_abs _).symm
        _ ≤ ‖g y‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact hstep.trans hg_l2
  -- variance bound for the centred coordinate sums
  have hvar : ∀ a : Fin 3, variance (T a) ν ≤ c * (2 * A₂ + 2 * C_E ^ 2) := by
    intro a
    have hvsum := variance_sum_pi (μ := fun _ : ι => μ)
      (X := fun _ : ι => ga a) (h := fun _ => hga_mem a)
    have hTeq : (∑ i : ι, fun ω : ι → Pos => (fun _ : ι => ga a) i (ω i)) = T a := by
      funext ω
      simp [T]
    rw [hTeq] at hvsum
    rw [hvsum]
    have hsumconst : ∑ _i : ι, variance (ga a) μ = c * variance (ga a) μ := by
      rw [Finset.sum_const, Finset.card_univ]
      simp [c, nsmul_eq_mul]
    rw [hsumconst]
    have hvar_le : variance (ga a) μ ≤ ∫ y, (ga a y) ^ 2 ∂μ :=
      variance_le_expectation_sq (hga_meas a).aestronglyMeasurable
    calc c * variance (ga a) μ ≤ c * ∫ y, (ga a y) ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left hvar_le hc0
      _ ≤ c * (2 * A₂ + 2 * C_E ^ 2) :=
          mul_le_mul_of_nonneg_left (hga_l2 a) hc0
  -- mean bound
  have hgint : Integrable g μ := by
    have hg_meas : Measurable g := trkM7_g_measurable hB x E
    have hgm : MemLp g 2 μ := by
      refine MemLp.of_bound hg_meas.aestronglyMeasurable Kb ?_
      filter_upwards with y
      exact hgbdd y
    exact hgm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmean_bound : ∀ a : Fin 3, |mean a| ≤ c * (p * C_E + A₁) := by
    intro a
    have hsum_eval : ∀ k : ι, ∫ ω : ι → Pos, ga a (ω k) ∂ν = ∫ y, ga a y ∂μ :=
      fun k => trkM7_integral_eval_pi (hga_meas a).aestronglyMeasurable k
    have hTint : Integrable (T a) ν := by
      have hT_meas : Measurable (T a) := by
        rw [hTdef]
        exact Finset.measurable_sum _ fun k _ =>
          (hga_meas a).comp (measurable_pi_apply (X := fun _ : ι => Pos) k)
      have hTbdd : MemLp (T a) 2 ν := by
        refine MemLp.of_bound hT_meas.aestronglyMeasurable (c * Kb) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        calc |T a ω| = |∑ k : ι, ga a (ω k)| := rfl
          _ ≤ ∑ k : ι, |ga a (ω k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : ι, Kb := Finset.sum_le_sum fun k _ => hga_bound a (ω k)
          _ = c * Kb := by
              rw [Finset.sum_const, Finset.card_univ]
              simp [c, nsmul_eq_mul]
      exact hTbdd.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hsum_int : ∫ ω, T a ω ∂ν = ∑ k : ι, ∫ y, ga a y ∂μ := by
      have h1 : ∫ ω, T a ω ∂ν = ∑ k : ι, ∫ ω, ga a (ω k) ∂ν := by
        rw [hTdef]
        have hint : ∀ k ∈ (Finset.univ : Finset ι),
            Integrable (fun ω : ι → Pos => ga a (ω k)) ν := by
          intro k _
          have hkm : MemLp (fun ω : ι → Pos => ga a (ω k)) 2 ν := by
            refine MemLp.of_bound ?_ Kb ?_
            · exact ((hga_meas a).comp (measurable_pi_apply (X := fun _ : ι => Pos) k)).aestronglyMeasurable
            · filter_upwards with ω
              rw [Real.norm_eq_abs]
              exact hga_bound a (ω k)
          exact hkm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        exact integral_finsetSum _ fun k hk => hint k hk
      rw [h1]
      simp_rw [hsum_eval]
    have hproj_int : ∫ y, ga a y ∂μ = (EuclideanSpace.proj a) (∫ y, g y ∂μ) := by
      have h := (EuclideanSpace.proj a).integral_comp_comm hgint
      simpa [ga, g] using h
    have hnorm_proj : |∫ y, ga a y ∂μ| ≤ ‖∫ y, g y ∂μ‖ := by
      rw [hproj_int]
      have h := trkM7_abs_coord_le_norm (∫ y, g y ∂μ) a
      simpa using h
    have hg_mean : ‖∫ y, g y ∂μ‖ ≤ p * C_E + A₁ :=
      trkM7_g_mean_bound hB hp0 hp_eq hCE hE hEeq hEint hBall
    have hmean_eq : mean a = c * ∫ y, ga a y ∂μ := by
      change (∫ ω, T a ω ∂ν) = c * ∫ y, ga a y ∂μ
      rw [hsum_int, Finset.sum_const, Finset.card_univ]
      simp [c, nsmul_eq_mul]
    calc |mean a| = c * |∫ y, ga a y ∂μ| := by
          rw [hmean_eq, abs_mul, abs_of_nonneg hc0]
      _ ≤ c * ‖∫ y, g y ∂μ‖ := mul_le_mul_of_nonneg_left hnorm_proj hc0
      _ ≤ c * (p * C_E + A₁) := mul_le_mul_of_nonneg_left hg_mean hc0
  -- MemLp of T a for Chebyshev
  have hT_mem : ∀ a : Fin 3, MemLp (T a) 2 ν := by
    intro a
    have hT_meas : Measurable (T a) := by
      rw [hTdef]
      exact Finset.measurable_sum _ fun k _ =>
        (hga_meas a).comp (measurable_pi_apply (X := fun _ : ι => Pos) k)
    refine MemLp.of_bound hT_meas.aestronglyMeasurable (c * Kb) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    calc |T a ω| = |∑ k : ι, ga a (ω k)| := rfl
      _ ≤ ∑ k : ι, |ga a (ω k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : ι, Kb := Finset.sum_le_sum fun k _ => hga_bound a (ω k)
      _ = c * Kb := by
          rw [Finset.sum_const, Finset.card_univ]
          simp [c, nsmul_eq_mul]
  -- Chebyshev in each coordinate
  have hcheb : ∀ a : Fin 3,
      ν {ω | thr ≤ abs (T a ω - mean a)}
        ≤ ENNReal.ofReal (c * (2 * A₂ + 2 * C_E ^ 2) / thr ^ 2) := by
    intro a
    have h := meas_ge_le_variance_div_sq (μ := ν) (X := T a) (hT_mem a) hgap'
    have hmean : ∫ ω, T a ω ∂ν = mean a := rfl
    rw [hmean] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hvar a) (sq_nonneg _)))
  -- inclusion of the large-deviation event in the union of coordinate events
  have hunion : ν {ω | S ≤ ‖∑ k : ι, g (ω k)‖}
      ≤ ν (⋃ a : Fin 3, {ω | thr ≤ abs (T a ω - mean a)}) := by
    apply measure_mono
    intro ω hω
    by_contra hmem
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_le] at hmem
    have hcoord_bound : ∀ a : Fin 3, |(∑ k : ι, g (ω k)) a| < S / 3 := by
      intro a
      have h1 : (∑ k : ι, g (ω k)) a = T a ω := by
        simp [T, ga, g, Finset.sum_apply]
      rw [h1]
      have h2 : |T a ω| ≤ |T a ω - mean a| + |mean a| := by
        have h := abs_add_le (T a ω - mean a) (mean a)
        simpa using h
      have h3 : |T a ω - mean a| < thr := hmem a
      have h4 : |mean a| ≤ c * (p * C_E + A₁) := hmean_bound a
      have h5 : thr + c * (p * C_E + A₁) = S / 3 := by
        rw [hthrdef]; ring
      linarith
    have hsum_lt : ∑ a : Fin 3, |(∑ k : ι, g (ω k)) a| < S := by
      have hsum3 : ∑ a : Fin 3, |(∑ k : ι, g (ω k)) a| < ∑ _a : Fin 3, (S / 3) :=
        Finset.sum_lt_sum (fun a _ => le_of_lt (hcoord_bound a))
          ⟨0, Finset.mem_univ _, hcoord_bound 0⟩
      have h3 : (3 : ℝ) * (S / 3) = S := by ring
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum3
      linarith
    have hnorm := trkM7_norm_le_sum_abs_coord (∑ k : ι, g (ω k))
    have hω' : S ≤ ‖∑ k : ι, g (ω k)‖ := hω
    linarith
  calc ν {ω | S ≤ ‖∑ k : ι, g (ω k)‖}
      ≤ ν (⋃ a : Fin 3, {ω | thr ≤ abs (T a ω - mean a)}) := hunion
    _ ≤ ∑ a : Fin 3, ν {ω | thr ≤ abs (T a ω - mean a)} :=
        measure_iUnion_fintype_le ν _
    _ ≤ ∑ _a : Fin 3, ENNReal.ofReal (c * (2 * A₂ + 2 * C_E ^ 2) / thr ^ 2) :=
        Finset.sum_le_sum fun a _ => hcheb a
    _ = ENNReal.ofReal
          (3 * (c * (2 * A₂ + 2 * C_E ^ 2) / thr ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_fin, nsmul_eq_mul]
        have h3 : ENNReal.ofReal ((3 : ℝ) * (c * (2 * A₂ + 2 * C_E ^ 2) / thr ^ 2))
            = ENNReal.ofReal (3 : ℝ) * ENNReal.ofReal (c * (2 * A₂ + 2 * C_E ^ 2) / thr ^ 2) :=
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)
        rw [h3]
        norm_num
    _ = ENNReal.ofReal
          (3 * (((Fintype.card ι : ℝ) * (2 * A₂ + 2 * C_E ^ 2)) /
            (S / 3 - (Fintype.card ι : ℝ) * (p * C_E + A₁)) ^ 2)) := by
        simp only [hc, hthrdef]

end VPFPChaos.Tracking.M7
