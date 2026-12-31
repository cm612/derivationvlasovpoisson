module

public import RieszChaos.ProofsB.ZeroSub.ZscDense
public import RieszChaos.ProofsB.ZeroSub.ZscTensor

/-! # Approximating finite spectral kernels by bounded centered coordinates -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

theorem zsc_finite_tensor_approx {μ : Measure Phase} [IsProbabilityMeasure μ]
    {ι : Type*} (s : Finset ι) (x : ι → Lp ℝ 2 μ) (a : ι → ℝ)
    (hx : ∀ i, (∫ z, x i z ∂μ) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ι → Phase → ℝ,
      (∀ i, ContDiff ℝ 1 (g i) ∧ (∃ C : ℝ, ∀ z, |g i z| ≤ C) ∧
        (∫ z, g i z ∂μ) = 0) ∧
      eLpNorm (fun p : Phase × Phase => ∑ i ∈ s,
        a i * (x i p.1 * x i p.2 - g i p.1 * g i p.2)) 2 (μ.prod μ) ≤ ENNReal.ofReal ε := by
  classical
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₁ (n : ℕ) : r n ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hrt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdense (n : ℕ) (i : ι) := zsc_dense_bounded (x i) (hx i) (hr n)
  choose g hgs hgb hmean hmem hdist using hdense
  have hm (n : ℕ) (i : ι) : Measurable (g n i) := (hgs n i).continuous.measurable
  have hm₀ (i : ι) : Measurable (x i : Phase → ℝ) := (Lp.stronglyMeasurable (x i)).measurable
  have he (n : ℕ) (i : ι) :
      eLpNorm ((x i : Phase → ℝ) - g n i) 2 μ ≤ ENNReal.ofReal (r n) := by
    let y := (hmem n i).toLp (g n i)
    have hae : ((x i : Phase → ℝ) - g n i) =ᵐ[μ] (↑(x i - y) : Phase → ℝ) :=
      (EventuallyEq.rfl.sub (hmem n i).coeFn_toLp.symm).trans (Lp.coeFn_sub _ _).symm
    rw [eLpNorm_congr_ae hae, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (x i - y)),
      ← Lp.norm_def, norm_sub_rev]
    exact ENNReal.ofReal_le_ofReal (hdist n i).le
  have hG (n : ℕ) (i : ι) : eLpNorm (g n i) 2 μ ≤ 1 + eLpNorm (x i : Phase → ℝ) 2 μ := by
    have hh : g n i = -((x i : Phase → ℝ) - g n i) + (x i : Phase → ℝ) := by abel
    conv_lhs => rw [hh]
    refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    rw [eLpNorm_neg]
    have h1 : ENNReal.ofReal (r n) ≤ 1 := (ENNReal.ofReal_le_ofReal (hr₁ n)).trans_eq ENNReal.ofReal_one
    exact add_le_add ((he n i).trans h1) le_rfl
  let C (i : ι) : ℝ≥0∞ := eLpNorm (x i : Phase → ℝ) 2 μ
  let B (i : ι) : ℝ≥0∞ := ‖a i‖ₑ * (C i + (1 + C i))
  have hterm (n : ℕ) (i : ι) :
      eLpNorm (fun p : Phase × Phase => a i *
        (x i p.1 * x i p.2 - g n i p.1 * g n i p.2)) 2 (μ.prod μ) ≤
      B i * ENNReal.ofReal (r n) := by
    rw [show (fun p : Phase × Phase => a i *
      (x i p.1 * x i p.2 - g n i p.1 * g n i p.2)) =
      a i • (fun p : Phase × Phase => x i p.1 * x i p.2 - g n i p.1 * g n i p.2) from rfl,
      eLpNorm_const_smul]
    have ht := zsc_tensor_approx_bound (μ := μ) (hm₀ i) (hm₀ i) (hm n i)
    have hbnd : eLpNorm (fun p : Phase × Phase =>
        x i p.1 * x i p.2 - g n i p.1 * g n i p.2) 2 (μ.prod μ) ≤
        (C i + (1 + C i)) * ENNReal.ofReal (r n) := by
      refine ht.trans ?_
      rw [add_mul, mul_comm (1 + C i)]
      gcongr <;> first | exact he n i | exact hG n i
    change ‖a i‖ₑ * _ ≤ (‖a i‖ₑ * (C i + (1+C i))) * ENNReal.ofReal (r n)
    rw [mul_assoc]
    gcongr
  have hB (i : ι) : B i ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) (ENNReal.add_ne_top.mpr
      ⟨Lp.eLpNorm_ne_top _, ENNReal.add_ne_top.mpr ⟨by simp, Lp.eLpNorm_ne_top _⟩⟩)
  have hsum : Tendsto (fun n => ∑ i ∈ s, B i * ENNReal.ofReal (r n)) atTop (𝓝 0) := by
    have hh (i : ι) : Tendsto (fun n => B i * ENNReal.ofReal (r n)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, mul_zero] using ENNReal.Tendsto.const_mul
        (a := B i) (ENNReal.tendsto_ofReal hrt) (Or.inr (hB i))
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s (fun i _ => hh i)
  obtain ⟨n, hn⟩ := (hsum.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)).exists
  refine ⟨g n, (fun i => ⟨hgs n i, ?_, hmean n i⟩), ?_⟩
  · obtain ⟨C, _, hC⟩ := hgb n i
    exact ⟨C, fun z => (hC z).1⟩
  · have heq : (fun p : Phase × Phase => ∑ i ∈ s,
          a i * (x i p.1 * x i p.2 - g n i p.1 * g n i p.2)) =
        ∑ i ∈ s, fun p => a i * (x i p.1 * x i p.2 - g n i p.1 * g n i p.2) := by
      funext p
      exact (Finset.sum_apply p s (fun i (q : Phase × Phase) =>
        a i * (x i q.1 * x i q.2 - g n i q.1 * g n i q.2))).symm
    rw [heq]
    exact ((eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (Finset.sum_le_sum fun i _ => hterm n i)).trans hn.le

#print axioms zsc_finite_tensor_approx

end RieszChaos.ProofsB
