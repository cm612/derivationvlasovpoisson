module

public import VPFPChaos.Infra.Dynkin.FormulaRem
public import VPFPChaos.Infra.Dynkin.Remainder

/-!
# The step-remainder term of the killed Dynkin formula (D9)

The sum `∑ₘ exp(-A(mesh m)) · stepRem_m` tends to zero in `L¹` after integration against a
bounded weight. The pointwise bound splits each step into a full-step remainder part, a
first-order Riemann part and a straddling part; each part is controlled by an earlier lemma.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open Classical

variable {U : Type*} [MeasurableSpace U]

section Pointwise

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} {ψ : (Fin k → Phase) → ℝ}
  {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} {A : ℝ≥0 → Samp U N → ℝ}

/-- One weighted step is bounded by the three remainder pieces. -/
theorem abs_expStep_le [IsProbabilityMeasure ν] (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (s t : ℝ≥0) (n m : ℕ) (p : Samp U N)
    (hinc : fullStep ζ s t n m p →
      (∀ i, (Z (mesh s t n (m + 1)) p i).2 = (Z (mesh s t n m) p i).2 +
        (∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i) +
          noiseVec hk σ (mesh s t n m) ((t - s) / n) p i) ∧
      (∀ i, (Z (mesh s t n (m + 1)) p i).1 = (Z (mesh s t n m) p i).1 +
        ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2)) :
    |Real.exp (-A (mesh s t n m) p) * stepRem hk σ ζ Z b (ψ := ψ) s t n m p|
      ≤ (if fullStep ζ s t n m p then
            |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0)
        + (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0)
        + (if stradStep ζ s t n m p then |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0) := by
  obtain ⟨he0, he1⟩ := expA_bounds hc (mesh s t n m) p
  have habs : ∀ x : ℝ, |Real.exp (-A (mesh s t n m) p) * x| ≤ |x| := fun x => by
    rw [abs_mul, abs_of_nonneg he0]
    exact mul_le_of_le_one_left (abs_nonneg x) he1
  by_cases hz : ζ p ≤ ((mesh s t n m : ℝ≥0) : ℝ≥0∞)
  · rw [stepRem_eq_zero_of_le hS s t n m p hz, mul_zero, abs_zero]
    split_ifs <;> positivity
  · have hlt : ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p := not_le.1 hz
    by_cases hf : fullStep ζ s t n m p
    · have hf' : ((mesh s t n (m + 1) : ℝ≥0) : ℝ≥0∞) < ζ p := hf
      have hns : ¬ stradStep ζ s t n m p := fun h => absurd h.2 (not_le.2 hf')
      rw [stepRem_eq_of_full hS s t n m p hf (hinc hf).1 (hinc hf).2]
      refine (habs _).trans ?_
      simp only [hf, hns, ↓reduceIte, add_zero]
      exact abs_add_three _ _ _
    · have hle : ζ p ≤ ((mesh s t n (m + 1) : ℝ≥0) : ℝ≥0∞) := not_lt.1 hf
      have hst : stradStep ζ s t n m p := ⟨hlt, hle⟩
      refine (habs _).trans ?_
      simp only [hf, hst, ↓reduceIte, zero_add, add_zero, le_refl]

/-- The weighted step sum is bounded by the sum of the three pieces. -/
theorem abs_sum_expStep_le [IsProbabilityMeasure ν] (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (s t : ℝ≥0) (n : ℕ) (p : Samp U N)
    (hinc : ∀ m : ℕ, fullStep ζ s t n m p →
      (∀ i, (Z (mesh s t n (m + 1)) p i).2 = (Z (mesh s t n m) p i).2 +
        (∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i) +
          noiseVec hk σ (mesh s t n m) ((t - s) / n) p i) ∧
      (∀ i, (Z (mesh s t n (m + 1)) p i).1 = (Z (mesh s t n m) p i).1 +
        ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2)) :
    |∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p) *
        stepRem hk σ ζ Z b (ψ := ψ) s t n m p|
      ≤ ∑ m ∈ Finset.range n, ((if fullStep ζ s t n m p then
            |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0)
        + (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0)
        + (if stradStep ζ s t n m p then |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0)) :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun m _ => abs_expStep_le hS hc s t n m p (hinc m))

end Pointwise

section Meas

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} {ψ : (Fin k → Phase) → ℝ}

theorem measurableSet_fullStep (hS : StoppedSys hk σ ν W ζ Z b C M) (s t : ℝ≥0) (n m : ℕ) :
    MeasurableSet {p : Samp U N | fullStep ζ s t n m p} :=
  measurableSet_lt measurable_const (measurable_zeta hS)

theorem measurable_term1 (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (s t : ℝ≥0) (n m : ℕ) :
    Measurable fun p : Samp U N => if fullStep ζ s t n m p then
      |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0 :=
  Measurable.ite (measurableSet_fullStep hS s t n m)
    ((continuous_abs.measurable.comp (measurable_remT hS hψ s t n m)).add
      (continuous_abs.measurable.comp (measurable_remQ hS hψ s t n m))) measurable_const

theorem measurable_term2 (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    {s t : ℝ≥0} (hst : s ≤ t) (n m : ℕ) :
    Measurable fun p : Samp U N => if fullStep ζ s t n m p then
      |riemann1 (ψ := ψ) Z b s t n m p| else 0 :=
  Measurable.ite (measurableSet_fullStep hS s t n m)
    (continuous_abs.measurable.comp (measurable_riemann1 hS hψ hst n m)) measurable_const

end Meas

section Integ

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} {ψ : (Fin k → Phase) → ℝ}

/-- The full-step remainder piece is integrable, dominated by the noise bound. -/
theorem integrable_term1 [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (s t : ℝ≥0) (n m : ℕ) :
    Integrable (fun p : Samp U N => if fullStep ζ s t n m p then
      |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0) (Pr ν W) := by
  have := hW.isProbabilityMeasure
  have hI : Integrable (fun p : Samp U N => stepBound K (M + C) k σ
      (((t - s) / n : ℝ≥0) : ℝ) (noiseAbs hk (mesh s t n m) ((t - s) / n) p)
      (noiseCube hk (mesh s t n m) ((t - s) / n) p)) (Pr ν W) := by
    unfold stepBound
    exact ((integrable_const _).add ((integrable_noiseAbs hW hk _ _).const_mul _)).add
      ((integrable_noiseCube hW hk _ _).const_mul _)
  refine hI.abs.mono' (measurable_term1 hS hψ s t n m).aestronglyMeasurable ?_
  filter_upwards [ae_full_increments hS] with p hp
  by_cases hf : fullStep ζ s t n m p
  · obtain ⟨hv, hpos⟩ := hp s t n m hf
    have hb := remTQ_bound_noise hS hψ s t n m p hf hv hpos
    rw [Real.norm_eq_abs]
    simp only [hf, ↓reduceIte]
    rw [abs_of_nonneg (by positivity)]
    exact hb.trans (le_abs_self _)
  · rw [Real.norm_eq_abs]
    simp only [hf, ↓reduceIte, abs_zero]
    exact abs_nonneg _

/-- The first-order Riemann piece is integrable, being bounded by a constant. -/
theorem integrable_term2 [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t)
    (n m : ℕ) :
    Integrable (fun p : Samp U N => if fullStep ζ s t n m p then
      |riemann1 (ψ := ψ) Z b s t n m p| else 0) (Pr ν W) := by
  have := hW.isProbabilityMeasure
  refine integrable_of_abs_le (measurable_term2 hS hψ hst n m) (c := |K * (2 * M + 2 * C) *
    (((t - s) / n : ℝ≥0) : ℝ)|) fun p => ?_
  by_cases hf : fullStep ζ s t n m p
  · simp only [hf, ↓reduceIte, abs_abs]
    exact (riemann1_abs_le hS hψ s t n m p hf).trans (le_abs_self _)
  · simp only [hf, ↓reduceIte, abs_zero]
    exact abs_nonneg _

/-- The straddling piece is integrable, dominated by `|stepRem|`. -/
theorem integrable_term3 [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (hσ : 0 ≤ σ) (s t : ℝ≥0)
    (n m : ℕ) :
    Integrable (fun p : Samp U N => if stradStep ζ s t n m p then
      |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0) (Pr ν W) :=
  (integrable_stepRem_path hW hS hψ hσ s t n m).abs.mono'
    (measurable_strad_term hS hψ s t n m).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      split_ifs <;> simp)

end Integ

section Lim

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} {ψ : (Fin k → Phase) → ℝ}

/-- A weighted sum, integrated against a bounded weight, is controlled by its three pieces. -/
theorem norm_weighted_le {X S1 S2 S3 G : Samp U N → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p, |G p| ≤ B) [IsProbabilityMeasure ν] (hXi : Integrable X (Pr ν W))
    (hS1 : Integrable S1 (Pr ν W)) (hS2 : Integrable S2 (Pr ν W))
    (hS3 : Integrable S3 (Pr ν W))
    (hae : ∀ᵐ p ∂(Pr ν W), |X p| ≤ S1 p + S2 p + S3 p) :
    ‖∫ p, G p * X p ∂(Pr ν W)‖ ≤
      B * ((∫ p, S1 p ∂(Pr ν W)) + (∫ p, S2 p ∂(Pr ν W)) + ∫ p, S3 p ∂(Pr ν W)) := by
  have hYi : Integrable (fun p => S1 p + S2 p + S3 p) (Pr ν W) := (hS1.add hS2).add hS3
  have hmono : ∫ p, |X p| ∂(Pr ν W) ≤ ∫ p, (S1 p + S2 p + S3 p) ∂(Pr ν W) :=
    integral_mono_ae hXi.abs hYi hae
  have hsplit : ∫ p, (S1 p + S2 p + S3 p) ∂(Pr ν W) =
      (∫ p, S1 p ∂(Pr ν W)) + (∫ p, S2 p ∂(Pr ν W)) + ∫ p, S3 p ∂(Pr ν W) := by
    have h12 : Integrable (fun p => S1 p + S2 p) (Pr ν W) := hS1.add hS2
    rw [integral_add h12 hS3, integral_add hS1 hS2]
  have hnorm : ‖∫ p, G p * X p ∂(Pr ν W)‖ ≤ ∫ p, B * |X p| ∂(Pr ν W) :=
    norm_integral_le_of_norm_le (hXi.abs.const_mul B) (ae_of_all _ fun p => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB p) (abs_nonneg _))
  rw [integral_const_mul] at hnorm
  have h3 : B * ∫ p, |X p| ∂(Pr ν W) ≤
      B * ((∫ p, S1 p ∂(Pr ν W)) + (∫ p, S2 p ∂(Pr ν W)) + ∫ p, S3 p ∂(Pr ν W)) := by
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_left hmono hB0
  exact hnorm.trans h3

/-- The full-step remainder sum tends to zero in integral. -/
theorem tendsto_sum1_integral [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ∫ p, ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
        |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0) ∂(Pr ν W))
      atTop (𝓝 0) := by
  obtain ⟨C₁, -, hbd⟩ := sum_remTQ_le hW hS hψ t
  have hnn : ∀ n : ℕ, 0 ≤ ∫ p, ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
      |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0) ∂(Pr ν W) :=
    fun n => integral_nonneg fun p => Finset.sum_nonneg fun m _ => by
      split_ifs <;> positivity
  have h1 : Tendsto (fun n : ℕ => (((t - s) / n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat ((t - s : ℝ≥0) : ℝ)).congr fun n => ?_
    rw [NNReal.coe_div, NNReal.coe_natCast]
  have h2 : Tendsto (fun n : ℕ => Real.sqrt (((t - s) / n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h
    exact h
  have hg : Tendsto (fun n : ℕ => C₁ * ((t - s : ℝ≥0) : ℝ) * Real.sqrt (((t - s) / n : ℝ≥0) : ℝ))
      atTop (𝓝 0) := by
    have h := h2.const_mul (C₁ * ((t - s : ℝ≥0) : ℝ))
    rw [mul_zero] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall hnn) ?_ hg
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact hbd s t n hn hst le_rfl

/-- The first-order Riemann piece tends to zero in integral, by dominated convergence. -/
theorem tendsto_sum2_integral [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ∫ p, ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
        |riemann1 (ψ := ψ) Z b s t n m p| else 0) ∂(Pr ν W)) atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  have hnn : ∀ (n : ℕ) (p : Samp U N), 0 ≤ ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
      |riemann1 (ψ := ψ) Z b s t n m p| else 0) :=
    fun n p => Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
  have hmain := tendsto_integral_of_dominated_convergence (μ := Pr ν W)
    (F := fun (n : ℕ) (p : Samp U N) => ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
        |riemann1 (ψ := ψ) Z b s t n m p| else 0))
    (f := fun _ => (0 : ℝ)) (fun _ => K * ((t - s : ℝ≥0) : ℝ) * (2 * M + 2 * C))
    (fun n => (Finset.measurable_sum _ fun m _ => measurable_term2 hS hψ hst n m).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ fun p => by
      show ‖∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
        |riemann1 (ψ := ψ) Z b s t n m p| else 0)‖ ≤ K * ((t - s : ℝ≥0) : ℝ) * (2 * M + 2 * C)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn n p)]
      exact sum_riemann1_le hS hψ s t n p)
    (ae_of_all _ fun p => sum_riemann1_tendsto hS hψ s t p)
  simpa using hmain

/-- The step-remainder term of the killed Dynkin formula, integrated against a bounded weight,
tends to zero as the mesh is refined. -/
theorem tendsto_J1 [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (hσ : 0 ≤ σ)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} {A : ℝ≥0 → Samp U N → ℝ} (hc : KillRate ζ c Cc A)
    {s t : ℝ≥0} (hst : s ≤ t) {G : Samp U N → ℝ} {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    Tendsto (fun n : ℕ => ∫ p, G p * (∑ m ∈ Finset.range n,
      Real.exp (-A (mesh s t n m) p) * stepRem hk σ ζ Z b (ψ := ψ) s t n m p) ∂(Pr ν W))
      atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  have hX : ∀ n : ℕ, Integrable (fun p : Samp U N => ∑ m ∈ Finset.range n,
      Real.exp (-A (mesh s t n m) p) * stepRem hk σ ζ Z b (ψ := ψ) s t n m p) (Pr ν W) := by
    intro n
    refine integrable_finsetSum _ fun m _ => ?_
    refine (integrable_stepRem_path hW hS hψ hσ s t n m).bdd_mul
      (measurable_expA_path hc (mesh s t n m)).aestronglyMeasurable (c := 1)
      (ae_of_all _ fun p => ?_)
    obtain ⟨he0, he1⟩ := expA_bounds hc (mesh s t n m) p
    rw [Real.norm_eq_abs, abs_of_nonneg he0]
    exact he1
  have hS1 : ∀ n : ℕ, Integrable (fun p : Samp U N => ∑ m ∈ Finset.range n,
      (if fullStep ζ s t n m p then
        |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0)) (Pr ν W) :=
    fun n => integrable_finsetSum _ fun m _ => integrable_term1 hW hS hψ s t n m
  have hS2 : ∀ n : ℕ, Integrable (fun p : Samp U N => ∑ m ∈ Finset.range n,
      (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0)) (Pr ν W) :=
    fun n => integrable_finsetSum _ fun m _ => integrable_term2 hW hS hψ hst n m
  have hS3 : ∀ n : ℕ, Integrable (fun p : Samp U N => ∑ m ∈ Finset.range n,
      (if stradStep ζ s t n m p then |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0))
      (Pr ν W) :=
    fun n => integrable_finsetSum _ fun m _ => integrable_term3 hW hS hψ hσ s t n m
  have hae : ∀ n : ℕ, ∀ᵐ p ∂(Pr ν W), |∑ m ∈ Finset.range n,
      Real.exp (-A (mesh s t n m) p) * stepRem hk σ ζ Z b (ψ := ψ) s t n m p|
        ≤ (∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
            |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0))
          + (∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
            |riemann1 (ψ := ψ) Z b s t n m p| else 0))
          + ∑ m ∈ Finset.range n, (if stradStep ζ s t n m p then
            |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0) := by
    intro n
    filter_upwards [ae_full_increments hS] with p hp
    refine (abs_sum_expStep_le hS hc s t n p (fun m => hp s t n m)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hB' : ∀ p, |G p| ≤ max B 0 := fun p => (hB p).trans (le_max_left _ _)
  have hbound : ∀ n : ℕ, ‖∫ p, G p * (∑ m ∈ Finset.range n,
      Real.exp (-A (mesh s t n m) p) * stepRem hk σ ζ Z b (ψ := ψ) s t n m p) ∂(Pr ν W)‖ ≤
      max B 0 * ((∫ p, ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
            |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0) ∂(Pr ν W))
        + (∫ p, ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
            |riemann1 (ψ := ψ) Z b s t n m p| else 0) ∂(Pr ν W))
        + ∫ p, ∑ m ∈ Finset.range n, (if stradStep ζ s t n m p then
            |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0) ∂(Pr ν W)) := fun n =>
    norm_weighted_le (le_max_right _ _) hB' (hX n) (hS1 n) (hS2 n) (hS3 n) (hae n)
  refine squeeze_zero_norm hbound ?_
  have hsum := ((tendsto_sum1_integral hW hS hψ hst).add
    (tendsto_sum2_integral hW hS hψ hst)).add (sum_strad_tendsto hW hS hψ s t)
  have hm := hsum.const_mul (max B 0)
  rw [add_zero, add_zero, mul_zero] at hm
  exact hm

end Lim

end VPFPChaos.Dynkin
