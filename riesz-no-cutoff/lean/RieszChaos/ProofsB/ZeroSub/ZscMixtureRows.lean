module

public import RieszChaos.ProofsB.ZeroSub.ZscFiniteRows
public import RieszChaos.ProofsB.ZeroSub.ZscMixtureMean
public import RieszChaos.ProofsB.ZeroSub.ZscMixtureLift

/-! # The bounded finite-rank approximants under the concrete mixture -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

theorem zsc_mixture_rows {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) {g₀ : Phase → ℝ}
    (hg₀ : ZlgEnvelope f g₀) {ι : Type*} (s : Finset ι) (a C : ι → ℝ)
    (g : ι → Phase → ℝ) (hm : ∀ i, Measurable (g i))
    (hC : ∀ i z, |g i z| ≤ C i)
    (hcent : ∀ i, ∫ x, g i x ∂vlasovMeasure f 0 = 0) :
    let F := zsbF hα hf g₀
    let μ (n : ℕ) := vlasovMeasure (F n) 0
    let L (n : ℕ) := zsc_tensor_sum s a (fun i => zsc_recenter (μ n) (g i))
    let L₀ := zsc_tensor_sum s a g
    (∀ n, Measurable (Function.uncurry (L n)) ∧ IsSeparatelyCentred (μ n) (L n)) ∧
    Measurable (Function.uncurry L₀) ∧ IsSeparatelyCentred (vlasovMeasure f 0) L₀ ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      eLpNorm (zsbLift (F n 0) (L n) - zsbLift (f 0) L₀) 2 volume ≤ ENNReal.ofReal ε) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : Config n,
      |pairKernelAverage (L n) z - pairKernelAverage L₀ z| ≤ ε := by
  let F := zsbF hα hf g₀
  let μ (n : ℕ) := vlasovMeasure (F n) 0
  let μ₀ := vlasovMeasure f 0
  let L (n : ℕ) := zsc_tensor_sum s a (fun i => zsc_recenter (μ n) (g i))
  let L₀ := zsc_tensor_sum s a g
  let B : ℝ := ∑ i ∈ s, |a i| * (3 * C i ^ 2)
  have H := zsb_family hα hf hg₀
  have h0 := zov_zero_mem hf.hT
  have hCu (i : ι) : 0 ≤ C i := (abs_nonneg _).trans (hC i 0)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  let _ : IsProbabilityMeasure μ₀ := hf.isProbabilityMeasure_vlasovMeasure_zero
  let _ : ∀ n, IsProbabilityMeasure (μ n) :=
    fun n => zer_oneParticle_isProb _ (H.prob n 0 h0)
  have hmL (n : ℕ) : Measurable (Function.uncurry (L n)) :=
    zsc_tensor_sum_measurable s a (fun i => (hm i).sub_const _)
  have hm₀ : Measurable (Function.uncurry L₀) := zsc_tensor_sum_measurable s a hm
  have hgi (ν : Measure Phase) [IsProbabilityMeasure ν] (i : ι) : Integrable (g i) ν :=
    Integrable.of_bound (hm i).aestronglyMeasurable (C i)
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC i z)
  have hrec (n : ℕ) (i : ι) : Integrable (zsc_recenter (μ n) (g i)) (μ n) :=
    (hgi (μ n) i).sub (integrable_const _)
  refine ⟨fun n => ⟨hmL n, zsc_tensor_sum_centre (μ n) s a (hrec n)
    (fun i => zsc_recenter_mean (μ n) (hgi (μ n) i))⟩, hm₀,
    zsc_tensor_sum_centre μ₀ s a (hgi μ₀) hcent, ?_, ?_⟩
  all_goals
    have hmeans (n : ℕ) (i : ι) : |∫ z, g i z ∂μ n| ≤ C i * zovEta n := by
      have hp : ZerProbDens (zlgG hα hf g₀ 0) :=
        ⟨fun z => (zlgG_pos hα hf hg₀ 0 z).le,
          zlgG_integral hα hf hg₀ h0⟩
      exact zsc_mixture_mean ⟨hf.nonnegative 0 h0, hf.classical.integrable 0 h0,
        hf.initial_mass_one⟩ hp (hf.schwartz.contDiff 0 h0).continuous.measurable
        (zlgG_contDiff hα hf hg₀ h0).continuous.measurable (hm i) (zovEta_nonneg n)
        ((zovEta_le_half n).trans (by norm_num)) (hC i) (hcent i)
    have hdiff n z w : |L n z w - L₀ z w| ≤ B * zovEta n :=
      zsc_tensor_sum_recenter_bound (μ n) s a C (zovEta_nonneg n)
        ((zovEta_le_half n).trans (by norm_num)) hC (hmeans n) z w
  · intro ε hε
    have hη : Tendsto (fun n => B * zovEta n) atTop (𝓝 0) := by
      simpa only [mul_zero] using zsb_eta_zero.const_mul B
    let D : ℝ := ∑ i ∈ s, |a i| * (C i)^2
    have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => by positivity
    have hb (z w : Phase) : ‖L₀ z w‖ ≤ D := by
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_mul, pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hC i z) (hC i w) (abs_nonneg _) (hCu i))
        (abs_nonneg _)
    have hd := zsc_mixture_bounded_lift hα hf hg₀ hm₀ hD hb (ε/2) (by positivity)
    filter_upwards [hη.eventually_le_const (show 0 < ε / 2 by positivity), hd] with n hn h₁
    have hdiffM : Measurable (Function.uncurry (L n - L₀)) := (hmL n).sub hm₀
    have hpart : eLpNorm (zsbLift (F n 0) (L n) - zsbLift (F n 0) L₀) 2 volume ≤
        ENNReal.ofReal (ε/2) := by
      rw [show zsbLift (F n 0) (L n) - zsbLift (F n 0) L₀ =
        zsbLift (F n 0) (L n - L₀) from funext fun _ => (mul_sub _ _ _).symm,
        ← zsc_lift_norm (g := F n 0) (H.meas n 0 h0) (H.prob n 0 h0).1 hdiffM]
      rw [show vlasovMeasure (fun _ : ℝ => F n 0) 0 = μ n from rfl]
      have _ : IsProbabilityMeasure ((μ n).prod (μ n)) := inferInstance
      simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
        (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := (μ n).prod (μ n))
          hdiffM.aestronglyMeasurable (Eventually.of_forall fun p =>
            by simpa only [Real.norm_eq_abs, Function.uncurry, Pi.sub_apply] using
              (hdiff n p.1 p.2).trans hn))
    have he : zsbLift (F n 0) (L n) - zsbLift (f 0) L₀ =
        (zsbLift (F n 0) (L n) - zsbLift (F n 0) L₀) +
          (zsbLift (F n 0) L₀ - zsbLift (f 0) L₀) := by abel
    rw [he]
    exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      ((add_le_add hpart h₁).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf))
  · intro ε hε
    have hη : Tendsto (fun n : ℕ => B * ((n : ℝ) * zovEta n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using zsb_eta_small.const_mul B
    filter_upwards [hη.eventually_le_const hε] with n hn z
    rw [varSup_quad_pair_sub]
    exact (pairKernelAverage_abs_le (hdiff n) z).trans (by
      calc
        (n : ℝ) * (B * zovEta n) = B * ((n : ℝ) * zovEta n) := by ring
        _ ≤ ε := hn)

#print axioms zsc_mixture_rows

end RieszChaos.ProofsB
