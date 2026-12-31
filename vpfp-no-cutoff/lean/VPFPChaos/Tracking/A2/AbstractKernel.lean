module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# A2: abstract Hörmander bad-part bound

This file proves the operator-side bad-part estimate for an abstract kernel `k` on a
measure space `(X, μ)`.  If `b` is integrable, supported in a ball and has zero mean,
and the kernel difference satisfies an integrated Hörmander bound on the complement of
a measurable exceptional set `Ebad`, then the `L¹` tail of `k * b` outside `Ebad` is
controlled by the `L¹` norm of `b` with the same constant.

The proof is a direct Fubini/Tonelli argument on the kernel difference; no concrete
kernel or project operator is referenced.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace VPFPChaos.Tracking.A2

/-- **Abstract Hörmander bad-part estimate.** For an integrable mean-zero field `b`
supported in `closedBall c R`, the integrated norm of the kernel convolution outside
the exceptional set `Ebad` is bounded by `H * ‖b‖₁`, provided the kernel difference
`k y z - k y c` has integrated `L¹` tail at most `H` on `Ebadᶜ` for every `z` in the
support ball. -/
theorem trkA2_kernel_bad_tail
    {X E F : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure X) [SFinite μ]
    (k : X → X → (E →L[ℝ] F)) (c : X) (R : ℝ) (Ebad : Set X) (b : X → E) (H : ℝ)
    (hEbad_meas : MeasurableSet Ebad)
    (hb_int : Integrable b μ)
    (hb_mean : ∫ z, b z ∂μ = 0)
    (hb_supp : ∀ᵐ z ∂μ, z ∉ closedBall c R → b z = 0)
    (hkF_int : ∀ y : X, Integrable (fun z => k y z (b z)) μ)
    (hk_meas_y : ∀ z : X, AEMeasurable (fun y : X => ENNReal.ofReal ‖k y z - k y c‖) μ)
    (hk_joint : AEMeasurable
      (fun p : X × X => ENNReal.ofReal ‖k p.1 p.2 - k p.1 c‖) (μ.prod μ))
    (hHorm : ∀ z : X, z ∈ closedBall c R →
      ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖k y z - k y c‖ ∂μ ≤ ENNReal.ofReal H) :
    ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖∫ z, k y z (b z) ∂μ‖ ∂μ ≤
      ENNReal.ofReal H * ∫⁻ z, ENNReal.ofReal ‖b z‖ ∂μ := by
  classical
  let A : X → X → ℝ≥0∞ := fun y z => ENNReal.ofReal ‖k y z - k y c‖
  let B : X → X → ℝ≥0∞ := fun y z => A y z * ENNReal.ofReal ‖b z‖
  have hb_norm_ae : AEMeasurable (fun z : X => ENNReal.ofReal ‖b z‖) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hb_int.aestronglyMeasurable.norm.aemeasurable)
  have hB_prod : AEMeasurable
      (fun p : X × X =>
        ENNReal.ofReal ‖k p.1 p.2 - k p.1 c‖ * ENNReal.ofReal ‖b p.2‖) (μ.prod μ) :=
    hk_joint.mul (hb_norm_ae.comp_snd (μ := μ) (ν := μ))
  -- pointwise bound away from the mean-zero subtraction
  have hpoint : ∀ y : X, ENNReal.ofReal ‖∫ z, k y z (b z) ∂μ‖ ≤
      ∫⁻ z, B y z ∂μ := by
    intro y
    have hkc_int : Integrable (fun z => k y c (b z)) μ :=
      (k y c).integrable_comp hb_int
    have hint_c_zero : ∫ z, k y c (b z) ∂μ = 0 := by
      have hcomm := ContinuousLinearMap.integral_comp_comm (k y c) hb_int
      rw [hb_mean, map_zero] at hcomm
      exact hcomm
    have hdiff : ∫ z, k y z (b z) ∂μ =
        ∫ z, (k y z - k y c) (b z) ∂μ := by
      have hsub := integral_sub (hkF_int y) hkc_int
      have hfun : (fun z : X => k y z (b z) - k y c (b z)) =
          fun z => (k y z - k y c) (b z) := by
        funext z
        rfl
      rw [hfun, hint_c_zero, sub_zero] at hsub
      exact hsub.symm
    calc ENNReal.ofReal ‖∫ z, k y z (b z) ∂μ‖
        = ‖∫ z, k y z (b z) ∂μ‖ₑ := ofReal_norm _
      _ = ‖∫ z, (k y z - k y c) (b z) ∂μ‖ₑ := by rw [hdiff]
      _ ≤ ∫⁻ z, ‖(k y z - k y c) (b z)‖ₑ ∂μ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ z, B y z ∂μ := by
          apply lintegral_mono
          intro z
          dsimp only [B, A]
          rw [← ofReal_norm]
          calc ENNReal.ofReal ‖(k y z - k y c) (b z)‖
              ≤ ENNReal.ofReal (‖k y z - k y c‖ * ‖b z‖) :=
                ENNReal.ofReal_le_ofReal ((k y z - k y c).le_opNorm (b z))
            _ = ENNReal.ofReal ‖k y z - k y c‖ * ENNReal.ofReal ‖b z‖ := by
                rw [ENNReal.ofReal_mul (norm_nonneg _)]
  have hstep1 : ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖∫ z, k y z (b z) ∂μ‖ ∂μ ≤
      ∫⁻ y in Ebadᶜ, ∫⁻ z, B y z ∂μ ∂μ := by
    apply lintegral_mono
    intro y
    exact hpoint y
  -- Tonelli on the product, then use the Hörmander bound
  have hsetE : MeasurableSet (Ebadᶜ ×ˢ (Set.univ : Set X)) :=
    MeasurableSet.prod hEbad_meas.compl MeasurableSet.univ
  have hG_ae : AEMeasurable
      ((Ebadᶜ ×ˢ (Set.univ : Set X)).indicator
        (fun p : X × X =>
          ENNReal.ofReal ‖k p.1 p.2 - k p.1 c‖ * ENNReal.ofReal ‖b p.2‖))
      (μ.prod μ) := hB_prod.indicator hsetE
  have hG_ae' : AEMeasurable
      (Function.uncurry (fun y z : X => if y ∈ Ebadᶜ then B y z else 0)) (μ.prod μ) := by
    convert hG_ae using 1
    funext p
    by_cases hp : p.1 ∈ Ebadᶜ <;> simp [Function.uncurry, B, A, hp]
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := μ)
    (f := fun y z : X => if y ∈ Ebadᶜ then B y z else 0) hG_ae'
  have hleft : ∫⁻ y in Ebadᶜ, ∫⁻ z, B y z ∂μ ∂μ =
      ∫⁻ y, ∫⁻ z, (if y ∈ Ebadᶜ then B y z else 0) ∂μ ∂μ := by
    rw [← lintegral_indicator hEbad_meas.compl (fun y => ∫⁻ z, B y z ∂μ)]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Ebadᶜ
    · rw [Set.indicator_of_mem hy]
      simp [hy]
    · rw [Set.indicator_of_notMem hy]
      simp [hy]
  have hright : ∫⁻ z, ∫⁻ y, (if y ∈ Ebadᶜ then B y z else 0) ∂μ ∂μ =
      ∫⁻ z, (∫⁻ y in Ebadᶜ, A y z ∂μ) * ENNReal.ofReal ‖b z‖ ∂μ := by
    apply lintegral_congr
    intro z
    have hA_ae : AEMeasurable (fun y : X => A y z) (μ.restrict Ebadᶜ) :=
      (hk_meas_y z).restrict
    calc ∫⁻ y, (if y ∈ Ebadᶜ then B y z else 0) ∂μ
        = ∫⁻ y in Ebadᶜ, A y z * ENNReal.ofReal ‖b z‖ ∂μ := by
          rw [← lintegral_indicator hEbad_meas.compl (fun y => A y z * ENNReal.ofReal ‖b z‖)]
          apply lintegral_congr
          intro y
          by_cases hy : y ∈ Ebadᶜ
          · rw [Set.indicator_of_mem hy]
            simp [hy, B]
          · rw [Set.indicator_of_notMem hy]
            simp [hy]
      _ = ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖b z‖ * A y z ∂μ := by
          apply lintegral_congr
          intro y
          exact mul_comm _ _
      _ = ENNReal.ofReal ‖b z‖ * ∫⁻ y in Ebadᶜ, A y z ∂μ := by
          rw [lintegral_const_mul'' (ENNReal.ofReal ‖b z‖) hA_ae]
      _ = (∫⁻ y in Ebadᶜ, A y z ∂μ) * ENNReal.ofReal ‖b z‖ := by
          rw [mul_comm]
  have hbound_ae : ∀ᵐ z ∂μ,
      (∫⁻ y in Ebadᶜ, A y z ∂μ) * ENNReal.ofReal ‖b z‖ ≤
        ENNReal.ofReal H * ENNReal.ofReal ‖b z‖ := by
    filter_upwards [hb_supp] with z hz
    by_cases hzball : z ∈ closedBall c R
    · exact mul_le_mul_of_nonneg_right (hHorm z hzball) (by positivity)
    · have hbz0 : b z = 0 := hz hzball
      simp [hbz0]
  calc ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖∫ z, k y z (b z) ∂μ‖ ∂μ
      ≤ ∫⁻ y in Ebadᶜ, ∫⁻ z, B y z ∂μ ∂μ := hstep1
    _ = ∫⁻ y, ∫⁻ z, (if y ∈ Ebadᶜ then B y z else 0) ∂μ ∂μ := hleft
    _ = ∫⁻ z, ∫⁻ y, (if y ∈ Ebadᶜ then B y z else 0) ∂μ ∂μ := hswap
    _ = ∫⁻ z, (∫⁻ y in Ebadᶜ, A y z ∂μ) * ENNReal.ofReal ‖b z‖ ∂μ := hright
    _ ≤ ∫⁻ z, ENNReal.ofReal H * ENNReal.ofReal ‖b z‖ ∂μ :=
        lintegral_mono_ae hbound_ae
    _ = ENNReal.ofReal H * ∫⁻ z, ENNReal.ofReal ‖b z‖ ∂μ := by
        rw [lintegral_const_mul'' (ENNReal.ofReal H) hb_norm_ae]


/-- **Finite-sum version of the abstract Hörmander bad-part estimate.**  A finite sum of
mean-zero supported fields `b i` is handled by summing the single-field estimates; no
disjointness is needed for this form. -/
theorem trkA2_kernel_bad_tail_finset
    {X E F ι : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure X) [SFinite μ]
    (k : X → X → (E →L[ℝ] F)) (s : Finset ι)
    (c : ι → X) (R : ι → ℝ) (Ebad : Set X) (b : ι → X → E) (H : ℝ)
    (bAll : X → E)
    (hEbad_meas : MeasurableSet Ebad)
    (hb_all : ∀ z : X, bAll z = ∑ i ∈ s, b i z)
    (hb_int : ∀ i ∈ s, Integrable (b i) μ)
    (hb_mean : ∀ i ∈ s, ∫ z, b i z ∂μ = 0)
    (hb_supp : ∀ i ∈ s, ∀ᵐ z ∂μ, z ∉ closedBall (c i) (R i) → b i z = 0)
    (hkF_int : ∀ i ∈ s, ∀ y : X, Integrable (fun z => k y z (b i z)) μ)
    (hk_meas_y : ∀ i ∈ s, ∀ z : X,
      AEMeasurable (fun y : X => ENNReal.ofReal ‖k y z - k y (c i)‖) μ)
    (hk_joint : ∀ i ∈ s, AEMeasurable
      (fun p : X × X => ENNReal.ofReal ‖k p.1 p.2 - k p.1 (c i)‖) (μ.prod μ))
    (hkT_ae : ∀ i ∈ s, AEMeasurable
      (fun y : X => ‖∫ z, k y z (b i z) ∂μ‖) μ)
    (hHorm : ∀ i ∈ s, ∀ z : X, z ∈ closedBall (c i) (R i) →
      ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖k y z - k y (c i)‖ ∂μ ≤ ENNReal.ofReal H) :
    ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖∫ z, k y z (bAll z) ∂μ‖ ∂μ ≤
      ENNReal.ofReal H * ∑ i ∈ s, ∫⁻ z, ENNReal.ofReal ‖b i z‖ ∂μ := by
  classical
  let Tb : ι → X → F := fun i y => ∫ z, k y z (b i z) ∂μ
  have hsingle : ∀ i ∈ s, ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖Tb i y‖ ∂μ ≤
      ENNReal.ofReal H * ∫⁻ z, ENNReal.ofReal ‖b i z‖ ∂μ := by
    intro i hi
    exact trkA2_kernel_bad_tail μ k (c i) (R i) Ebad (b i) H hEbad_meas
      (hb_int i hi) (hb_mean i hi) (hb_supp i hi) (hkF_int i hi) (hk_meas_y i hi)
      (hk_joint i hi) (hHorm i hi)
  have hTbAll : ∀ y : X, ∫ z, k y z (bAll z) ∂μ = ∑ i ∈ s, Tb i y := by
    intro y
    have hpoint : (fun z : X => k y z (bAll z)) =
        fun z => ∑ i ∈ s, k y z (b i z) := by
      funext z
      rw [hb_all z]
      exact map_sum (k y z) (fun i => b i z) s
    rw [hpoint]
    exact MeasureTheory.integral_finsetSum s (fun i hi => hkF_int i hi y)
  have hnorm_bound : ∀ y : X,
      ENNReal.ofReal ‖∫ z, k y z (bAll z) ∂μ‖ ≤
        ∑ i ∈ s, ENNReal.ofReal ‖Tb i y‖ := by
    intro y
    rw [hTbAll y]
    have hnorm : ‖∑ i ∈ s, Tb i y‖ ≤ ∑ i ∈ s, ‖Tb i y‖ :=
      norm_sum_le s (fun i => Tb i y)
    calc ENNReal.ofReal ‖∑ i ∈ s, Tb i y‖
        ≤ ENNReal.ofReal (∑ i ∈ s, ‖Tb i y‖) := ENNReal.ofReal_le_ofReal hnorm
      _ = ∑ i ∈ s, ENNReal.ofReal ‖Tb i y‖ :=
          ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)
  have hmeasTb : ∀ i ∈ s, AEMeasurable
      (fun y : X => ENNReal.ofReal ‖Tb i y‖) μ :=
    fun i hi => ENNReal.measurable_ofReal.comp_aemeasurable (hkT_ae i hi)
  have hsub : ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖∫ z, k y z (bAll z) ∂μ‖ ∂μ ≤
      ∫⁻ y in Ebadᶜ, ∑ i ∈ s, ENNReal.ofReal ‖Tb i y‖ ∂μ :=
    lintegral_mono (fun y => hnorm_bound y)
  have hsum_int : ∫⁻ y in Ebadᶜ, ∑ i ∈ s, ENNReal.ofReal ‖Tb i y‖ ∂μ =
      ∑ i ∈ s, ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖Tb i y‖ ∂μ := by
    exact MeasureTheory.lintegral_finsetSum' (μ := μ.restrict Ebadᶜ) s
      (fun i hi => (hmeasTb i hi).restrict)
  calc ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖∫ z, k y z (bAll z) ∂μ‖ ∂μ
      ≤ ∫⁻ y in Ebadᶜ, ∑ i ∈ s, ENNReal.ofReal ‖Tb i y‖ ∂μ := hsub
    _ = ∑ i ∈ s, ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖Tb i y‖ ∂μ := hsum_int
    _ ≤ ∑ i ∈ s, ENNReal.ofReal H * ∫⁻ z, ENNReal.ofReal ‖b i z‖ ∂μ :=
        Finset.sum_le_sum (fun i hi => hsingle i hi)
    _ = ENNReal.ofReal H * ∑ i ∈ s, ∫⁻ z, ENNReal.ofReal ‖b i z‖ ∂μ :=
        (Finset.mul_sum s (fun i => ∫⁻ z, ENNReal.ofReal ‖b i z‖ ∂μ)
          (ENNReal.ofReal H)).symm

/-- For a pointwise disjoint finite family, the `L¹` norm of the sum equals the sum of
the `L¹` norms. -/
lemma trkA2_l1_finset_sum_of_disjoint
    {X E ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (s : Finset ι) (b : ι → X → E) (bAll : X → E)
    (hb_all : ∀ z : X, bAll z = ∑ i ∈ s, b i z)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z : X, b i z ≠ 0 → b j z = 0)
    (hmeas : ∀ i ∈ s, AEMeasurable (fun z : X => ENNReal.ofReal ‖b i z‖) μ) :
    ∑ i ∈ s, ∫⁻ z, ENNReal.ofReal ‖b i z‖ ∂μ =
      ∫⁻ z, ENNReal.ofReal ‖bAll z‖ ∂μ := by
  classical
  have hpoint : ∀ z : X, ENNReal.ofReal ‖bAll z‖ =
      ∑ i ∈ s, ENNReal.ofReal ‖b i z‖ := by
    intro z
    by_cases hex : ∃ i ∈ s, b i z ≠ 0
    · obtain ⟨k, hk, hkne⟩ := hex
      have hother : ∀ j ∈ s, j ≠ k → b j z = 0 := fun j hj hjk =>
        hdisj k hk j hj (Ne.symm hjk) z hkne
      have hsum : bAll z = b k z := by
        rw [hb_all z]
        exact Finset.sum_eq_single k hother (fun hnot => (hnot hk).elim)
      have hsum_norm : ∑ i ∈ s, ‖b i z‖ = ‖b k z‖ := by
        rw [Finset.sum_eq_single k]
        · intro j hj hjk
          rw [hother j hj hjk, norm_zero]
        · intro hnot
          exact (hnot hk).elim
      rw [hsum]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _), hsum_norm]
    · push Not at hex
      have hsum : bAll z = 0 := by
        rw [hb_all z]
        exact Finset.sum_eq_zero hex
      rw [hsum, norm_zero, ENNReal.ofReal_zero]
      symm
      exact Finset.sum_eq_zero (fun i hi => by
        rw [hex i hi, norm_zero, ENNReal.ofReal_zero])
  calc ∑ i ∈ s, ∫⁻ z, ENNReal.ofReal ‖b i z‖ ∂μ
      = ∫⁻ z, ∑ i ∈ s, ENNReal.ofReal ‖b i z‖ ∂μ :=
        (MeasureTheory.lintegral_finsetSum' s hmeas).symm
    _ = ∫⁻ z, ENNReal.ofReal ‖bAll z‖ ∂μ := by
        apply lintegral_congr
        intro z
        exact (hpoint z).symm

/-- **Disjoint finite-sum Hörmander estimate.**  Combining the finite-sum kernel tail
with the `L¹` finite-sum identity gives the sharp `H * ‖bAll‖₁` bound needed for a
Calderón–Zygmund bad part. -/
theorem trkA2_kernel_bad_tail_finset_disjoint
    {X E F ι : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure X) [SFinite μ]
    (k : X → X → (E →L[ℝ] F)) (s : Finset ι)
    (c : ι → X) (R : ι → ℝ) (Ebad : Set X) (b : ι → X → E) (H : ℝ)
    (bAll : X → E)
    (hEbad_meas : MeasurableSet Ebad)
    (hb_all : ∀ z : X, bAll z = ∑ i ∈ s, b i z)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ z : X, b i z ≠ 0 → b j z = 0)
    (hb_int : ∀ i ∈ s, Integrable (b i) μ)
    (hb_mean : ∀ i ∈ s, ∫ z, b i z ∂μ = 0)
    (hb_supp : ∀ i ∈ s, ∀ᵐ z ∂μ, z ∉ closedBall (c i) (R i) → b i z = 0)
    (hkF_int : ∀ i ∈ s, ∀ y : X, Integrable (fun z => k y z (b i z)) μ)
    (hk_meas_y : ∀ i ∈ s, ∀ z : X,
      AEMeasurable (fun y : X => ENNReal.ofReal ‖k y z - k y (c i)‖) μ)
    (hk_joint : ∀ i ∈ s, AEMeasurable
      (fun p : X × X => ENNReal.ofReal ‖k p.1 p.2 - k p.1 (c i)‖) (μ.prod μ))
    (hkT_ae : ∀ i ∈ s, AEMeasurable
      (fun y : X => ‖∫ z, k y z (b i z) ∂μ‖) μ)
    (hHorm : ∀ i ∈ s, ∀ z : X, z ∈ closedBall (c i) (R i) →
      ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖k y z - k y (c i)‖ ∂μ ≤ ENNReal.ofReal H) :
    ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖∫ z, k y z (bAll z) ∂μ‖ ∂μ ≤
      ENNReal.ofReal H * ∫⁻ z, ENNReal.ofReal ‖bAll z‖ ∂μ := by
  have hmeas : ∀ i ∈ s, AEMeasurable (fun z : X => ENNReal.ofReal ‖b i z‖) μ := by
    intro i hi
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((hb_int i hi).aestronglyMeasurable.norm.aemeasurable)
  have hfs := trkA2_kernel_bad_tail_finset μ k s c R Ebad b H bAll hEbad_meas
    hb_all hb_int hb_mean hb_supp hkF_int hk_meas_y hk_joint hkT_ae hHorm
  rw [trkA2_l1_finset_sum_of_disjoint μ s b bAll hb_all hdisj hmeas] at hfs
  exact hfs

end VPFPChaos.Tracking.A2
