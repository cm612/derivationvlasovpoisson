module

public import VPFPChaos.Tracking.A2.AbstractCZ
public import VPFPChaos.Tracking.A2.AbstractKernel

/-!
# A2: abstract kernel-side Calderón–Zygmund endpoint theorem

This file combines the two abstract halves:

* a kernel-convolution operator `T f y = ∫ z, k y z (f z)` with a uniform integrated
  Hörmander bound `H` on the complement of the exceptional sets;
* a Calderón–Zygmund decomposition provider whose bad part is a finite disjoint family
  of mean-zero fields supported in balls.

The finite-sum Hörmander lemma supplies the bad-tail estimate with constant
`H * Cbad`; the abstract endpoint assembly then yields the weak-`(1,1)` distribution
bound with explicit constant `2 (Cgood A₂² + Cset + H Cbad)`.

No concrete kernel, mollifier, or `trkA2_DKQ` estimate appears here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace VPFPChaos.Tracking.A2

/-- Abstract kernel-side Calderón–Zygmund data: a kernel-convolution operator with an
integrated Hörmander bound `H`, together with an exact CZ decomposition into a good
field and a finite disjoint family of mean-zero ball-supported bad pieces. -/
structure trkA2_KernelCZData {X E : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [MeasurableAdd₂ E]
    (μ : Measure X) [SFinite μ]
    (T : (X → E) → (X → E)) (k : X → X → (E →L[ℝ] E)) (H : ℝ) where
  /-- Constant for the good-part `L²` bound. -/
  Cgood : ℝ
  /-- Constant for the measure of the exceptional set. -/
  Cset : ℝ
  /-- Bound for the `L¹` norm of the bad part relative to the input `L¹` norm. -/
  Cbad : ℝ
  hCgood : 0 ≤ Cgood
  hCset : 0 ≤ Cset
  hCbad : 0 ≤ Cbad
  hH : 0 ≤ H
  hk_meas_y : ∀ (z c : X), AEMeasurable (fun y : X => ENNReal.ofReal ‖k y z - k y c‖) μ
  hk_joint : ∀ c : X, AEMeasurable
    (fun p : X × X => ENNReal.ofReal ‖k p.1 p.2 - k p.1 c‖) (μ.prod μ)
  hT_repr : ∀ (f : X → E) (y : X), T f y = ∫ z, k y z (f z) ∂μ
  hT_meas : ∀ (f : X → E), Measurable f → Integrable f μ →
    AEMeasurable (fun y : X => ‖T f y‖) μ
  decomp : ∀ (Q : X → E), Measurable Q →
    (∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ) ≠ ⊤ → ∀ (lam : ℝ), 0 < lam →
      ∃ (g : X → E) (n : ℕ) (b : Fin n → X → E) (c : Fin n → X) (R : Fin n → ℝ)
        (Ebad : Set X),
        Measurable g ∧ MeasurableSet Ebad ∧
        AEMeasurable (fun y : X => ‖T g y‖) μ ∧
        (∀ᵐ y ∂μ, T Q y = T g y + T (fun z => ∑ i : Fin n, b i z) y) ∧
        (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ ≤
          ENNReal.ofReal (Cgood * lam) * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ) ∧
        (μ Ebad ≤ ENNReal.ofReal (Cset / lam) * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ) ∧
        (∀ i : Fin n, Measurable (b i) ∧ Integrable (b i) μ) ∧
        (∀ i : Fin n, ∫ z, b i z ∂μ = 0) ∧
        (∀ i : Fin n, ∀ᵐ z ∂μ, z ∉ closedBall (c i) (R i) → b i z = 0) ∧
        (∀ i j : Fin n, i ≠ j → ∀ z : X, b i z ≠ 0 → b j z = 0) ∧
        (∫⁻ z, ENNReal.ofReal ‖∑ i : Fin n, b i z‖ ∂μ ≤
          ENNReal.ofReal Cbad * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ) ∧
        (∀ i : Fin n, ∀ y : X, Integrable (fun z => k y z (b i z)) μ) ∧
        (∀ i : Fin n, ∀ z : X, z ∈ closedBall (c i) (R i) →
          ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖k y z - k y (c i)‖ ∂μ ≤ ENNReal.ofReal H)

/-- **Abstract kernel-side CZ endpoint theorem.** -/
theorem trkA2_weak11_of_kernelCZData {X E : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [MeasurableAdd₂ E]
    (μ : Measure X) [SFinite μ]
    (T : (X → E) → (X → E)) (k : X → X → (E →L[ℝ] E)) (H : ℝ)
    {A₂ : ℝ} (hL2 : trkA2_L2SqBound μ T A₂)
    (D : trkA2_KernelCZData μ T k H)
    (hpos : 0 < D.Cgood * A₂ ^ 2 + D.Cset + H * D.Cbad)
    (Q : X → E) (hQm : Measurable Q) {t : ℝ} (ht : 0 < t) :
    μ {y : X | t < ‖T Q y‖} ≤
      ENNReal.ofReal
          ((2 * (D.Cgood * A₂ ^ 2 + D.Cset + H * D.Cbad)) / t) *
        ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ := by
  classical
  let Dcz : trkA2_CZData μ T :=
    { Cgood := D.Cgood
      Cset := D.Cset
      Ctail := H * D.Cbad
      hCgood := D.hCgood
      hCset := D.hCset
      hCtail := mul_nonneg D.hH D.hCbad
      decomp := by
        intro Q hQm hL1 lam hlam
        obtain ⟨g, n, b, c, R, Ebad, hg_meas, hE_meas, hTg_ae, hTQ_eq, hg2,
          hEbad, hb_mi, hb_mean, hb_supp, hdisj, hbAll_L1, hkF_int, hHorm⟩ :=
          D.decomp Q hQm hL1 lam hlam
        let bAll : X → E := fun z => ∑ i : Fin n, b i z
        have hbAll_meas : Measurable bAll := by
          apply Finset.measurable_sum
          intro i _
          exact (hb_mi i).1
        have hbAll_int : Integrable bAll μ := by
          exact MeasureTheory.integrable_finsetSum Finset.univ
            (fun i _ => (hb_mi i).2)
        have hTbAll_ae : AEMeasurable (fun y : X => ‖T bAll y‖) μ :=
          D.hT_meas bAll hbAll_meas hbAll_int
        have hkT_ae : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            AEMeasurable (fun y : X => ‖∫ z, k y z (b i z) ∂μ‖) μ := by
          intro i _
          have h := D.hT_meas (b i) (hb_mi i).1 (hb_mi i).2
          have heq : (fun y : X => ‖∫ z, k y z (b i z) ∂μ‖) =
              fun y : X => ‖T (b i) y‖ := by
            funext y
            rw [D.hT_repr (b i) y]
          rw [heq]
          exact h
        have hkernel := trkA2_kernel_bad_tail_finset_disjoint μ k Finset.univ c R Ebad b H
          bAll hE_meas (fun z => by simp [bAll])
          (fun i _ j _ hij => hdisj i j hij)
          (fun i _ => (hb_mi i).2) (fun i _ => hb_mean i) (fun i _ => hb_supp i)
          (fun i _ => hkF_int i)
          (fun i _ z => D.hk_meas_y z (c i))
          (fun i _ => D.hk_joint (c i)) hkT_ae
          (fun i _ z hz => hHorm i z hz)
        have hkernel' : ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖∫ z, k y z (bAll z) ∂μ‖ ∂μ ≤
            ENNReal.ofReal H * ∫⁻ z, ENNReal.ofReal ‖bAll z‖ ∂μ := hkernel
        have htail_T : ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖T bAll y‖ ∂μ ≤
            ENNReal.ofReal H * ∫⁻ z, ENNReal.ofReal ‖bAll z‖ ∂μ := by
          have hfun : (fun y : X => ENNReal.ofReal ‖T bAll y‖) =
              fun y : X => ENNReal.ofReal ‖∫ z, k y z (bAll z) ∂μ‖ := by
            funext y
            rw [D.hT_repr bAll y]
          rw [hfun]
          exact hkernel'
        have htail_bound : ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖T bAll y‖ ∂μ ≤
            ENNReal.ofReal (H * D.Cbad) * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ := by
          calc ∫⁻ y in Ebadᶜ, ENNReal.ofReal ‖T bAll y‖ ∂μ
              ≤ ENNReal.ofReal H * ∫⁻ z, ENNReal.ofReal ‖bAll z‖ ∂μ := htail_T
            _ ≤ ENNReal.ofReal H *
                  (ENNReal.ofReal D.Cbad * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ) := by
                gcongr
            _ = ENNReal.ofReal (H * D.Cbad) * ∫⁻ x, ENNReal.ofReal ‖Q x‖ ∂μ := by
                rw [ENNReal.ofReal_mul D.hH, mul_assoc]
        refine ⟨g, bAll, Ebad, hg_meas, hbAll_meas, hE_meas, hTg_ae, hTbAll_ae, ?_,
          hg2, hEbad, htail_bound⟩
        simpa [bAll] using hTQ_eq }
  have h := trkA2_weak11_of_czData μ T hL2 Dcz hpos Q hQm ht
  simpa [Dcz] using h

end VPFPChaos.Tracking.A2
