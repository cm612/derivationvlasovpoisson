module

public import RieszChaos.ProofsB.ZeroSub.ZsbTailPhys
public import RieszChaos.ProofsB.ZeroSub.ZsrPairing

/-! # Product-law change of variables for the singular tail -/
@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

variable {α T d : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}

theorem zsb_tail_comp {μ ν : Measure Phase} [SFinite μ] {φ : Phase → Phase}
    {u v : Phase → ℝ} {q M : ℝ} {Q : Phase → Phase → ℝ}
    (hp : MeasurePreserving φ μ ν) (he : ∀ z, v (φ z) = u z)
    (hm : Measurable (Function.uncurry Q))
    (hi : Integrable (fun p : Phase × Phase => v p.1 ^ q * v p.2 ^ q * |Q p.1 p.2|) (ν.prod ν))
    (hj : (∫ p : Phase × Phase, v p.1 ^ q * v p.2 ^ q * |Q p.1 p.2| ∂ν.prod ν) ≤ M) :
    Measurable (fun p : Phase × Phase => Q (φ p.1) (φ p.2)) ∧
    Integrable (fun p : Phase × Phase => u p.1 ^ q * u p.2 ^ q * |Q (φ p.1) (φ p.2)|)
      (μ.prod μ) ∧
    (∫ p : Phase × Phase, u p.1 ^ q * u p.2 ^ q * |Q (φ p.1) (φ p.2)| ∂μ.prod μ) ≤ M := by
  have hpp := hp.prod hp
  refine ⟨hm.comp hpp.measurable, ?_, ?_⟩
  · simpa only [Function.comp_def, Prod.map_apply', he] using hpp.integrable_comp_of_integrable hi
  · simpa only [Prod.map_apply', he] using (zsb_mp_integral hpp hi).trans_le hj

#print axioms zsb_tail_comp

theorem zsb_tail_back (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (D : LinearisedData α T f) (hχ : SmoothCutoff χ) (hd : d ≤ 2-α)
    {l : ℝ} (hl : 0 < l) (hu : l < 1/8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ n, 1 ≤ n → ∀ t ∈ profileTimeInterval T,
      let u := zsbF hα hf g n
      let μ := vlasovMeasure u 0
      let Q := fun z y => pulledBackKernel α u D.Φ t z y -
        regularisedPulledBackKernel α χ R u D.Φ t z y
      let k := fun p : Phase × Phase => (u 0 p.1)^(-(2*l)) * (u 0 p.2)^(-(2*l)) * |Q p.1 p.2|
      Measurable (Function.uncurry Q) ∧ Integrable k (μ.prod μ) ∧
        (∫ p, k p ∂μ.prod μ) ≤ C * R^(1+d) := by
  have H : ZsbFamily α T f (zsbF hα hf g) (rieszField α f) := zsb_family hα hf hg
  obtain ⟨C,hC,hc⟩ := zsb_tail_phys hα hχ hd H (fun _ hn => zsb_slice hα hf hg hn) hl hu
  refine ⟨C,hC,fun R hR hR' n hn t ht => ?_⟩
  have h0 := FlatM4.pr_zero_mem_interval hf
  haveI : IsProbabilityMeasure (vlasovMeasure (zsbF hα hf g n) 0) :=
    zer_oneParticle_isProb _ (H.prob n 0 h0)
  have hp := zsb_push hα hf D.frame.characteristics hg n h0 ht
  obtain ⟨hi,hj⟩ := hc R hR hR' n hn t ht
  have hm := zsb_diff_measurable hχ hR (zsb_slice hα hf hg hn) ht (H.score_meas n hn t ht)
  have he : ∀ z, zsbF hα hf g n t (D.Φ t 0 z) = zsbF hα hf g n 0 z := zsb_row_eq hα hf D.frame.characteristics g (zovEta n) ht
  unfold pulledBackKernel regularisedPulledBackKernel
  exact zsb_tail_comp (q := -(2*l)) (Q := fun z w =>
    linearisedKernel α (zsbF hα hf g n) t z w -
      regularisedLinearisedKernel α χ R (zsbF hα hf g n) t z w) hp he hm hi hj

theorem zsb_tail_pairing {μ : Measure Phase} [SFinite μ]
    {P Q : Phase → Phase → ℝ} {w : Phase → ℝ} {A B : ℝ}
    (hPQ : AEStronglyMeasurable (fun p : Phase × Phase => P p.1 p.2 * Q p.1 p.2)
      (μ.prod μ))
    (hQ : Integrable (fun p : Phase × Phase => w p.1 * w p.2 * |Q p.1 p.2|) (μ.prod μ))
    (hQt : (∫ p : Phase × Phase, w p.1 * w p.2 * |Q p.1 p.2| ∂μ.prod μ) ≤ B)
    (hA : 0 ≤ A) (hP : ∀ z y, |P z y| ≤ A * w z * w y) :
    Integrable (fun p : Phase × Phase => P p.1 p.2 * Q p.1 p.2) (μ.prod μ) ∧
    |kernelPairing μ P Q| ≤ A * B := by
  refine ⟨(hQ.const_mul A).mono' hPQ (ae_of_all _ fun p => ?_),
    zsr_kernelPairing_le hPQ hQ hQt hA hP⟩
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hP p.1 p.2) (abs_nonneg _)

#print axioms zsb_tail_back
#print axioms zsb_tail_pairing

end RieszChaos.ProofsB
