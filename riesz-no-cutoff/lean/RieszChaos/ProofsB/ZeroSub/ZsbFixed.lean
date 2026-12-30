module

public import RieszChaos.ProofsB.ZeroSub.ZsbArray
public import RieszChaos.ProofsB.ZeroSub.ZsbWeight
public import RieszChaos.ProofsB.ZeroSub.ZsrDataFixed

/-! # Uniform fixed-cutoff bounds for the whole array -/
@[expose] public section

open MeasureTheory Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

attribute [local instance] zsb_pair_smul

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ} {χ : ℝ → ℝ}
  {D : LinearisedData α T f} {F : ℕ → ℝ → Phase → ℝ}

def ZsbFixed {D : LinearisedData α T f} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (P : ZsbArray D F χ) : Prop :=
  (∀ R : ℝ, ∀ hR : 0 < R, ∀ l : ℝ, 0 < l → l < 1/8 →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ hN : 1 ≤ N,
          ContinuousOn
            (fun p : (ℝ × ℝ) × (Phase × Phase) => (P R hR N hN).P p.1.1 p.1.2 p.2.1 p.2.2)
            ((profileTimeInterval T ×ˢ profileTimeInterval T) ×ˢ Set.univ) ∧ ∀ s ∈ profileTimeInterval T,
          ∀ t ∈ profileTimeInterval T,
          let K := (P R hR N hN).P s t
          let J := fun p : Phase × Phase => derivWithin
            (fun u => (P R hR N hN).P s u p.1 p.2) (profileTimeInterval T) t
          ContDiff ℝ 1 (Function.uncurry K) ∧ ContDiff ℝ 1 J ∧ ∀ z w,
          DifferentiableWithinAt ℝ (fun u => (P R hR N hN).P u t z w)
            (profileTimeInterval T) s ∧
          DifferentiableWithinAt ℝ (fun u => (P R hR N hN).P s u z w)
            (profileTimeInterval T) t ∧
          |K z w| + ‖fderiv ℝ (Function.uncurry K) (z,w)‖ +
            |J (z,w)| + ‖fderiv ℝ J (z,w)‖ ≤
            C * (F N 0 z)^(-(2*l)) * (F N 0 w)^(-(2*l)))

def ZsbSmall {D : LinearisedData α T f} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (P : ZsbArray D F χ) : Prop :=
  (∀ d : ℝ, 0 < d → d ≤ 2 - α → d < 1/2 → ∀ l : ℝ, 0 < l → l < 1/8 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 →
      ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ processTimeInterval T,
      ∀ t ∈ processTimeInterval T, s ≤ t → ∀ z w,
      |(P R hR N hN).P s t z w| ≤ C * R^(-1+d) *
        (F N 0 z)^(-(2*l)) * (F N 0 w)^(-(2*l))) ∧
  ∀ d : ℝ, 0 < d → d ≤ 2 - α → d < 1/2 →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 →
          ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ processTimeInterval T,
          ∀ t ∈ processTimeInterval T, s ≤ t →
          let μ := vlasovMeasure (F N) 0
          Integrable (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2 *
            (pulledBackKernel α (F N) D.Φ s p.1 p.2 -
              regularisedPulledBackKernel α χ R (F N) D.Φ s p.1 p.2)) (μ.prod μ) ∧
          |kernelPairing (vlasovMeasure (F N) 0) ((P R hR N hN).P s t)
            (fun z w => pulledBackKernel α (F N) D.Φ s z w -
              regularisedPulledBackKernel α χ R (F N) D.Φ s z w)| ≤ C * R^(2*d)


theorem zsb_array_fixed (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (hχ : SmoothCutoff χ)
    {P : ZsbArray D (zsbF hα hf g) χ} (hP : ZsbRealisation P) : ZsbFixed P := by
  intro R hR l hl hu
  have H := zsb_family hα hf hg
  obtain ⟨A,hA,ha⟩ := zsb_gen_jets hα hf hg D.frame.characteristics hχ hR hl hu
  obtain ⟨W,hW,hw⟩ := zsb_weight_norm H hl hu
  refine ⟨zsrFixedConstant A W (T+2), zsr_fixedConstant_nonneg hA hW
    (by linarith [H.hT]), fun n hn => ?_⟩
  obtain ⟨hc,hprob,hT,hK,hk⟩ := hP R hR n hn
  have h0 := FlatM4.pr_zero_mem_interval hf
  obtain ⟨hi,hb⟩ := hw n hn 0 h0
  refine zsr_backwardData_fixed hT hK (P R hR n hn) hc hk hA hW hi
    (fun z => Real.rpow_nonneg ((H.trans n hn).positive 0 h0 z).le _) hb ?_ ?_
  · exact fun t ht p => (le_add_of_nonneg_right (norm_nonneg _)).trans (ha n hn t ht p)
  · exact fun t ht p => (le_add_of_nonneg_left (abs_nonneg _)).trans (ha n hn t ht p)

theorem zsb_regular_of_small {P : ZsbArray D F χ} (h : ZsbFixed P) (hs : ZsbSmall P) :
    ZsbRegular P := by
  refine ⟨fun R hR n hn => ?_, fun R hR l hl hu => ?_, hs⟩
  · obtain ⟨_,_,hk⟩ := h R hR (1/16) (by norm_num) (by norm_num)
    exact (hk n hn).1
  · obtain ⟨C,hC,hk⟩ := h R hR l hl hu
    exact ⟨C,hC,fun n hn => (hk n hn).2⟩

#print axioms zsb_array_fixed
#print axioms zsb_regular_of_small

end RieszChaos.ProofsB
