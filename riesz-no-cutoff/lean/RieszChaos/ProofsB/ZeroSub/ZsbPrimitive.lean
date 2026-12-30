module

public import RieszChaos.ProofsB.ZeroSub.ZsbTimeWeight
public import RieszChaos.ProofsB.ZeroSub.ZsbFrame

/-! # From the limiting flat visit estimate to a primitive bound -/
@[expose] public section

open MeasureTheory Set Filter Function RieszChaos.FlatM4
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {α β T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

def ZsbVisits (β T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a ∈ profileTimeInterval T, ∀ b ∈ profileTimeInterval T,
    a ≤ b → ∀ x : Phase,
    (∫⁻ y, (∫⁻ s in Icc a b, varSupFrameKernel β T Φ s y x) ^ 2 ∂vlasovMeasure f 0) ≤
      C * ENNReal.ofReal (b-a)

theorem zsb_primitive_bound (hf : FlatProfile α T f) (hv : ZsbVisits β T f Φ) :
    let μ := vlasovMeasure f 0
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ → VarSupOp μ) (K : ℝ → Phase → Phase → ℝ),
      ContinuousOn A (profileTimeInterval T) →
      Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2) →
      (∀ s ∈ profileTimeInterval T, RepresentsIntegralOperator (K s) (A s)) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ s ∈ profileTimeInterval T, ∀ x y,
        ‖K s x y‖ₑ ≤ ENNReal.ofReal (B * flatWeight f 0 x) * varSupFrameKernel β T Φ s y x) →
      ∀ a ∈ profileTimeInterval T, ∀ b ∈ profileTimeInterval T, a ≤ b →
        ∃ h : IsHilbertSchmidt (∫ s in a..b, A s),
          hsNorm _ h ≤ C * B * Real.sqrt (b-a) := by
  intro μ
  haveI : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure_zero
  obtain ⟨D,hD,hv⟩ := hv
  obtain ⟨M,hM,hm⟩ := flat_weight_sq_mu_bound hf
  refine ⟨Real.sqrt M * Real.sqrt D.toReal, by positivity,
    fun A K ha hk hr B hB hd a hs b ht hab => ?_⟩
  have hsub : Icc a b ⊆ profileTimeInterval T := fun _ hr =>
    ⟨hs.1.trans hr.1,hr.2.trans ht.2⟩
  have hw := fun x => (flatWeight_pos f 0 x (hf.nonnegative 0 (pr_zero_mem_interval hf) x)).le
  have hG := zsb_time_weight (W := varSupFrameKernel β T Φ) hk hB hw hm
    (fun s h => hd s (hsub h)) (ENNReal.mul_lt_top hD ENNReal.ofReal_lt_top) (hv a hs b ht hab)
  obtain ⟨h,hh⟩ := zsb_time_hs hab (by positivity) A K (ha.mono hsub) hk
    (fun s h => hr s (hsub h)) hG
  refine ⟨h,hh.trans (le_of_eq ?_)⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    Real.sqrt_mul (mul_nonneg (sq_nonneg _) hM), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hB, Real.sqrt_mul ENNReal.toReal_nonneg]
  ring

#print axioms zsb_primitive_bound

end RieszChaos.ProofsB
