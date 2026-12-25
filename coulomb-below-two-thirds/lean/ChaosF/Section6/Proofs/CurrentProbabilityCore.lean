module
public import ChaosF.Section6.Proofs.CurrentConfidence
public import ChaosF.Section2.LikelihoodDefs
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- Bad conditional mass is at most the inner exceptional probability
plus the coarse exceptional probability. No joint measurability of
the conditional bad-list predicate is needed for the upper bound. -/
theorem current_conditional_bad_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p bad : α→ℝ≥0∞) (Gh : Set α) (hGh : MeasurableSet Gh)
    (d : ℝ≥0∞) (hp : Measurable p) (hpint : ∫⁻ x,p x ∂μ=1)
    (hbad : ∀ x,bad x≤1) (hgood : ∀ x∈Gh,bad x≤d)
    (hcoarse : ∫⁻ x in Ghᶜ,p x ∂μ≤d) :
    (∫⁻ x,p x*bad x ∂μ)≤d+d := by
  have hbound (x : α) : p x*bad x≤d*p x+Ghᶜ.indicator p x := by
    by_cases hx : x∈Gh
    · rw [Set.indicator_of_notMem (show x∉Ghᶜ from fun h=>h hx),add_zero,mul_comm d]
      exact mul_le_mul_of_nonneg_left (hgood x hx) zero_le
    · rw [Set.indicator_of_mem (show x∈Ghᶜ from hx)]
      exact (mul_le_mul_of_nonneg_left (hbad x) zero_le).trans (by rw [mul_one]; exact le_add_self)
  refine (lintegral_mono hbound).trans ?_
  have hdp : Measurable (fun x=>d*p x) := measurable_const.mul hp
  calc
    _ = (∫⁻ x,d*p x ∂μ)+∫⁻ x,Ghᶜ.indicator p x ∂μ :=
      lintegral_add_left hdp _
    _ = d+(∫⁻ x in Ghᶜ,p x ∂μ) := by
      rw [lintegral_const_mul _ hp,hpint,mul_one,lintegral_indicator hGh.compl]
    _ ≤ _ := add_le_add le_rfl hcoarse

theorem current_sample_inter {N : ℕ} {μ : Measure (Config N)} (a : ℝ) (hp : 1≤likelihoodScale N)
    {G H : Set (Config N)} (hG : SampleGood (a+1) 1 μ G) (hH : SampleGood (a+1) 1 μ H) :
    SampleGood a 1 μ (G∩H) := by
  refine ⟨hG.1.inter hH.1,?_⟩
  rw [compl_inter,one_mul]
  have hadd : μ Gᶜ+μ Hᶜ≤ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N))+
      ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) := by
    simpa only [one_mul] using add_le_add hG.2 hH.2
  exact (measure_union_le _ _).trans (hadd.trans (current_two_exp hp))


end ChaosF.Proofs
