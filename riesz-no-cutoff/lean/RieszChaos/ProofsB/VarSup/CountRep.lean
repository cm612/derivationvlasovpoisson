module

public import RieszChaos.ProofsB.VarSup.Integrate
public import RieszChaos.ProofsB.VarSup.Joint
public import RieszChaos.ProofsB.VarSup.SumHS

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- Counting-measure integration identifies the kernel series with the
operator-norm series that it represents. -/
theorem varSup_count_rep {μ : Measure Phase} [IsProbabilityMeasure μ]
    (A : ℕ → VarSupOp μ) (K : ℕ → Phase → Phase → ℝ)
    (ha : Summable (fun n => ‖A n‖)) (hr : ∀ n, RepresentsIntegralOperator (K n) (A n))
    (hm : ∀ n, Measurable (Function.uncurry (K n))) (G : Phase → Phase → ℝ≥0∞)
    (hg : Measurable (Function.uncurry G))
    (hfin : (∫⁻ p : Phase × Phase, G p.1 p.2 ^ 2 ∂μ.prod μ) < ⊤)
    (hle : ∀ x z, (∑' n, ‖K n x z‖ₑ) ≤ G x z) :
    RepresentsIntegralOperator (fun x z => ∑' n, K n x z) (∑' n, A n) := by
  let ν : Measure ℕ := Measure.count
  have hA : Integrable A ν := integrable_count_iff.mpr ha
  have hAeq : (∫ n, A n ∂ν) = ∑' n, A n := by
    rw [integral_countable hA]
    simp [ν, count_real_singleton]
  have hGfin : ∀ᵐ p : Phase × Phase ∂μ.prod μ, G p.1 p.2 < ⊤ :=
    (ae_lt_top (hg.pow_const 2) hfin.ne).mono fun _ h =>
      (ENNReal.pow_lt_top_iff.mp h).resolve_right (by decide)
  have hGHS : IsHilbertSchmidtKernel μ (fun x z => (G x z).toReal) := by
    refine (memLp_two_iff_integrable_sq hg.ennreal_toReal.aestronglyMeasurable).mpr ?_
    have hi := integrable_toReal_of_lintegral_ne_top (μ := μ.prod μ) (hg.pow_const 2).aemeasurable hfin.ne
    simpa only [ENNReal.toReal_pow] using hi
  have he : (fun p : Phase × Phase => ∫ n, K n p.1 p.2 ∂ν) =ᵐ[μ.prod μ]
      (fun p : Phase × Phase => ∑' n, K n p.1 p.2) := by
    filter_upwards [hGfin] with p hp
    have hf : Integrable (fun n => K n p.1 p.2) ν :=
      integrable_count_iff.mpr ((tsum_eNorm_ne_top_iff_summable_norm).mp
        ((hle p.1 p.2).trans_lt hp).ne)
    rw [integral_countable hf]
    simp [ν, count_real_singleton]
  have hKHS : IsHilbertSchmidtKernel μ (fun x z => ∫ n, K n x z ∂ν) :=
    (memLp_congr_ae he).mpr (varSup_sum_HS μ K hm G hg hfin hle).2
  have hjm : Measurable (fun p : ℕ × Phase × Phase => K p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right hm
  have hcount (x z : Phase) : (∫⁻ n, ‖K n x z‖ₑ ∂ν) ≤ G x z := by
    rw [show ν = Measure.count from rfl, lintegral_count]
    exact hle x z
  have H := varSup_integral_rep ν A K hA (Filter.Eventually.of_forall hr)
    (varSup_joint ν K hjm G hg hcount hGfin (Or.inr hGHS)) (Or.inr hKHS)
  rw [hAeq] at H
  intro f
  filter_upwards [H f, Measure.ae_ae_of_ae_prod he] with x hx hex
  refine hx.trans (integral_congr_ae ?_)
  exact hex.mono (fun z hz => congrArg (fun k : ℝ => k * f z) hz)

end RieszChaos.ProofsB
