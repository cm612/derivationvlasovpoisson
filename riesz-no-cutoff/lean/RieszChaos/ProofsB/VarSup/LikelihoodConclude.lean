module

public import RieszChaos.ProofsB.VarSup.LikelihoodCompact
public import RieszChaos.ProofsB.VarSup.LikelihoodReverse

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

/-- The forward and reverse likelihood cutoff bounds give equivalence of
vanishing event probabilities along arbitrary sequences of observation times. -/
theorem varSup_likelihood_conclude {I : Type*} [MetricSpace I] [CompactSpace I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → C(I, (Fin 0 → ℝ) × ℝ)}
    {Y : Ω' → C(I, (Fin 0 → ℝ) × ℝ)}
    (h : TendstoInDistribution X atTop Y μ ν)
    (t : ℕ → I) (p q : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    (hi : ∀ n K, 0 < K →
      q n ≤ K*p n + (1 - ∫ z, min (Real.exp (-((X n z) (t n)).2)) K ∂μ n) ∧
      p n ≤ K*q n + (1 - ∫ z, min (K*Real.exp (-((X n z) (t n)).2)) 1 ∂μ n))
    (hlim : ∀ a : I, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      1-ε < ∫ z, min (Real.exp (-((Y z) a).2)) K ∂ν) :
    Tendsto p atTop (𝓝 0) ↔ Tendsto q atTop (𝓝 0) := by
  have hexp : Continuous (fun x : ℝ => Real.exp (-x)) := Real.continuous_exp.comp continuous_neg
  constructor
  · intro hp'
    refine varSup_likelihood_compact h t p q hq (fun K x => min (Real.exp (-x)) K)
      (fun K hK => ⟨hexp.min continuous_const, K, ?_⟩)
      (fun n K hK => (hi n K hK).1) hlim hp'
    intro x
    rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le hK.le)]
    exact min_le_right _ _
  · intro hq'
    refine varSup_likelihood_compact h t q p hp (fun K x => min (K * Real.exp (-x)) 1)
      (fun K hK => ⟨(continuous_const.mul hexp).min continuous_const, 1, ?_⟩)
      (fun n K hK => (hi n K hK).2) ?_ hq'
    · intro x
      rw [Real.norm_of_nonneg (le_min (mul_nonneg hK.le (Real.exp_pos _).le) zero_le_one)]
      exact min_le_right _ _
    · intro a ε hε
      have heval : Continuous (fun w : C(I, (Fin 0 → ℝ) × ℝ) => (w a).2) :=
        continuous_snd.comp (continuous_eval_const a)
      exact varSup_likelihood_reverse (heval.measurable.comp_aemeasurable h.aemeasurable_limit) hε

end RieszChaos.ProofsB
