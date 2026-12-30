module

public import RieszChaos.ProofsB.VarSup.LikelihoodTests
public import Mathlib.Topology.Sequences

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

/-- Pointwise availability of likelihood cutoffs at every limiting time
suffices for the bound along any sequence of observation times in a compact space. -/
theorem varSup_likelihood_compact {I : Type*} [MetricSpace I] [CompactSpace I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → C(I, (Fin 0 → ℝ) × ℝ)}
    {Y : Ω' → C(I, (Fin 0 → ℝ) × ℝ)}
    (h : TendstoInDistribution X atTop Y μ ν)
    (t : ℕ → I) (p q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n)
    (g : ℝ → ℝ → ℝ)
    (hg : ∀ K : ℝ, 0 < K → Continuous (g K) ∧ ∃ M : ℝ, ∀ x, ‖g K x‖ ≤ M)
    (hi : ∀ n K, 0 < K → q n ≤ K*p n + (1 - ∫ z, g K ((X n z) (t n)).2 ∂μ n))
    (hlim : ∀ a : I, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      1-ε < ∫ z, g K ((Y z) a).2 ∂ν)
    (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (hq _)]
  by_contra hn
  have hfreq : ∃ᶠ n in atTop, δ ≤ q n := by
    simpa only [Filter.Frequently, not_le] using hn
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨a, ψ, hψ, ht'⟩ := CompactSpace.tendsto_subseq (t ∘ φ)
  let ι (n : ℕ) := φ (ψ n)
  have hι : Tendsto ι atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hsub : TendstoInDistribution (fun n => X (ι n)) atTop Y (fun n => μ (ι n)) ν :=
    ⟨fun n => h.forall_aemeasurable (ι n), h.aemeasurable_limit, h.tendsto.comp hι⟩
  obtain ⟨K, hK, hcut⟩ := hlim a δ hδ
  obtain ⟨hgc, M, hM⟩ := hg K hK
  have htest := varSup_likelihood_tests hsub (fun n => t (ι n)) a ht' (g K) hgc M hM
  have hbound_lim : Tendsto
      (fun n => K * p (ι n) + (1 - ∫ z, g K ((X (ι n) z) (t (ι n))).2 ∂μ (ι n)))
      atTop (𝓝 (1 - ∫ z, g K ((Y z) a).2 ∂ν)) := by
    simpa only [Function.comp_apply, mul_zero, zero_add] using
      ((tendsto_const_nhds (x := K)).mul (hp.comp hι)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).sub htest)
  have hle : δ ≤ 1 - ∫ z, g K ((Y z) a).2 ∂ν :=
    ge_of_tendsto' hbound_lim fun n => (hbad (ψ n)).trans (hi (ι n) K hK)
  linarith

end RieszChaos.ProofsB
