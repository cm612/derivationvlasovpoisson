module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory
open scoped Topology

/-- Weak convergence after scaling by the square root of the retained fraction.
When the retained count stays bounded on a subsequence, the scaling limit is zero. -/
theorem varSup_fraction_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : ℕ → ProbabilityMeasure E} {η : ProbabilityMeasure E} (h : Tendsto ν atTop (𝓝 η))
    {N k : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {p : ℝ} (hp : Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun n => (ν (k n)).map (fun x => Real.sqrt ((k n : ℝ) / (N n : ℝ)) • x))
      atTop (𝓝 (η.map (fun x => Real.sqrt p • x))) := by
  have hscale {ρ : ℕ → ProbabilityMeasure E} {ρ₀ : ProbabilityMeasure E}
      {a : ℕ → ℝ} {a₀ : ℝ} (hρ : Tendsto ρ atTop (𝓝 ρ₀))
      (ha : Tendsto a atTop (𝓝 a₀)) :
      Tendsto (fun n => (ρ n).map (fun x => a n • x)) atTop (𝓝 (ρ₀.map (fun x => a₀ • x))) := by
    let G (x : ℝ × E) : E := x.1 • x.2
    have hG : Continuous G := by unfold G; fun_prop
    have hmap (r : ℝ) (q : ProbabilityMeasure E) :
        ((diracProba r).prod q).map G = q.map (fun x => r • x) := by
      apply ProbabilityMeasure.toMeasure_injective
      change ((Measure.dirac r).prod q.toMeasure).map G = q.toMeasure.map (fun x => r • x)
      rw [Measure.dirac_prod, Measure.map_map hG.measurable (by fun_prop)]
      rfl
    have hdir : Tendsto (fun n => diracProba (a n)) atTop (𝓝 (diracProba a₀)) :=
      continuous_diracProba.continuousAt.tendsto.comp ha
    have hprod : Tendsto (fun n => (diracProba (a n)).prod (ρ n)) atTop
        (𝓝 ((diracProba a₀).prod ρ₀)) :=
      ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hdir.prodMk_nhds hρ)
    simpa only [hmap] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod hG
  have hroot : Tendsto (fun n => Real.sqrt ((k n : ℝ) / (N n : ℝ))) atTop (𝓝 (Real.sqrt p)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hp
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  by_cases hk : Tendsto (k ∘ ns) atTop atTop
  · exact ⟨id, hscale (h.comp hk) (hroot.comp hns)⟩
  · rw [tendsto_atTop, not_forall] at hk
    obtain ⟨M, hM⟩ := hk
    have hf : ∃ᶠ n in atTop, ∃ j ∈ Finset.range M, k (ns n) = j := by
      have hfreq : ∃ᶠ n in atTop, ¬ M ≤ k (ns n) := by
        simpa only [Filter.Frequently, not_not, Function.comp_apply] using hM
      refine hfreq.mono fun n hn => ?_
      exact ⟨k (ns n), Finset.mem_range.mpr (lt_of_not_ge hn), rfl⟩
    obtain ⟨j, _, hj⟩ := (Finset.frequently_exists _).mp hf
    obtain ⟨ms, hms, hconst⟩ := exists_seq_forall_of_frequently hj
    have hidx := hns.comp hms
    have hzero : Tendsto (fun n => (k (ns (ms n)) : ℝ) / (N (ns (ms n)) : ℝ))
        atTop (𝓝 0) := by
      simp_rw [hconst]
      exact (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)).comp (hN.comp hidx)
    have hpzero : p = 0 := tendsto_nhds_unique (hp.comp hidx) hzero
    have hmapzero (q : ProbabilityMeasure E) :
        q.map (fun x => Real.sqrt p • x) = diracProba (0 : E) := by
      subst p
      apply ProbabilityMeasure.toMeasure_injective
      change q.toMeasure.map (fun x => Real.sqrt 0 • x) = Measure.dirac 0
      simp [Measure.map_const, MeasureTheory.measure_univ]
    refine ⟨ms, ?_⟩
    simpa only [Function.comp_apply, hconst, hmapzero] using
      (hscale (ρ := fun _ => ν j) tendsto_const_nhds (hroot.comp hidx))

end RieszChaos.ProofsB
