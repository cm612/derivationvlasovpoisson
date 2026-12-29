module

public import RieszChaos.ProofsB.VarSup.CylinderContinuity
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace RieszChaos.ProofsB

/-- Finitely many coordinate sequences converging in measure share a subsequence
converging almost everywhere in each coordinate. -/
lemma varSup_cylinder_finite_subseq {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℕ → ι → Ω → ℝ} {G : ι → Ω → ℝ}
    (h : ∀ i, TendstoInMeasure μ (fun n => F n i) atTop (G i)) (s : Finset ι) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, ∀ᵐ z ∂μ,
      Tendsto (fun n => F (φ n) i z) atTop (𝓝 (G i z)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id, strictMono_id, by simp⟩
  | insert i s hi ih =>
    obtain ⟨φ, hφ, hφs⟩ := ih
    obtain ⟨ψ, hψ, hψi⟩ := ((h i).comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hψi
    · exact (hφs j hj).mono fun z hz => hz.comp hψ.tendsto_atTop

/-- Equality of finite coordinate laws is preserved under limits of the
directions, including under an absolutely continuous change of measure. -/
theorem varSup_cylinder_extend {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) (hac : ν ≪ μ) (U : H →L[ℝ] H)
    {d : ℕ} (a : ℕ → Fin d → H) (x : Fin d → H)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (x i)))
    (he : ∀ n, ν.map (fun z => WithLp.toLp 2 (fun i => W (U (a n i)) z)) =
      μ.map (fun z => WithLp.toLp 2 (fun i => W (a n i) z))) :
    ν.map (fun z => WithLp.toLp 2 (fun i => W (U (x i)) z)) =
      μ.map (fun z => WithLp.toLp 2 (fun i => W (x i) z)) := by
  let b (n : ℕ) : Fin d ⊕ Fin d → H := Sum.elim (fun i => U (a n i)) (a n)
  let y : Fin d ⊕ Fin d → H := Sum.elim (fun i => U (x i)) x
  have hb (i : Fin d ⊕ Fin d) : Tendsto (fun n => b n i) atTop (𝓝 (y i)) := by
    cases i with
    | inl i => exact (U.continuous.tendsto _).comp (ha i)
    | inr i => exact ha i
  obtain ⟨φ, _, hφ⟩ := varSup_cylinder_finite_subseq
    (μ := μ) (F := fun n i => W (b n i)) (G := fun i => W (y i))
    (fun i => varSup_cylinder_continuity hW (hb i)) Finset.univ
  have hAll : ∀ᵐ z ∂μ, ∀ i, Tendsto (fun n => W (b (φ n) i) z) atTop (𝓝 (W (y i) z)) :=
    ae_all_iff.mpr fun i => hφ i (Finset.mem_univ i)
  let E := EuclideanSpace ℝ (Fin d)
  let L (n : ℕ) (z : Ω) : E := WithLp.toLp 2 (fun i => W (U (a (φ n) i)) z)
  let R (n : ℕ) (z : Ω) : E := WithLp.toLp 2 (fun i => W (a (φ n) i) z)
  let l (z : Ω) : E := WithLp.toLp 2 (fun i => W (U (x i)) z)
  let r (z : Ω) : E := WithLp.toLp 2 (fun i => W (x i) z)
  have hTo : Continuous (fun u : Fin d → ℝ => (WithLp.toLp 2 u : E)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)
  have hl : ∀ᵐ z ∂ν, Tendsto (fun n => L n z) atTop (𝓝 (l z)) := hac.ae_le (hAll.mono
    fun z hz => (hTo.tendsto _).comp (tendsto_pi_nhds.mpr
      (fun i => hz (Sum.inl i))))
  have hr : ∀ᵐ z ∂μ, Tendsto (fun n => R n z) atTop (𝓝 (r z)) := hAll.mono
    fun z hz => (hTo.tendsto _).comp (tendsto_pi_nhds.mpr
      (fun i => hz (Sum.inr i)))
  have hLdist := tendstoInDistribution_of_ae_tendsto
    (fun n => (hW.measurable_joint (fun i => U (a (φ n) i))).aemeasurable)
    (hW.measurable_joint (fun i => U (x i))).aemeasurable hl
  have hRdist := tendstoInDistribution_of_ae_tendsto
    (fun n => (hW.measurable_joint (a (φ n))).aemeasurable)
    (hW.measurable_joint x).aemeasurable hr
  have heq (n : ℕ) : (ν.map (L n)).toProbabilityMeasure = (μ.map (R n)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (he (φ n))
  have hLt := hLdist.tendsto
  change Tendsto (fun n => (ν.map (L n)).toProbabilityMeasure) atTop
    (𝓝 (ν.map l).toProbabilityMeasure) at hLt
  simp_rw [heq] at hLt
  have h := tendsto_nhds_unique hLt hRdist.tendsto
  exact congrArg (fun M : ProbabilityMeasure E => (M : Measure E)) h

end RieszChaos.ProofsB
