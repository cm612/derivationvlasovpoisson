module

public import RieszChaos.ProofsB.UniformPulledBack
public import RieszChaos.ProofsB.UniformSchurIntegrable
public import RieszChaos.ProofsB.JointMeasurable

/-!
# Joint time–space integrability of the pulled-back kernel

Combines the uniform Schur bounds (`UniformPulledBack`), joint measurability
(`JointMeasurable`) and the uniform-Schur integrability lemma
(`UniformSchurIntegrable`) to discharge `ShellJointIntegrability` from
`BaseProfile`, `IsRieszExponent` and the Vlasov frame alone.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Time–space integrability of `pulledBackKernel(s,z,z') f(z') g(z)` on
`(uIoc a b) × (μ₀ × μ₀)` for `a ≤ b` in the profile interval. -/
theorem pulledBackKernel_jointIntegrable (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T)
    (f' g' : Lp ℝ 2 (vlasovMeasure f 0)) :
    Integrable (fun q : ℝ × (Phase × Phase) =>
      pulledBackKernel α f Φ q.1 q.2.1 q.2.2 *
        (f' : Phase → ℝ) q.2.2 * (g' : Phase → ℝ) q.2.1)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  obtain ⟨C, hCfin, hbound⟩ := pulledBackKernel_uniform_schur hbase.toC2 hα hframe
  have hsub : Set.Icc a b ⊆ profileTimeInterval T := by
    intro s hs
    exact ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  have hKm : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => pulledBackKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    aeStronglyMeasurable_pulledBackKernel_joint hbase hα hframe ha hb
  have hKm_s : ∀ s ∈ Set.Icc a b,
      Measurable (Function.uncurry (pulledBackKernel α f Φ s)) := by
    intro s hs
    have hΦ : Measurable (Φ s 0) :=
      (hframe.pushes_measure s (hsub hs)).measurable
    exact pr_uncurry_comp_measurable (K := linearisedKernel α f s)
      (pr_linK_measurable hbase (hsub hs)) hΦ
  have hrow : ∀ s ∈ Set.Icc a b, ∀ᵐ z ∂(vlasovMeasure f 0),
      ∫⁻ z', ‖pulledBackKernel α f Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤
        (C.toNNReal : ℝ≥0∞) := by
    intro s hs
    filter_upwards with z
    have h := (hbound s (hsub hs) z).1
    rwa [← ENNReal.coe_toNNReal hCfin.ne] at h
  have hcol : ∀ s ∈ Set.Icc a b, ∀ᵐ z' ∂(vlasovMeasure f 0),
      ∫⁻ z, ‖pulledBackKernel α f Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤
        (C.toNNReal : ℝ≥0∞) := by
    intro s hs
    filter_upwards with z'
    have h := (hbound s (hsub hs) (0 : Phase)).2 z'
    rwa [← ENNReal.coe_toNNReal hCfin.ne] at h
  exact integrable_time_schur_mul (K := fun s => pulledBackKernel α f Φ s)
    (μ := vlasovMeasure f 0) hab hKm hKm_s hrow hcol f' g'

end RieszChaos.ProofsB
