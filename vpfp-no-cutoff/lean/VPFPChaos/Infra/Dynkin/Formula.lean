module

public import VPFPChaos.Infra.Dynkin.FormulaDyn

/-!
# The killed Dynkin formula (D9) for finite initial measures

The blueprint statement `dynkin_killed` for a finite initial measure `ν`. It is obtained from the
probability case `dynkin_killed_prob` by normalising `ν`: all integrals scale linearly in the
measure, and the a.e. properties of a stopped system are invariant under positive rescaling.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open Classical

variable {U : Type*} [MeasurableSpace U]

/-- Scaling the initial measure scales the product with the Wiener measure. -/
theorem Pr_smul_left {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (a : ℝ≥0∞)
    (μ : Measure U) {N : ℕ} : Pr (a • μ) (N := N) W = a • Pr μ (N := N) W := by
  have := hW.isProbabilityMeasure
  exact Measure.prod_smul_left a

/-- Rescaling the initial measure keeps a stopped system (its properties are a.e. statements,
and `Pr (a • ν) W = a • Pr ν W`). -/
theorem stoppedSys_smul {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M) (a : ℝ≥0∞) :
    StoppedSys hk σ (a • ν) W ζ Z b C M :=
  { hS with
    position := by
      rw [Pr_smul_left hW a ν]
      exact Measure.ae_smul_measure hS.position a
    velocity := by
      rw [Pr_smul_left hW a ν]
      exact Measure.ae_smul_measure hS.velocity a }

/-- The killed Dynkin formula (blueprint D9), for a finite initial measure and `0 ≤ σ`. -/
theorem dynkin_killed {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ}
    {A : ℝ≥0 → Samp U N → ℝ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ}
    (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ)
    (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t)
    {G : Samp U N → ℝ} (hG : Measurable[filt s] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr ν W)
        - ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W)
      = ∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ), (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
          (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0)) ∂(Pr ν W) := by
  have hW' := hW
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  · have h0 : ν Set.univ ≠ 0 := fun h => hν0 (Measure.measure_univ_eq_zero.1 h)
    have htop : ν Set.univ ≠ ∞ := measure_ne_top ν _
    set a : ℝ≥0∞ := ν Set.univ with ha
    have hsc : a • ((a⁻¹) • ν) = ν := by
      rw [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
    have hprob : IsProbabilityMeasure ((a⁻¹) • ν) :=
      ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]⟩
    have hS' : StoppedSys hk σ ((a⁻¹) • ν) W ζ Z b C M := stoppedSys_smul hW hS _
    have key := dynkin_killed_prob hW hS' hσ hc hψ hst hG hB
    have hP : (Pr ν W : Measure (Samp U N)) = a • (Pr ((a⁻¹) • ν) W : Measure (Samp U N)) := by
      have := Pr_smul_left (N := N) hW a ((a⁻¹) • ν)
      rw [hsc] at this
      exact this
    rw [hP]
    simp only [integral_smul_measure]
    rw [← smul_sub, key]

end VPFPChaos.Dynkin
