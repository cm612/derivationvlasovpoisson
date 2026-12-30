module

public import ChaosF.Gen.DensBasicE
public import RepulsiveChaos.Likelihood.Stop
public import ChaosF.Setting.Basic

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- A polynomial phase box can be imposed on all input marks with an
explicit exponential tail, including for the dominated coarse law. -/
theorem signed_phase_box (T pad Cf cf : ℝ) (hCf : 0 < Cf) (hcf : 0 < cf) :
    ∃ B : ℝ, 0 < B ∧ ∀ {f : ℝ → Phase → ℝ}, BaseData T pad Cf cf f →
      ∀ s∈Icc 0 T, ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (C : ℝ), 0 ≤ C →
      μ ≤ ENNReal.ofReal C • RepulsiveChaos.markLaw f s →
      ∀ (N : ℕ) (R : ℝ),
      let G := {Z : Fin N → Phase | ∀ i, ‖Z i‖ ≤ R}
      MeasurableSet G ∧ (Measure.pi fun _ : Fin N => μ) Gᶜ ≤
        ENNReal.ofReal ((N:ℝ)*C*B*Real.exp (-(cf/2)*R)) := by
  obtain ⟨B,hB,hBtail⟩ := dns_stop_mark_tail T pad Cf cf hCf hcf
  refine ⟨B,hB,?_⟩
  intro f hf s hs μ hμ C hC hdom N R
  let V := {z : Phase | R < ‖z‖}
  let G := {Z : Fin N → Phase | ∀ i, ‖Z i‖ ≤ R}
  let ν := Measure.pi fun _ : Fin N => μ
  have hV : MeasurableSet V := measurableSet_lt measurable_const continuous_norm.measurable
  have hG : MeasurableSet G := by
    have he : G = ⋂ i : Fin N, (fun Z : Fin N → Phase => Z i) ⁻¹' Vᶜ := by
      ext Z
      simp [G,V,not_lt]
    rw [he]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hV.compl
  have hcomp : Gᶜ = ⋃ i : Fin N, (fun Z : Fin N → Phase => Z i) ⁻¹' V := by
    ext Z
    simp [G,V,not_le]
  have htail : μ V ≤ ENNReal.ofReal (C*(B*Real.exp (-(cf/2)*R))) := by
    refine (hdom V).trans ?_
    rw [Measure.smul_apply,ENNReal.ofReal_mul hC]
    exact mul_le_mul_of_nonneg_left (hBtail f hf.toDensData s hs R) bot_le
  refine ⟨hG,?_⟩
  change ν Gᶜ ≤ _
  rw [hcomp]
  calc
    _ ≤ ∑ i : Fin N, ν ((fun Z : Fin N → Phase => Z i) ⁻¹' V) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal (C*(B*Real.exp (-(cf/2)*R))) :=
      Finset.sum_le_sum fun i _ => by
        rw [(measurePreserving_eval (fun _ : Fin N => μ) i).measure_preimage hV.nullMeasurableSet]
        exact htail
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

end ChaosF.S7
