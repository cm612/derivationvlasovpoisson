module

public import VPFPChaos.Forward.Dominate
public import VPFPChaos.Stops.Repulsion

/-! E7: the surviving law has full mass in the repulsive case. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

variable (I : Interaction)

/-- The one-time surviving law is a probability measure in the repulsive case. -/
theorem survLaw_probability_repulsion (hε : I.ε = 1) {N : ℕ}
    (μ : Measure (Config N)) [IsProbabilityMeasure μ] (hμ : μ (collisionFree I.geom N)ᶜ = 0)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) :
    IsProbabilityMeasure (survLaw I μ W t) := by
  haveI := hW.isProbabilityMeasure
  let P := μ.prod (Measure.pi fun _ : Fin N => W)
  let S := {p : FullPaths N | (t : ℝ≥0∞) < lifetime I p.2 p.1}
  have hS := survival_nullMeasurable I μ W hW t
  obtain ⟨E,hSE,hEm,hES⟩ := hS.exists_measurable_superset_ae_eq
  have hE : ∀ᵐ p ∂P, p ∈ E := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hEm).mpr
    have h0 : ∀ᵐ z ∂μ, z ∈ collisionFree I.geom N := by
      rw [ae_iff]; exact hμ
    filter_upwards [h0] with z hz
    have hh := VPFPChaos.Stops.repulsion_no_explosion I hε N z hz W hW
    exact hh.mono fun w hw => hSE (show (z,w) ∈ S from by simp [S,hw])
  have hSa : ∀ᵐ p ∂P, p ∈ S := by
    filter_upwards [hE,hES] with p hp he
    exact he.mp hp
  have hfm : AEMeasurable (fun p : FullPaths N => wrapConfig I.geom (solAt I p.2 p.1 t)) (P.restrict S) :=
    (wrapConfig_measurable I.geom).comp_aemeasurable (solAt_aemeasurable_surviving I μ W hW t)
  refine ⟨?_⟩
  change (P.restrict S).map (fun p => wrapConfig I.geom (solAt I p.2 p.1 t)) univ = 1
  rw [Measure.map_apply_of_aemeasurable hfm MeasurableSet.univ,preimage_univ,
    Measure.restrict_eq_self_of_ae_mem hSa]
  exact measure_univ

/-- E7: equality in the forward domination theorem follows from conservation of mass. -/
theorem forward_equality_repulsion (hε : I.ε = 1) (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N)) [IsProbabilityMeasure μ]
    (hμ : μ (collisionFree I.geom N)ᶜ = 0) (ν : ℝ → Measure (Config N)) (hν : IsForwardSol I T μ ν)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (t : ℝ≥0) (ht : t ≤ T) :
    survLaw I μ W t = (ν t).restrict (collisionFree I.geom N) := by
  haveI := survLaw_probability_repulsion I hε μ hμ W hW t
  haveI := hν.isProbabilityMeasure t ⟨t.2,NNReal.coe_le_coe.mpr ht⟩
  have h := forward_dominate I T μ ν hν W hW t ht
  apply Measure.eq_of_le_of_measure_univ_eq h
  refine le_antisymm (h univ) ?_
  calc _ ≤ ν t univ := Measure.restrict_le_self univ
    _ = 1 := measure_univ
    _ = _ := measure_univ.symm

end VPFPChaos
