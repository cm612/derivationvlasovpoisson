module

public import ChaosF.Final.Proofs.ThpRed1
public import CoulombCutoff.Infra.VP.Apriori.Frame
public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Infra.Flow.TimeDependent

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology Metric
/-- A classical solution on `J ∋ 0, T₀` with `f 0 = f_in` has a Lagrangian frame on `[0, T₀]`. -/
theorem exists_vpFlowOn {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {T₀ : ℝ}
    (hf : IsClassicalVPSolutionOn ω J f) (h0 : (0 : ℝ) ∈ J) (hT₀ : T₀ ∈ J) (hT₀0 : 0 ≤ T₀)
    (hf0 : f 0 = fin) : ∃ G φ, IsVPFlowOn ω f fin T₀ G φ := by
  obtain ⟨hGc, hGb, hGL⟩ := IsClassicalVPSolutionOn.frozenField_props hf h0 hT₀ hT₀0
  obtain ⟨φ, hself, hderiv, hcomp, hcont, hmp⟩ := exists_flow_of_bounded_lipschitzOnBall hGc hGb hGL
  have hGeq : ∀ s ∈ Icc 0 T₀, frozenField ω f T₀ s = selfField ω f s := by
    intro s hs
    funext x
    rw [frozenField, min_eq_right hs.2, max_eq_right hs.1]
  have htr := IsClassicalVPSolutionOn.comp_flow_eq hf h0 hT₀ hderiv hGeq hself
  refine ⟨frozenField ω f T₀, φ, hT₀0, hGeq, hGc, hGb, hself, hderiv, hcomp, hcont, hmp, ?_⟩
  intro t ht z
  rw [← hf0, htr 0 ⟨le_rfl, hT₀0⟩ t ht z]

/-- The self field of the time-reversed solution: `E[g](t) = E[f](-t)` for
`g(t, x, v) = f(-t, x, -v)` (`v ↦ -v` preserves Lebesgue measure). -/
theorem selfField_timeReverse (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) :
    selfField ω (CoulombCutoff.timeReverse f) t = selfField ω f (-t) := by
  set e := LinearIsometryEquiv.neg ℝ (E := Pos)
  have h : ∀ y, spatialDensity (CoulombCutoff.timeReverse f) t y = spatialDensity f (-t) y :=
    fun y => e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun v => f (-t) (y, v))
  funext x
  simp only [selfField, h]


end CoulombCutoff.Thp
