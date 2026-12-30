module

public import RieszChaos.ProofsB.Cut.ChartBall
public import RieszChaos.ProofsB.Cut.CutRepeatGoodMeas
public import RieszChaos.ProofsB.Cut.CutPathMeas

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set Metric S7
open scoped ENNReal

/-- The cubic estimate for the actual one-row good fibre, uniform in the
start time, the offset and every positive number of prediction steps. -/
theorem cut_chart_actual_ball {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) ≤ 2-α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
    ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Icc 0 (signH row N), ∀ Z : Config N,
    ∀ ρ : Phase → ℝ, Measurable ρ → ∀ r : ℝ, 0 ≤ r →
    ∀ Cdec : ℝ, 0 ≤ Cdec →
    (∀ z : Phase, ρ z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ)) →
    let G := {z : Phase | PredictionGoodRow 1 α T f χ row flow s N (Function.update Z j z)}
    oneParticleMeasure ρ {z : Phase | z ∈ G ∧
      ‖position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) -
        position (predictedPath α χ row flow.Φ n s N i j j u (Function.update Z j z))‖ ≤ r} ≤
      ENNReal.ofReal ((5120 * Cdec * dirichletI2) * r ^ 3) := by
  filter_upwards [cut_chart_inverse flow hα hf hχ hrow hd] with N H
  intro s hs n hn i j hij u hu Z ρ hρ r hr Cdec hCdec0 hCdec G
  let X := fiberX α χ row flow n s N i j u Z
  have hup : Measurable (Function.update Z j) := measurable_update Z
  have hG : MeasurableSet G := (cut_repeat_good_meas hα hf.toC2 hχ hrow flow hs N).preimage hup
  have hmap : Measurable (fun z => (u, (s, Function.update Z j z))) :=
    measurable_const.prodMk (measurable_const.prodMk hup)
  have hX : Measurable X := measurable_fst.comp
    ((cut_meas_predictedPath (α := α) hχ row flow.measurable n N i j j).comp hmap)
  let p := fiberTarget α χ row flow n s N i j u Z
  have heq : {z : Phase | z ∈ G ∧
      ‖position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) -
        position (predictedPath α χ row flow.Φ n s N i j j u (Function.update Z j z))‖ ≤ r} =
      G ∩ X ⁻¹' closedBall p r := by
    ext z
    have hp : position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) = p :=
      fiberTarget_eq hij u Z z
    change (_ ∧ ‖_ - X z‖ ≤ r) ↔ (_ ∧ dist (X z) p ≤ r)
    rw [hp, dist_eq_norm, norm_sub_rev]
  rw [heq]
  refine cut_chart_fiber_volume hρ hX hG ?_ p hr hCdec0 hCdec
  intro v x y hx hy
  have hfix (k : Fin N) (hk : k ∈ predictionIndexSet i j) :
      Function.update Z j (x,v) k = Function.update Z j (y,v) k := by
    simp only [Function.update_of_ne (mem_predictionIndexSet.mp hk).2]
  have hv : velocity (Function.update Z j (x,v) j) = velocity (Function.update Z j (y,v) j) := by
    simp [velocity]
  have h := H s hs n hn i j _ _ hij hx hy hfix hv u hu
  simp only [Function.update_self,position] at h
  rw [dist_eq_norm,dist_eq_norm]
  exact h

end RieszChaos.ProofsB
