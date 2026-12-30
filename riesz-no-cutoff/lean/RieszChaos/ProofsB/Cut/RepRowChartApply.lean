module

public import RieszChaos.ProofsB.Cut.RepRowChart
public import RieszChaos.ProofsB.Cut.CutRepeatGoodMeas
public import RieszChaos.ProofsB.Cut.CutPathMeas

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Metric S7
open scoped ENNReal

/-- The omitted label leaves the other predictor fixed on the fibre.
The spatial chart on the one-row good locus then controls each shell ball. -/
theorem cut_repeat_chart_predicted_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : C2Profile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) {s : ℝ} (hs : s ∈ Icc 0 T)
    (n N : ℕ) {i j : Fin N} (hij : i ≠ j) (u : ℝ) (Z : Config N)
    {ρ : Phase → ℝ} (hρ : Measurable ρ) {r : ℝ} (hr : 0 ≤ r)
    {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec : ∀ z : Phase, ρ z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ)) :
    let G := {z : Phase | PredictionGoodRow 1 α T f χ row flow s N (Function.update Z j z)}
    let X := fiberX α χ row flow n s N i j u Z
    (∀ v : Pos, InjOn (fun x : Pos => X (x, v)) {x | (x, v) ∈ G}) →
    (∀ v x : Pos, (x, v) ∈ G → DifferentiableAt ℝ (fun x' : Pos => X (x', v)) x) →
    (∀ v x : Pos, (x, v) ∈ G →
      (1 / 2 : ℝ) ≤ |(fderiv ℝ (fun x' : Pos => X (x', v)) x).det|) →
    oneParticleMeasure ρ {z : Phase | z ∈ G ∧
      ‖position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) -
        position (predictedPath α χ row flow.Φ n s N i j j u (Function.update Z j z))‖ ≤ r} ≤
      ENNReal.ofReal ((20 * Cdec * dirichletI2) * r ^ 3) := by
  intro G X hinj hdiff hdet
  have hup : Measurable (Function.update Z j) := measurable_update Z
  have hG : MeasurableSet G := (cut_repeat_good_meas hα hf hχ hrow flow hs N).preimage hup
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
  exact cut_repeat_chart_fiber_ball hρ hX hG hinj hdiff hdet p hr hCdec0 hCdec

end RieszChaos.ProofsB
