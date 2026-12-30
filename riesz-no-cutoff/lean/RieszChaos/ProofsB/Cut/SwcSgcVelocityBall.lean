module

public import RieszChaos.ProofsB.Cut.SwcSgcVelocityInverse
public import RieszChaos.ProofsB.Cut.SwcTwoBall
public import RieszChaos.ProofsB.Cut.PathInverse
public import RieszChaos.ProofsB.Cut.PathGood

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Metric S7
open scoped ENNReal

set_option maxHeartbeats 550000 in
/-- The actual one-row conditional mixed ball estimate for the weighted
bare force. The sampling density is independent of the generating flow. -/
theorem cut_swc_sgc_velocity_ball {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (hα : IsRieszExponent α) (hf : SgcPath α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2-α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j → ∀ u ∈ Ioc 0 (signH row N), ∀ Z : Config N,
    ∀ ρ : Phase → ℝ, Measurable ρ → ∀ C : ℝ, 0 ≤ C →
    (∀ z, ρ z ≤ C * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ)) →
    ∀ r R : ℝ, 0 ≤ r → 0 ≤ R → ∀ ζ : Pos,
    let G := {z : Phase | PredictionGoodRow 1 α T f χ row flow s N (Function.update Z j z)}
    oneParticleMeasure ρ {z : Phase | z ∈ G ∧
      ‖position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) -
        position (predictedPath α χ row flow.Φ n s N i j j u (Function.update Z j z))‖ ≤ r ∧
        ‖position z - ζ‖ ≤ R} ≤
      ENNReal.ofReal ((51200 * C * (1 + dirichletI2)) *
        min (r ^ 3) (min (R ^ 3) (r ^ 3 * R ^ 3 / u ^ 3))) := by
  filter_upwards [cut_path_inverse flow hα hf hχ hrow hd,
    cut_swc_sgc_velocity_inverse flow hα hf hχ row hrow hd] with N Hx Hv
  intro s hs n hn i j hij u hu Z ρ hρ C hC hdec r R hr hR ζ G
  let X := fiberX α χ row flow n s N i j u Z
  let p := fiberTarget α χ row flow n s N i j u Z
  have hup : Measurable (Function.update Z j) := measurable_update Z
  have hG : MeasurableSet G := (cut_path_good_meas hα hf hχ hrow flow hs N).preimage hup
  have hmap : Measurable (fun z => (u, (s, Function.update Z j z))) :=
    measurable_const.prodMk (measurable_const.prodMk hup)
  have hX : Measurable X := measurable_fst.comp
    ((cut_meas_predictedPath (α := α) hχ row flow.measurable n N i j j).comp hmap)
  have heq : {z : Phase | z ∈ G ∧
      ‖position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) -
        position (predictedPath α χ row flow.Φ n s N i j j u (Function.update Z j z))‖ ≤ r ∧
        ‖position z - ζ‖ ≤ R} =
      (G ∩ X ⁻¹' closedBall p r) ∩ Prod.fst ⁻¹' closedBall ζ R := by
    ext z
    have hp : position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) = p :=
      fiberTarget_eq hij u Z z
    change (_ ∧ ‖_ - X z‖ ≤ r ∧ ‖z.1 - ζ‖ ≤ R) ↔
      (_ ∧ dist (X z) p ≤ r) ∧ dist z.1 ζ ≤ R
    rw [hp, dist_eq_norm, dist_eq_norm, norm_sub_rev p (X z), and_assoc]
  rw [heq]
  have hfix (z w : Phase) (k : Fin N) (hk : k ∈ predictionIndexSet i j) :
      Function.update Z j z k = Function.update Z j w k := by
    simp only [Function.update_of_ne (mem_predictionIndexSet.mp hk).2]
  refine cut_swc_two_ball hρ hX hG hu.1 ?_ ?_ hC hdec p ζ hr hR
  · intro v x y hx hy
    have hv : velocity (Function.update Z j (x,v) j) =
        velocity (Function.update Z j (y,v) j) := by simp [velocity]
    have H := Hx s hs n hn i j _ _ hij hx hy (hfix _ _) hv u ⟨hu.1.le,hu.2⟩
    rw [dist_eq_norm, dist_eq_norm]
    simpa only [X, fiberX, predictedPos, Function.update_self, position] using H
  · intro x v w hv hw
    have hx : position (Function.update Z j (x,v) j) =
        position (Function.update Z j (x,w) j) := by simp [position]
    have H := Hv s hs n hn i j _ _ hij hv hw (hfix _ _) hx u hu
    rw [dist_eq_norm, dist_eq_norm]
    simpa only [X, fiberX, predictedPos, Function.update_self, velocity] using H

end RieszChaos.ProofsB
