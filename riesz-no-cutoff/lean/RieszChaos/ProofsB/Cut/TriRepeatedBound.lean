module

public import RieszChaos.ProofsB.Cut.TriVelocityIntegrate

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- Fixed-offset row with a visit repeating the first predicted edge. -/
theorem cut_tri_repeated_predicted_bound (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j k : Fin N) (u v : ℝ) (μ : Measure (Config N)) (μroot : Measure Phase)
    (ν : Measure Pos) [SFinite ν] {κ q : ℝ≥0∞} (hν : ν ≤ κ • (volume : Measure Pos))
    (hN : 1 ≤ N) (hR : 2 * signRstar D.row N ≤ 1) {C M A L : ℝ}
    (hC : 0 ≤ C) (hM : 2 * signRstar D.row N ≤ M) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hu : ∀ᵐ Z ∂μ,
      ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)‖ ≤ M)
    (hv : ∀ᵐ Z ∂μ,
      ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i k i v Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i k k v Z)‖ ≤ M)
    (hsym : ∀ t ∈ ({u,v} : Set ℝ), ∀ z z',
      ‖D.a N (flowClamp D.T (s + t)) z - D.a N (flowClamp D.T (s + t)) z'‖ ≤ C * phaseDist z z') :
    let w := fun Z : Config N => (Z i, velocity (Z j), velocity (Z k))
    let m := signm D.row N
    let b := signB D.row N
    let p := predictionP D.row
    let R := 4 * A * (signRstar D.row N / m + signH D.row N ^ 2) + (L * (b / m)) ^ (1 / (1 + p))
    (∀ᵐ Z ∂μ, cut_raw D n N s i j u Z ≠ 0 → switchS D.row N (Z i) (Z j) = 1 →
      ‖velocity (Z i) - velocity (Z j)‖ ≤ R) →
    (μ.map (fun Z => (w Z, cut_tree_position D n N s i j u Z, cut_tree_position D n N s i k v Z)) ≤
      q • (μroot.prod (ν.prod ν)).prod ((volume : Measure Pos).prod volume)) →
    let d : ℝ := D.row.d
    let F := ENNReal.ofReal (2 * C * M * (4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)) *
      signRstar D.row N ^ (1+d))
    let G := ENNReal.ofReal (270 * ((4 * A)^3 + L ^ (3 / (1 + p))) * cut_tri_scale D.row N)
    (∫⁻ Z, ENNReal.ofReal (|cut_raw D n N s i j u Z| * |cut_raw D n N s i k v Z| *
        switchS D.row N (Z i) (Z j)) ∂μ) ≤
      q * (κ * G * ν univ * μroot univ) * F ^ 2 := by
  intro w m b p R hgeom hchart d F G
  let T := {p : Phase × Pos × Pos | ‖velocity p.1 - p.2.1‖ ≤ R}
  let J := T.indicator (fun _ => (1 : ℝ≥0∞))
  have hvel : Measurable w := (measurable_pi_apply i).prodMk
    ((measurable_snd.comp (measurable_pi_apply j)).prodMk
      (measurable_snd.comp (measurable_pi_apply k)))
  have hT : MeasurableSet T := measurableSet_le
    (((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).norm) measurable_const
  have hJ : Measurable J := measurable_const.indicator hT
  have hJb : ∀ᵐ Z ∂μ, cut_raw D n N s i j u Z ≠ 0 → cut_raw D n N s i k v Z ≠ 0 →
      ENNReal.ofReal (switchS D.row N (Z i) (Z j)) ≤ J (w Z) := by
    filter_upwards [hgeom] with Z hZ
    intro h₀ _
    by_cases hs : switchS D.row N (Z i) (Z j) = 1
    · rw [hs, show J (w Z) = 1 from indicator_of_mem (show w Z ∈ T from hZ h₀ hs) _]
      simp
    · have he : switchS D.row N (Z i) (Z j) = 0 := by
        unfold switchS
        split
        next H => exact (hs (by simp [switchS, H])).elim
        next _ => rfl
      simp [he]
  have hvolume : ∀ (z : Phase) (v : Pos), (∫⁻ W, J (z, velocity z + W, v) ∂volume) ≤ G := by
    intro z v
    have he : (fun W : Pos => J (z, velocity z + W,v)) =
        (Metric.closedBall (0 : Pos) R).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext W
      have hx : velocity z - (velocity z + W) = -W := by abel
      have hm : (z, velocity z + W,v) ∈ T ↔ W ∈ Metric.closedBall (0 : Pos) R := by
        change ‖velocity z - (velocity z + W)‖ ≤ R ↔ _
        rw [hx, norm_neg]
        simp [Metric.mem_closedBall]
      by_cases hc : W ∈ Metric.closedBall (0 : Pos) R
      · change T.indicator (fun _ => (1 : ℝ≥0∞)) (z, velocity z + W,v) = _
        rw [indicator_of_mem (hm.mpr hc), indicator_of_mem hc]
      · change T.indicator (fun _ => (1 : ℝ≥0∞)) (z, velocity z + W,v) = _
        rw [indicator_of_notMem (hc ∘ hm.mp), indicator_of_notMem hc]
    rw [he]
    exact cut_tri_repeated_budget D.hrow hN volume le_rfl 0 hA hL
  have hJint : (∫⁻ p, J p ∂μroot.prod (ν.prod ν)) ≤ κ * G * ν univ * μroot univ := by
    have h := cut_tri_integrate_velocity μroot ν hν J hJ
      (fun _ _ => 1) measurable_const (fun z _ => velocity z) (fun _ _ => G) hvolume
    simpa only [mul_one, lintegral_const] using h
  exact (cut_tri_two_predicted_chart D n N s i j k i j u v μ _ w hvel J hJ q hN hR hC hM
    hu hv hsym hJb hchart).trans (mul_le_mul' (mul_le_mul' le_rfl hJint) le_rfl)

end RieszChaos.ProofsB
