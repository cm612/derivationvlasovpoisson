module

public import RieszChaos.ProofsB.Cut.TriChartTests

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- The fixed-offset distinct-prediction triangle bound on the good
restriction, conditional on the simultaneous chart and support geometry. -/
theorem cut_tri_distinct_predicted_bound (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j k : Fin N) (u v : ℝ) (μ : Measure (Config N)) (μroot : Measure Phase)
    (ν : Measure Pos) [SFinite ν] {κ q : ℝ≥0∞} (hν : ν ≤ κ • (volume : Measure Pos))
    (hN : 1 ≤ N) (hR : 2 * signRstar D.row N ≤ 1) {C M A L V : ℝ}
    (hC : 0 ≤ C) (hM : 2 * signRstar D.row N ≤ M) (hA : 0 < A) (hL : 0 ≤ L) (hV : 0 ≤ V)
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
    let R := fun W => A * (signRstar D.row N / m + signH D.row N ^ 2) +
      (L / m) * predictionRadius D.row N b W
    (∀ᵐ Z ∂μ, cut_raw D n N s i j u Z ≠ 0 → cut_raw D n N s i k v Z ≠ 0 →
      switchS D.row N (Z j) (Z k) = 1 →
        ‖velocity (Z j) - velocity (Z k)‖ ≤ V ∧ ∃ t : ℝ,
          ‖velocity (Z j) - velocity (Z k) + t • (velocity (Z k) - velocity (Z i))‖ <
            R (velocity (Z j) - velocity (Z k))) →
    (μ.map (fun Z => (w Z, cut_tree_position D n N s i j u Z, cut_tree_position D n N s i k v Z)) ≤
      q • (μroot.prod (ν.prod ν)).prod ((volume : Measure Pos).prod volume)) →
    let d : ℝ := D.row.d
    let F := ENNReal.ofReal (2 * C * M * (4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)) *
      signRstar D.row N ^ (1+d))
    let G := ENNReal.ofReal (1600 * ((Nat.log 2 N + 3 : ℕ) + V) *
      (2 * A ^ 2 + (L * (4 : ℝ)^predictionP D.row)^2) * cut_tri_scale D.row N)
    (∫⁻ Z, ENNReal.ofReal (|cut_raw D n N s i j u Z| * |cut_raw D n N s i k v Z| *
        switchS D.row N (Z j) (Z k)) ∂μ) ≤
      q * (κ * G * ν univ * μroot univ) * F ^ 2 := by
  intro w m b R hgeom hchart d F G
  let R' := fun (_ : Phase) (_ : Pos) W => R W
  let J := cut_tri_root_test R' V
  have hvel : Measurable w := (measurable_pi_apply i).prodMk
    ((measurable_snd.comp (measurable_pi_apply j)).prodMk
      (measurable_snd.comp (measurable_pi_apply k)))
  have hRc : Continuous R := continuous_const.add (continuous_const.mul
    (contDiff_predictionRadius D.row N b (predictionTheta_pos D.row hN (signB_pos D.row hN))).continuous)
  have hR' : Measurable (fun p : Phase × Pos × Pos => R' p.1 p.2.2 (p.2.1 - p.2.2)) :=
    hRc.measurable.comp ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))
  have hJ : Measurable J := cut_tri_root_test_measurable hR'
  have hJb : ∀ᵐ Z ∂μ, cut_raw D n N s i j u Z ≠ 0 → cut_raw D n N s i k v Z ≠ 0 →
      ENNReal.ofReal (switchS D.row N (Z j) (Z k)) ≤ J (w Z) := by
    filter_upwards [hgeom] with Z hZ
    intro h₀ h₁
    by_cases hs : switchS D.row N (Z j) (Z k) = 1
    · obtain ⟨hW, hT⟩ := hZ h₀ h₁ hs
      have he : J (w Z) = 1 :=
        cut_tri_root_test_one R' V (Z i) (velocity (Z j)) (velocity (Z k)) hW hT
      rw [hs, he]
      simp
    · have he : switchS D.row N (Z j) (Z k) = 0 := by
        unfold switchS
        split
        next H => exact (hs (by simp [switchS, H])).elim
        next _ => rfl
      simp [he]
  have hvolume : ∀ z v, (∫⁻ W : Pos in Metric.closedBall (0 : Pos) V,
      cut_tri_velocity_test id (fun _ => v - velocity z) (R' z v) W ∂volume) ≤ G :=
    fun z v => cut_tri_tube_budget_mass D.hrow hN (v - velocity z) hA hL hV
  have hJint : (∫⁻ p, J p ∂μroot.prod (ν.prod ν)) ≤ κ * G * ν univ * μroot univ := by
    have h := cut_tri_root_test_integral μroot ν hν R' V hR'
      (fun _ _ => 1) measurable_const (fun _ _ => G) hvolume
    simpa only [J, mul_one, lintegral_const] using h
  exact (cut_tri_two_predicted_chart D n N s i j k j k u v μ _ w hvel J hJ q hN hR hC hM
    hu hv hsym hJb hchart).trans (mul_le_mul' (mul_le_mul' le_rfl hJint) le_rfl)

end RieszChaos.ProofsB
